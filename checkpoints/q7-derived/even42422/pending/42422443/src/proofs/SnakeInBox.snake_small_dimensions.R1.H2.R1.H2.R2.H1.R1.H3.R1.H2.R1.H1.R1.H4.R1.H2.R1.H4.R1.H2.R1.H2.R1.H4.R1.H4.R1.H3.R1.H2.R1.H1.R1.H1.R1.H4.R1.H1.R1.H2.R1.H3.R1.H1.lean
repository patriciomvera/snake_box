import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s30345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 882808885621522468) (lf 57349)) (node (lf 90068884532267569981440010) (lf 1135020368882270286) (lf 9002956972751445442630) (lf 90068884532267569981440010)) (node (lf 1053955576127045770) (lf 954863182198259764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803241) (lf 122609103093816) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624369291) (lf 3490145) (lf 107763548586026) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 109956263641104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 954868679756578880) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946281) (lf 7305577262904345001996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 131952334995472) (lf 127556503011396) (lf 1237015)) (node (lf 7010609527555859234970) (lf 1080949679992700956) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66526426882121) (lf 9298276037806919712880) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 7748524300655548481548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10551816850932691550222) (lf 113262784528436) (lf 1098987168514752568) (lf 10551816850932691550222)) (node (lf 1614019) (lf 9150666016837537234984) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1004418176765280294) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 7305793440084505690132) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3424565) (lf 990900775847247908) (lf 1597575)) (node (lf 33538124898341) (lf 837755296490422288) (lf 1044956066809086040) (lf 33538124898341)) (node (lf 7315628109) (lf 113254932774964) (lf 7315628109) (lf 7315628109)) (node (lf 16846266603) (lf 122608163684412) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567463469188) (lf 3342701) (lf 8117414162626811232298) (lf 94567463469188)) (node (lf 64325255864341) (lf 1117005965339246608) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 1135017065582264392) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 1098955282677268492) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946378259) (lf 864780749122306076) (lf 15838576728) (lf 1946378259)) (node (lf 35738221977645) (lf 7084324435803647606824) (lf 35738221977645) (lf 35738221977645)) (node (lf 8191345281055680184474) (lf 105013292859412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 9932406804) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 1080963977066709046) (lf 1099005860212703288) (lf 1318945)) (node (lf 1630279) (lf 6863008545114027376684) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1062972119015325738) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 9002956945263654748180) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 1062977062656868388) (lf 10000375941)) (node (lf 129753983303820) (lf 1116985074618007568) (lf 129753983303820) (lf 129753983303820)) (node (lf 1071978770998018190) (lf 837769591349788726) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 110016824881924623630630956) (lf 122608834773062) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 3416479) (lf 103366038880306) (lf 3422724115)) (node (lf 135801968418967) (lf 7822194192156302082076) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319253) (lf 1080977167783411788) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582258228) (lf 111060070252556) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1286173) (lf 963877533915988008) (lf 1098976173398360114) (lf 1286173)) (node (lf 106115557073053) (lf 1080956277062271016) (lf 106115557073053) (lf 106115557073053)) (node (lf 8389369885) (lf 105014769303588) (lf 8389369885) (lf 8389369885)) (node (lf 68727329235005) (lf 93468420816916) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1466531) (lf 105564055633984) (lf 8117477222917199183932) (lf 1466531)) (node (lf 8486430125394151096454) (lf 9298023798844391161900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798663) (lf 1826904) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 882798990016725028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646727) (lf 3260747) (lf 846767993437749286) (lf 1646727)) (node (lf 8781505959233624260750) (lf 113254932578320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583899665) (lf 864793388137316410) (lf 7583899665) (lf 7583899665)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 107214061027344) (lf 15838576696) (lf 1220629)) (node (lf 11511308765289750364200) (lf 9297996768450533867548) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 48934106488855) (lf 1135043453861691468) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135043461982748884) (lf 990868890009927692) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 103914654638229) (lf 927848737165393964) (lf 1098976173398622258) (lf 103914654638229)) (node (lf 1564855) (lf 7896107275837910876200) (lf 1564855) (lf 1564855)) (node (lf 8657805401) (lf 12818513956) (lf 8657805401) (lf 8657805401)) (node (lf 141304224653501) (lf 7305712375291212873748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8486322024707362447522) (lf 113262784528460) (lf 909834882774548548) (lf 8486322024707362447522)) (node (lf 15638012103) (lf 8855364991469339918380) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487820872) (lf 1004413779524010034) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326229) (lf 15838576676) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 1062952873400696868) (lf 155655)) (node (lf 102815948431499) (lf 1117009268907638868) (lf 990902974870650954) (lf 102815948431499)) (node (lf 6241755211) (lf 954865381221548084) (lf 6241755211) (lf 6241755211)) (node (lf 9150666052579048063144) (lf 120959097602104) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 24740957921293) (lf 3228003) (lf 129753781469226) (lf 24740957921293)) (node (lf 64325255864371) (lf 1080973869248479248) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206032956583854226) (lf 1135012667535753280) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 747674506507878412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237127) (lf 138551552344080) (lf 127556637229126) (lf 1237127)) (node (lf 9224227823600260169882) (lf 9150512887853136592924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901705) (lf 105012755988492) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943320) (lf 7748542315054057996300) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1564833) (lf 131952334995508) (lf 1044946171204288568) (lf 1564833)) (node (lf 1613893) (lf 7084333445201925619756) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1099000915765919782) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 8117450179329202356244) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3522871) (lf 945866977925742628) (lf 1597587)) (node (lf 59927477723179) (lf 927827290380009488) (lf 9003056064037875679324) (lf 59927477723179)) (node (lf 51132458639373) (lf 131948912148532) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 1004411581708681284) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3277173) (lf 7748515309948968140842) (lf 1171471)) (node (lf 64324987297813) (lf 981902372551442448) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 7896161336625625464904) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 6936741460621285212172) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107127827) (lf 927848736091652124) (lf 134155183489116) (lf 6107127827)) (node (lf 68723839311917) (lf 7822194198753371848744) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 1004400583371014164) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 882786895388770324) (lf 16980599027) (lf 16980599027))) (node (node (lf 4362346513) (lf 864793393975787578) (lf 7748515319844572790844) (lf 4362346513)) (node (lf 98531217821735768226848834) (lf 7822239236948668891180) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 1826872) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 1098959680724205588) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 97867675353126) (lf 4765048839)) (node (lf 25841409253391) (lf 864785690750451728) (lf 25841409253391) (lf 25841409253391)) (node (lf 647241) (lf 9150449851752004452406) (lf 647241) (lf 647241)) (node (lf 132507057873069) (lf 1098987173548294214) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5570453523) (lf 3383707) (lf 11946098738) (lf 5570453523)) (node (lf 1107989974220062870) (lf 864776894657495068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470204565) (lf 981901273039798348) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028083) (lf 127552744914956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51131384569877) (lf 1116999921246863400) (lf 7305793456577180106802) (lf 51131384569877)) (node (lf 864795044787617948) (lf 819747496258879528) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 121510733455517) (lf 105015306240036) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 9932570644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88255274414891845003001860) (lf 1080971125838446656) (lf 1044938474623008828) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 7896107278036934131756) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 15571083368) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 990885382684229668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109962438164612) (lf 3195219) (lf 990883183661088806) (lf 109962438164612)) (node (lf 63225878454323) (lf 138546787024912) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026216531) (lf 8043645209526441345082) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 127556167467096) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981046450943836164) (lf 102265520603152) (lf 111063291478076) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 7822284264148849655836) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116164759) (lf 9150539936938691559502) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 7748479264659274694668) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719763613) (lf 1116987276527599660) (lf 1044938474622779448) (lf 121508719763613)) (node (lf 11806492703664705601592) (lf 954855485617045544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 843877) (lf 127556167467044) (lf 843877) (lf 843877)) (node (lf 139104664395965) (lf 9002812830075578630164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1384489) (lf 117660831105100) (lf 8117513256112264724548) (lf 1384489)) (node (lf 50033081294923) (lf 9298113870836938735660) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205353373736) (lf 990896933328093234) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522845) (lf 882803388063301668) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 945863679390810148) (lf 1106053)) (node (lf 129204361715851) (lf 1117010368419266646) (lf 8707854105766852788298) (lf 129204361715851)) (node (lf 59928551710789) (lf 954868679756480564) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052578913616040) (lf 129757338239032) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 882798990016839722) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 117653516156944) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 9150539929242110165056) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753663541480) (lf 882782497342259212) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14429642899) (lf 878296495806578716) (lf 129755928952906) (lf 14429642899)) (node (lf 35738222026781) (lf 9298113862040845713436) (lf 35738222026781) (lf 35738222026781)) (node (lf 67626206978123) (lf 14966423564) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 8117513225325939146764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1564827) (lf 878304194132918326) (lf 1062964968028782648) (lf 1564827)) (node (lf 97926681115941660810297348) (lf 864785690750517292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1004400584847409194) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 891794095985967124) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 990907372917112868) (lf 2483134469)) (node (lf 59926403915789) (lf 774711497837576208) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 981897974504865844) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234301610) (lf 122608700555332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 3375481) (lf 945849386142416938) (lf 11745222795)) (node (lf 31339772796967) (lf 7084306414808068325404) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 8855401035659521736776) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 765688908372852748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 846774590507515954) (lf 12550643867)) (node (lf 68723570810909) (lf 9297933724652820332584) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869853) (lf 1004411578487455764) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 81369766330388) (lf 16846315739) (lf 16846315739))) (node (node (lf 12953329821) (lf 927848738104918074) (lf 8707746011679214305340) (lf 12953329821)) (node (lf 118211393167559) (lf 8043618180232095678508) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 14966882372) (lf 15638241477) (lf 15638241477)) (node (lf 1056833) (lf 11140382756) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1368199) (lf 3342661) (lf 115459861659686) (lf 1368199)) (node (lf 96218744414351) (lf 954857684640038928) (lf 96218744414351) (lf 96218744414351)) (node (lf 647185) (lf 9150485880549023481910) (lf 647185) (lf 647185)) (node (lf 139104396091565) (lf 1004423676739420234) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 3539327) (lf 12616958008) (lf 12013707411)) (node (lf 66524279136309) (lf 981870486713958428) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 981902372551442508) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028053) (lf 7305712370893166362636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 107213926858796) (lf 7453376416366379712562) (lf 85837127663781805736280076)) (node (lf 1135011022429847708) (lf 7379562412976084877352) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 121510666338460) (lf 105015977410596) (lf 121510666338460) (lf 121510666338460)) (node (lf 139105067245789) (lf 111060607123476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88859811120682653817520134) (lf 927851487487967304) (lf 9003002003250161090620) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 9298059827641410191404) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 16376389748) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 12616957988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033517067) (lf 3424599) (lf 8117414160427787976742) (lf 5033517067)) (node (lf 102816619585683) (lf 864793387331960848) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 1135009369000869946) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 134155384815704) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981059645553156100) (lf 109964249595920) (lf 127555966140476) (lf 10182981059645553156100)) (node (lf 103916399648939) (lf 900805692481929244) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108007568553951382) (lf 9150548947436481200212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 8707709956493916209164) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730829) (lf 107214061273134) (lf 909834881834975288) (lf 121508719730829)) (node (lf 106115624304800) (lf 1116985074618302504) (lf 106115624304800) (lf 106115624304800)) (node (lf 942183) (lf 1004396186532397094) (lf 942183) (lf 942183)) (node (lf 9445872513900345000124) (lf 945837291111645204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728185999397) (lf 131954482479180) (lf 1062957271447437380) (lf 57728185999397)) (node (lf 99739700883462732043010058) (lf 9298276000423524368428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 1098983324385181746) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 1098976173398310948) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 1098986069003108388) (lf 1597573)) (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 1098993765584666706) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 954873077803057204) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960523) (lf 891816085010505788) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049483) (lf 3178861) (lf 93464394399786) (lf 95118293049483)) (node (lf 33538930286613) (lf 138546787221520) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045651) (lf 963880277192048712) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 76971719819276) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237141) (lf 819744752848519196) (lf 129756465823826) (lf 1237141)) (node (lf 68723570860085) (lf 9298275991627431346204) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733439179) (lf 122604942458892) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754200477940) (lf 1044912086343942156) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1826967) (lf 100066497495094) (lf 134148203937848) (lf 1826967)) (node (lf 954873085387358340) (lf 954857684640104492) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315726437) (lf 1004413778987139114) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 8707773011286746021908) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 127550328864804) (lf 4630814725)) (node (lf 130303739125901) (lf 92364077334544) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 1080980466318344244) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 1098986074036666436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 3187075) (lf 1062942977796276266) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 6862963500321660567580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 9298276015816687157320) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305913909) (lf 9395699724) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12550627467) (lf 774711505823563816) (lf 945853783786061874) (lf 12550627467)) (node (lf 139101174472891) (lf 900812289283096616) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389369941) (lf 1004423673115541524) (lf 8389369941) (lf 8389369941)) (node (lf 16846119099) (lf 1098959680723779604) (lf 16846119099) (lf 16846119099))) (node (node (lf 352291) (lf 1080966176089964602) (lf 8560181066288524214332) (lf 352291)) (node (lf 127008023109831) (lf 7822284272944942678060) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 14966931530) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 1062940778772611108) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 129753513033766) (lf 11208417415)) (node (lf 855780147877691534) (lf 100059182432272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 630801) (lf 9150539923744552026166) (lf 630801) (lf 630801)) (node (lf 1080994218402152620) (lf 1004423677276291154) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013756563) (lf 92369915805712) (lf 14093533240) (lf 12013756563)) (node (lf 35737953542185) (lf 837755297698627612) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587207) (lf 1080983764853276748) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 882782497342423052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 103914386186381) (lf 900814494413422636) (lf 7748542335944778924082) (lf 103914386186381)) (node (lf 516151) (lf 9150449844055423057960) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 108864469516324) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 129752305074196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875314855) (lf 1080973874818842696) (lf 7748524331441874059332) (lf 127005875314855)) (node (lf 57730333745221) (lf 981879282807177260) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 882810542271004722) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 14093533220) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624254603) (lf 3490139) (lf 8707908129171172032550) (lf 13624254603)) (node (lf 837769598262853778) (lf 954868679756480528) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605361361107) (lf 7822320312737077985344) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911023) (lf 1099005865245966440) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 113262784528400) (lf 111063828348996) (lf 10537312389)) (node (lf 138001394393259) (lf 927827290380402716) (lf 138001394393259) (lf 138001394393259)) (node (lf 48934106603593) (lf 9150666041026793046100) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 882782498684698636) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939724) (lf 105564055535668) (lf 1062957271447273528) (lf 8117414157133615939724)) (node (lf 565315) (lf 7896161319033439420456) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 122606687027238) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 7305757411287486660628) (lf 1007735) (lf 1007735))) (node (node (lf 1400875) (lf 963883583041880142) (lf 9003002007648207601732) (lf 1400875)) (node (lf 120410416439435) (lf 9150485876150976970798) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388457) (lf 107764957872184) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227941) (lf 115454224302116) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 103359999082532) (lf 90117)) (node (lf 102816082665643) (lf 963886881576763476) (lf 990900775847395398) (lf 102816082665643)) (node (lf 1053962173196812426) (lf 864793387331960884) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789159081) (lf 122609640030264) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 3514795) (lf 11409227818) (lf 13624500363)) (node (lf 33538930286643) (lf 927851479636181008) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056162730178) (lf 981890277923455040) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584194665) (lf 7748299120674179547148) (lf 7584194665) (lf 7584194665))) (node (node (lf 3691175955) (lf 131954482479120) (lf 129755526299716) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 1116978477548535836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973385289) (lf 122608163479612) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 891789697939456012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319067) (lf 116561319460916) (lf 945866977925742648) (lf 1319067)) (node (lf 1630403) (lf 9298239969427482083368) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 122606687289382) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 7453367392674450538516) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1044943972181000228) (lf 1204363)) (node (lf 24741897609229) (lf 864776894657298448) (lf 1062970465587003480) (lf 24741897609229)) (node (lf 6241755149) (lf 116553870311476) (lf 6241755149) (lf 6241755149)) (node (lf 15906726091) (lf 990896933999181884) (lf 15906726091) (lf 15906726091))) (node (node (lf 94568470126730) (lf 3285391) (lf 8707709972986590625834) (lf 94568470126730)) (node (lf 33538661720085) (lf 981901273039798288) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076869) (lf 7822347338732888768584) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662547) (lf 91268860657676) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 900827138327379996) (lf 16375513176) (lf 3959660571)) (node (lf 35738221977629) (lf 7379472340983537303592) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 122605478903828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 801722100888141844) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214830097) (lf 1116999922186387510) (lf 1099008059235991608) (lf 2214830097)) (node (lf 56630687948871) (lf 7084369473998944649260) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 12819251250) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 990873288056700948) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 1099008059235991588) (lf 13221601413)) (node (lf 1062952877763674252) (lf 94561490010128) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092016033906830) (lf 7379562420672666271798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 1004423676470984774) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570207763) (lf 3506557) (lf 107764085456946) (lf 5570207763)) (node (lf 855784546461073558) (lf 8043555121041219354652) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134705007206597) (lf 1117005965339246668) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434528969722038816768052) (lf 115458116829196) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 33537051025421) (lf 981877088682983464) (lf 7231970451485188653106) (lf 33537051025421)) (node (lf 139101174472877) (lf 1134999473396023336) (lf 139101174472877) (lf 139101174472877)) (node (lf 68725718491165) (lf 122606955348004) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419804) (lf 7305676346494193844244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29140078370853) (lf 107215269232704) (lf 8707773033276978577468) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 900814488574951468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 14765514844) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 891806189405683748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1384581) (lf 3293515) (lf 882796790993584166) (lf 1384581)) (node (lf 1466419) (lf 116553870114832) (lf 1466419) (lf 1466419)) (node (lf 925713) (lf 7600923351756606799930) (lf 925713) (lf 925713)) (node (lf 7584211023) (lf 120959097602136) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004465171) (lf 10939170832) (lf 16375513144) (lf 29139004465171)) (node (lf 1531963) (lf 7379562406379015110684) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713788998) (lf 7896161339924160348238) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 1062926485121597452) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682645) (lf 963864889196724268) (lf 909830483788398648) (lf 121506840682645)) (node (lf 1564847) (lf 8855337967672552390696) (lf 1564847) (lf 1564847)) (node (lf 6241853473) (lf 14965997604) (lf 6241853473) (lf 6241853473)) (node (lf 141304224522429) (lf 7453286327881157722132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8486285992611741450374) (lf 116553870311459) (lf 8117477227315245695044) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 7896161321232462676012) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 945860937054306354) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375389) (lf 16375513124) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 1098981670956531748) (lf 155659)) (node (lf 129205167038635) (lf 1135023667417153620) (lf 1044946171204403274) (lf 129205167038635)) (node (lf 7315497035) (lf 1135009369000722484) (lf 7315497035) (lf 7315497035)) (node (lf 8855486620552901755048) (lf 122610311200824) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42333143965709) (lf 3309923) (lf 134151828045866) (lf 42333143965709)) (node (lf 33538661834789) (lf 1135017065582231568) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 8855365002464456196160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837160) (lf 9395535884) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1499287) (lf 756694358065217564) (lf 129755660517446) (lf 1499287)) (node (lf 1548349) (lf 8043735265026314502172) (lf 1548349) (lf 1548349)) (node (lf 12691900403601495457864) (lf 122604942032908) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955258445950943288) (lf 909804096448970764) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1826977) (lf 131954482479156) (lf 1062960569982206008) (lf 1826977)) (node (lf 97926681115943860034904130) (lf 7822203208151649861676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 12819185706) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 8707745989688981749780) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 111056580591652) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 954848888546885648) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 136347495530548) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3309941) (lf 8707746001783609655338) (lf 3154255887)) (node (lf 93091568025198314593337380) (lf 1080981565829988368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 8043735289215570313288) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 7231889365801174908940) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107389979) (lf 954870333855924252) (lf 129757942218856) (lf 6107389979)) (node (lf 68723839311901) (lf 7895981175048344272936) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241869909) (lf 122605479067668) (lf 6241869909) (lf 6241869909)) (node (lf 16980599019) (lf 891794094777729044) (lf 16980599019) (lf 16980599019))) (node (node (lf 270353) (lf 900827140340645946) (lf 882808886963765308) (lf 270353)) (node (lf 98530627489893313900199942) (lf 9150404810258172526636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 12819333180) (lf 6778560549) (lf 6778560549)) (node (lf 1056889) (lf 8707854076080038838292) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9666409167489918418951) (lf 3227973) (lf 11140530214) (lf 9666409167489918418951)) (node (lf 61026049810471) (lf 900814488306286608) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948873) (lf 900819986133090358) (lf 7583948873) (lf 7583948873)) (node (lf 139104127639725) (lf 1099000917913403462) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 120958225186866) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 85767007666204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 1080980466318344268) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320661) (lf 129751768203276) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 51131384569869) (lf 1134999476013858856) (lf 7748515314347014651954) (lf 51131384569869)) (node (lf 1135012671898730668) (lf 7822239234749645635624) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 139103053766813) (lf 122607492284452) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 103364025614356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 1135012670153392192) (lf 1062952873400926268) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 8043681230626878980140) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 15839256684) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 1044928579017981988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138699) (lf 3227987) (lf 1062940778772758566) (lf 1138699)) (node (lf 63225878470707) (lf 864791188308672528) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 9298023806540972556346) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 129755190755416) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981059645553156114) (lf 105564055535632) (lf 115461338054716) (lf 10182981059645553156114)) (node (lf 94905178124558541550665770) (lf 7896071240443822080028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804116066455) (lf 8855401038958056620110) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 846753701665669132) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386137229) (lf 1135001675037114412) (lf 1062952873400696888) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 963862685006004264) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876645) (lf 129757338239012) (lf 876645) (lf 876645)) (node (lf 139104127525053) (lf 846758097833099284) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31338833174565) (lf 119857706909772) (lf 8707809066472044118084) (lf 31338833174565)) (node (lf 58829174317131) (lf 9150548925446248644652) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803303) (lf 1004423675128807474) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 891810587452260388) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 107758045659172) (lf 1138821)) (node (lf 129205167022219) (lf 1135024766928781398) (lf 990907372917162066) (lf 129205167022219)) (node (lf 42336231399437) (lf 1135012667535654964) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 134153237332024) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098442) (lf 3228009) (lf 891806189405798442) (lf 81000834017453136398098442)) (node (lf 64324987412517) (lf 119852807847952) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610195) (lf 9298113881832055013440) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663525096) (lf 891789696731217932) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12282159239) (lf 878297595318222876) (lf 134153975529546) (lf 12282159239)) (node (lf 68723839311931) (lf 8043744272225569259548) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398212635) (lf 1004410478438940684) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283625) (lf 8707809035685718540300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1826971) (lf 864791194952532022) (lf 1098993765584617528) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 900814488306352172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 105014769418282) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 8117459186528457113620) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 1062964968028782628) (lf 4630618117)) (node (lf 59927477723149) (lf 92362466721808) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197556295) (lf 1080977167783411764) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 1004423676336767044) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3424633) (lf 8707809052178392956970) (lf 13892706443)) (node (lf 30239992635415) (lf 756690504405811228) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 9150548940839411433544) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 8117333081340843999244) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 1116999920441557020) (lf 882803388063350834) (lf 14698127515)) (node (lf 68723570745373) (lf 819747494782468136) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294557) (lf 1004413777510744084) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 990873288056274964) (lf 16846315707) (lf 16846315707))) (node (node (lf 1581217) (lf 954870335869190202) (lf 9002893916859104002108) (lf 1581217)) (node (lf 113812943986823) (lf 9297996777246626889772) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443613413) (lf 13289119814) (lf 16443613413) (lf 16443613413)) (node (lf 17249050873) (lf 91263223513124) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1630343) (lf 3162439) (lf 11140792358) (lf 1630343)) (node (lf 131403384971431) (lf 1080958476085461008) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583948817) (lf 954863182198439990) (lf 7583948817) (lf 7583948817)) (node (lf 139104127590573) (lf 1062972121162809418) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 13086654499) (lf 13153894456) (lf 14161191059)) (node (lf 35737953558569) (lf 1134992876326256668) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 1080981565829988428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 7748434228663000907788) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86322065875085) (lf 819749701120606252) (lf 7748524321546269409330) (lf 86322065875085)) (node (lf 1135012671898615964) (lf 864783492532666408) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1135028616763703452) (lf 122608163455012) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067245757) (lf 9932832788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100617059377319) (lf 954873085252239432) (lf 8707908141265799938108) (lf 100617059377319)) (node (lf 57730333745223) (lf 927836086473424940) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 122607492333618) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 13153894436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597722763) (lf 3277145) (lf 8560172046994641551398) (lf 9597722763)) (node (lf 133603213631667) (lf 900825483422728208) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953392339) (lf 9298113878533520130106) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 1062972122370768988) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312403) (lf 10939367440) (lf 129754989428796) (lf 10537312403)) (node (lf 103916399648923) (lf 7822320292945868685340) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108007568553853078) (lf 8855419056655101018196) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 7305793435686459179020) (lf 16577880279) (lf 16577880279))) (node (node (lf 6936696433977169445004) (lf 107214597963828) (lf 945863679390810168) (lf 6936696433977169445004)) (node (lf 1153027620231151776) (lf 1134999473396219944) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942187) (lf 12819152934) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 81369766494228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1333122668064743462) (lf 136352529055820) (lf 1098986069003272260) (lf 1333122668064743462)) (node (lf 99740291179273090748661770) (lf 954858784151732270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915945) (lf 1099000916571226162) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 103358120001572) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 909835981346619428) (lf 1138823)) (node (lf 8633913990596238000266) (lf 1135043458626453624) (lf 8560280157574954451026) (lf 8633913990596238000266)) (node (lf 6241755205) (lf 963880277192015924) (lf 6241755205) (lf 6241755205)) (node (lf 8255266891) (lf 1004411581171810364) (lf 8255266891) (lf 8255266891))) (node (node (lf 95118293049477) (lf 3244397) (lf 990885382684344362) (lf 95118293049477)) (node (lf 64325524332597) (lf 954876376337989648) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995624981) (lf 981894675969966152) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332435) (lf 990868890009763852) (lf 8255332435) (lf 8255332435))) (node (node (lf 1319061) (lf 878301993364799516) (lf 134154512400466) (lf 1319061)) (node (lf 33539064438813) (lf 774711498374479912) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003542139083) (lf 990896930777956364) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905708437736) (lf 1062926485121859596) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1564815) (lf 107214598144054) (lf 1062970465587003448) (lf 1564815)) (node (lf 1026930679425286276) (lf 981879282806980652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 1004418177033715754) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 945837291514511380) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1155205) (lf 3375425) (lf 129749620555812) (lf 1155205)) (node (lf 130304812884109) (lf 927833887449874448) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978770998051014) (lf 1135023662652096564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722466349) (lf 1099000917779185732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837190347636870) (lf 3219847) (lf 1098971775352111146) (lf 927837190347636870)) (node (lf 93696104730989123407757334) (lf 7084324429206577840156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 954876376337989708) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329300533) (lf 103363488743436) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14698111115) (lf 864783498371137576) (lf 97862440910898) (lf 14698111115)) (node (lf 103916399599773) (lf 92364077432872) (lf 103916399599773) (lf 103916399599773)) (node (lf 6241820701) (lf 1062972117538930708) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 1135009371618508858) (lf 9002902924058358759484) (lf 417827)) (node (lf 118211393151111) (lf 7896071249239915102252) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 14094426194) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 11408850980) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 134151559610406) (lf 13355901063)) (node (lf 1071961176664260774) (lf 105557411659792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583932433) (lf 8855401025763917086774) (lf 7583932433) (lf 7583932433)) (node (lf 1135039063399415980) (lf 1062972121699680338) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161240211) (lf 107213658325008) (lf 720952) (lf 14161240211)) (node (lf 66524816023605) (lf 7822257242551085383708) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426915254355) (lf 1117012562409111628) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135043461982863572) (lf 891789696731381772) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 121506572230797) (lf 900827139401121836) (lf 9002920932959310135346) (lf 121506572230797)) (node (lf 516143) (lf 9298023796645367906344) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 122608834625572) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 134150351650836) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 100617059360903) (lf 1117002671837872200) (lf 8707755023276515573828) (lf 100617059360903)) (node (lf 7047159881) (lf 1080958476085723180) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 1004410480989077554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 720932) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11476787339) (lf 3277149) (lf 97867943788586) (lf 11476787339)) (node (lf 1089973376620322978) (lf 1080969471201902608) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410819158163) (lf 9150485886046581620800) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040714415) (lf 1099008066416705644) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295474325) (lf 116561319460880) (lf 115461874925636) (lf 14295474325)) (node (lf 138001394393243) (lf 954848888547278876) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526426882133) (lf 9298239993616737894484) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 8117450174931155845132) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 109964249595956) (lf 1098986069003108408) (lf 8117414155484147122316)) (node (lf 581699) (lf 9150539916047970631720) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1004406082137194534) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 7748479269057321205780) (lf 1007727) (lf 1007727))) (node (node (lf 32438747504683) (lf 1080977171206242382) (lf 9003074065242245660740) (lf 32438747504683)) (node (lf 129206509461643) (lf 1080959575597350958) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835899593) (lf 122608700391480) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 120952453529636) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 990895278289027108) (lf 155653)) (node (lf 96218878664843) (lf 981901280086278228) (lf 8707809069770579001418) (lf 96218878664843)) (node (lf 8634058124478159274122) (lf 900822184887795764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835670185) (lf 12818513976) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 120957688315946) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 954873077803057168) (lf 31339638579237) (lf 31339638579237)) (node (lf 8043744303020015894674) (lf 1080969471202000960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 666609716570521612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 136352529055760) (lf 134153572876356) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 1134992876326453276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901717) (lf 122608700391487) (lf 8120901717) (lf 8120901717)) (node (lf 66528305946681) (lf 8707754992490189996044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319063) (lf 117660831105076) (lf 111056580591672) (lf 1319063)) (node (lf 1663171) (lf 783720896652492844) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1004423674323501094) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 7748515297854340235284) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3424567) (lf 1062958370958917668) (lf 1335435)) (node (lf 59926403964965) (lf 900805692213133328) (lf 1098999263142838360) (lf 59926403964965)) (node (lf 7315496973) (lf 117653516156980) (lf 7315496973) (lf 7315496973)) (node (lf 15906726059) (lf 1004423675799896124) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 3482023) (lf 7305793452179133595690) (lf 774704907278172292)) (node (lf 64325524299813) (lf 1080980466318344208) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672078421) (lf 8043708267617806041160) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662515) (lf 93467883945996) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 89620667269148) (lf 127558113624156) (lf 6107144219)) (node (lf 68723839311925) (lf 774711499985092648) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029609626) (lf 12819005460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 81367618846740) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346525) (lf 1135007172595253302) (lf 7305793462074738245692) (lf 4362346525)) (node (lf 47834057990151) (lf 819749695282135084) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 14966734898) (lf 7315693605) (lf 7315693605)) (node (lf 1056893) (lf 1044916484390453268) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 93469628776486) (lf 13221666949)) (node (lf 129754989961356) (lf 819749693805658128) (lf 129754989961356) (lf 129754989961356)) (node (lf 647245) (lf 864791189114060854) (lf 647245) (lf 647245)) (node (lf 110016824868412175078228012) (lf 1062958376529264710) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5570224147) (lf 3539325) (lf 108863597101106) (lf 5570224147)) (node (lf 1107989974220161190) (lf 9297933718055750565916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510330671253) (lf 1135020364117164108) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676543674628493180980) (lf 9395961868) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 33537050976269) (lf 1080956280485314600) (lf 8117414167024857743410) (lf 33537050976269)) (node (lf 139101174472861) (lf 7084369471799921393704) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121517887267174711324) (lf 1564708) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 114852675792889672658419772) (lf 7748398204264028389396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274414894044227608610) (lf 927848738507571264) (lf 945859281747066940) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 7600959372857044434988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 14967079004) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 945849385739436068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646725) (lf 3342667) (lf 909818389160460326) (lf 1646725)) (node (lf 32439284441139) (lf 131948911951888) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 7822284280641524072506) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 122610311200856) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 13086654480) (lf 107764756545596) (lf 46732801187861)) (node (lf 33539064487979) (lf 864776895462899740) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164807) (lf 8043735292514105196622) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 1098955282677432332) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638221) (lf 981879287706239020) (lf 103359999082552) (lf 103914654638221)) (node (lf 1581121) (lf 9150485872852442087464) (lf 1581121) (lf 1581121)) (node (lf 1056857) (lf 120959097602084) (lf 1056857) (lf 1056857)) (node (lf 139104664527069) (lf 7748434233061047418900) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8486322021408760414342) (lf 116559171977292) (lf 8707773037675025088580) (lf 8486322021408760414342)) (node (lf 127556839325892) (lf 8043735273822407524396) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751456828358694338600) (lf 1004418177570586674) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391773) (lf 97860293378084) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 891820483057057828) (lf 286739)) (node (lf 102816082649227) (lf 981902379597906006) (lf 1062960569982320714) (lf 102816082649227)) (node (lf 5167996941) (lf 900825483422728244) (lf 5167996941) (lf 5167996941)) (node (lf 9150634525732254580904) (lf 127556167467064) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42334217707533) (lf 3342691) (lf 801734195918815274) (lf 42334217707533)) (node (lf 33538661834773) (lf 113254932774928) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 9150512907644345892928) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 76969572335628) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1761431) (lf 878294296783290396) (lf 13556711498) (lf 1761431)) (node (lf 35738222026805) (lf 8855392004271011168284) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 1004393985764278284) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 8117477196528920117260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269911) (lf 138549404860468) (lf 115454627168312) (lf 1269911)) (node (lf 97926090784102505085681668) (lf 819749693805723692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 14966669354) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 9002893894868871446548) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1062960569982205988) (lf 1089541)) (node (lf 33538124849165) (lf 1080949679992307728) (lf 33538124849165) (lf 33538124849165)) (node (lf 59929625468941) (lf 138546787221556) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250155) (lf 945863679390810175) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3342709) (lf 8707755008982864412714) (lf 5301739535)) (node (lf 93091568025198314593337364) (lf 1117024657037197328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 9150539933640156676168) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315699) (lf 7305676342096147333132) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 963877533110681628) (lf 134155988795496) (lf 10537361555)) (node (lf 33538661785629) (lf 8855211866882985787432) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241869901) (lf 1004406080929234964) (lf 6241869901) (lf 6241869901)) (node (lf 16980599003) (lf 909808493555646484) (lf 16980599003) (lf 16980599003))) (node (node (lf 532513) (lf 102265520750650) (lf 8117450201319434911804) (lf 532513)) (node (lf 98531217785703672605851654) (lf 7084387488397454164012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 14966816828) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 9003001981259928535060) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1171591) (lf 3260741) (lf 103365233573926) (lf 1171591)) (node (lf 11142328850567594852366) (lf 94563100622864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302198289) (lf 7822320307239519846454) (lf 5302198289) (lf 5302198289)) (node (lf 139104396091621) (lf 1004418179181199434) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3441023) (lf 129754318340146) (lf 10134659219)) (node (lf 35737953558581) (lf 927827290380206108) (lf 35737953558581) (lf 35737953558581)) (node (lf 990909030104334484) (lf 1117009263874179148) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 134149814779916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127537679366701088780) (lf 1135014319756378152) (lf 882803389405626418) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 9150404808059149271080) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053717661) (lf 12818251812) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792886373586534460) (lf 107762072190996) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368103) (lf 109962102145096) (lf 1098981670956761148) (lf 1368103)) (node (lf 57729259987013) (lf 8855337969871575646252) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 15839518828) (lf 16040911047) (lf 16040911047)) (node (lf 3490055) (lf 11945787428) (lf 3490055) (lf 3490055)))) (node (node (node (lf 2885787659) (lf 3277139) (lf 7231970444888118886438) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 100060658843664) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222141603906) (lf 900822185156345914) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 129757338239064) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981059645083369476) (lf 107215269134352) (lf 12617187388) (lf 10182981059645083369476)) (node (lf 94905178124558541550665754) (lf 8043645193033766928412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951430) (lf 9150548944137946316878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 8117414146134136815628) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 107214061076526) (lf 1098981670956531768) (lf 121506572181645)) (node (lf 11806492703664705601568) (lf 981877083783921704) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942181) (lf 134153237332004) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 891794094777892884) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727112241189) (lf 119859854393420) (lf 9002956971651933814852) (lf 57727112241189)) (node (lf 58829979623499) (lf 9298140892434703007788) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404873) (lf 1044940128856637490) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408159) (lf 945853783786012708) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1044942872669356068) (lf 1204357)) (node (lf 6862972516324592599178) (lf 1080983770423492698) (lf 1044950569250914386) (lf 6862972516324592599178)) (node (lf 59929625469003) (lf 109956263641140) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 134155384815672) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000834017453136196747268) (lf 3260777) (lf 909820588183715882) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 131948912148496) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369429) (lf 927851479636213832) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 909804095509135372) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 89620667072540) (lf 14093582418) (lf 14429642887)) (node (lf 33539064504365) (lf 9150566931048665137180) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696388745191374874) (lf 1004411577950584844) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153058410315284712) (lf 9002956940865608237068) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237135) (lf 900819991971561526) (lf 120952453791800) (lf 1237135)) (node (lf 117111478853765) (lf 94563100688428) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1004410480452206634) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023647) (lf 7748542319452104507412) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 1098993765584617508) (lf 2483200005)) (node (lf 103915460059277) (lf 819747494782369808) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435743043599) (lf 963886874261880884) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 1044942878508122180) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222791) (lf 3449251) (lf 9002956957358282653738) (lf 11745222791)) (node (lf 65424633258023) (lf 9297915703657241051164) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 9150566955237920948296) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 8560054939110678544396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627475) (lf 1134996726765027356) (lf 891810587452309554) (lf 12550627475)) (node (lf 106115557187757) (lf 837761893560385576) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718605853) (lf 1004418175557320724) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 1044916484390027284) (lf 16846250203) (lf 16846250203))) (node (node (lf 303139) (lf 963877535123947578) (lf 7453376421863937851452) (lf 303139)) (node (lf 127008023060679) (lf 7379562415175108132908) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 14966898758) (lf 15906676933) (lf 15906676933)) (node (lf 17249050865) (lf 846767993437601828) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 120957419880486) (lf 11208351879)) (node (lf 131403384971407) (lf 95662612267024) (lf 131403384971407) (lf 131403384971407)) (node (lf 630857) (lf 1080963973643862070) (lf 630857) (lf 630857)) (node (lf 1135039063399416036) (lf 1099000918181838922) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013723795) (lf 89620666875920) (lf 13288128568) (lf 12013723795)) (node (lf 66524816023607) (lf 6863008536317934354460) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653250196) (lf 1117010363385823308) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 9002812825677532119052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386186389) (lf 837764099630121004) (lf 8117459203021131530290) (lf 103914386186389)) (node (lf 532543) (lf 7822284270745919422504) (lf 532543) (lf 532543)) (node (lf 138553297944732) (lf 107764957872164) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067180253) (lf 120956211920916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 96218610196615) (lf 963880284506996808) (lf 9003056046445689634876) (lf 96218610196615)) (node (lf 5973286981) (lf 954857684640301100) (lf 5973286981) (lf 5973286981)) (node (lf 15503777959) (lf 860290894866645042) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 13288128548) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10403029131) (lf 3359067) (lf 8560235097389424853030) (lf 10403029131)) (node (lf 133602945163411) (lf 105558217064464) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092925651) (lf 9298276008120105762874) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 1098999268176199772) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408787) (lf 13086851088) (lf 134153036005436) (lf 14295408787)) (node (lf 138001394393267) (lf 8043681221830785957916) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798001593970114710) (lf 9150566961834990714964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 7453367388276404027404) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117288054694580748428) (lf 102265520603188) (lf 107758045659192) (lf 8117288054694580748428)) (node (lf 140750441922720) (lf 7896134297435675148328) (lf 140750441922720) (lf 140750441922720)) (node (lf 876579) (lf 14966636582) (lf 876579) (lf 876579)) (node (lf 9335178535360133824700) (lf 990873288056438804) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637749927) (lf 138549404860492) (lf 8560280149878373056580) (lf 15637749927)) (node (lf 99740291233316286277107722) (lf 900815588086579246) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803301) (lf 105015977410616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 107756703383588) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 945864778902454308) (lf 1204359)) (node (lf 8633913991695749628042) (lf 774704900767711248) (lf 9003002015344788996178) (lf 8633913991695749628042)) (node (lf 7315497029) (lf 1080973869248479284) (lf 7315497029) (lf 7315497029)) (node (lf 7181262891) (lf 1004413780195098684) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907278172292) (lf 3260781) (lf 1062942977796014122) (lf 774704907278172292)) (node (lf 31339638464533) (lf 963883575726948368) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 1080973869248512072) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 1044912086343516172) (lf 7718199347) (lf 7718199347))) (node (node (lf 10738647188) (lf 837759151358033948) (lf 14764703832) (lf 10738647188)) (node (lf 68723570860077) (lf 6715389554328785485864) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733373595) (lf 1062972117002059788) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754200477928) (lf 8707854071681992327180) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1826959) (lf 963877534855512118) (lf 1098999263142838328) (lf 1826959)) (node (lf 8412670170696942895236) (lf 1080958476085526572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 122606955724842) (lf 7047258181) (lf 7047258181)) (node (lf 1827007) (lf 8117513229723985657876) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1220741) (lf 3408193) (lf 134148203937828) (lf 1220741)) (node (lf 103365704237196) (lf 963862685005709328) (lf 103365704237196) (lf 103365704237196)) (node (lf 999912930287337614) (lf 981902372551442484) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68726792233005) (lf 1004413780866187334) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2214731789) (lf 3375485) (lf 8707908131370195288106) (lf 2214731789)) (node (lf 100617327796375) (lf 7379472334386467536924) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 963883575726948428) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 107761535320076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14698373275) (lf 92369916100648) (lf 1044932977064607794) (lf 14698373275)) (node (lf 139100906021037) (lf 954855485616848936) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369933) (lf 1099000914557960212) (lf 8389369933) (lf 8389369933)) (node (lf 68727732084797) (lf 7231871355800711905300) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1368227) (lf 1135014320964337722) (lf 7748542341442337062972) (lf 1368227)) (node (lf 8486466157489772093634) (lf 8043645201829859950636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 14966997074) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 93462246801444) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 801731996895559718) (lf 13356032135)) (node (lf 1071961176664260750) (lf 109955995041808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 925769) (lf 9150566945342316298294) (lf 925769) (lf 925769)) (node (lf 1135037413930598572) (lf 1098993765584617535) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161436819) (lf 94568939094032) (lf 14764703800) (lf 14161436819)) (node (lf 66524279119913) (lf 7896044218846057807900) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106587159) (lf 1135026961187029068) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117027414004498644) (lf 909804095509299212) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121508719730843) (lf 94568939356204) (lf 8117513246216660074546) (lf 121508719730843)) (node (lf 1581247) (lf 900812289551695912) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 122609103093796) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 6936777493816350752788) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 127005875364007) (lf 1135017070347386952) (lf 9002902928456405270596) (lf 127005875364007)) (node (lf 128106595147973) (lf 1116987273641558060) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 891817741525762098) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 14764703780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13624270987) (lf 3318163) (lf 11408965674) (lf 13624270987)) (node (lf 1089971177395601554) (lf 1116998268757737488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605361377491) (lf 9298059838636526469184) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 81373255860236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408773) (lf 117660831105040) (lf 13154058308) (lf 14295408773)) (node (lf 102816351084699) (lf 963856087936237596) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401673) (lf 9298276022413756923988) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 8707745985290935238668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414157133615890572) (lf 10939367476) (lf 909835981346619448) (lf 8117414157133615890572)) (node (lf 614467) (lf 8855401018067335692328) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1004410480183771174) (lf 1990885) (lf 1990885)) (node (lf 1007679) (lf 846758099712180244) (lf 1007679) (lf 1007679))) (node (node (lf 90068884478223274941366282) (lf 1080977173353726030) (lf 8707773038774536716358) (lf 90068884478223274941366282)) (node (lf 1053962173398212802) (lf 864791188308672564) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835899561) (lf 108864469516344) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 129749620293668) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 1044938474622779428) (lf 548869)) (node (lf 129204361732267) (lf 1080980471888609364) (lf 9002956974950468698186) (lf 129204361732267)) (node (lf 5167996997) (lf 102259682132020) (lf 5167996997) (lf 5167996997)) (node (lf 9150666052579048063176) (lf 14965997624) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3195235) (lf 127554758180906) (lf 1155085)) (node (lf 31339638579221) (lf 981894675969933328) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 1116998268757835840) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 8559955859918876213260) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237139) (lf 138549404860432) (lf 13288276038) (lf 1237139)) (node (lf 9224227824150619963546) (lf 8855364982673246896156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865737) (lf 1004384090159480844) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 9002902897670079692812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319055) (lf 119859854393396) (lf 990902974870536248) (lf 1319055)) (node (lf 1728707) (lf 6862972516317008347180) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1062972118746890278) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 882786896731209748) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3506487) (lf 1098987168514752548) (lf 1597579)) (node (lf 33538124898317) (lf 85767007469584) (lf 1099008059235991640) (lf 33538124898317)) (node (lf 59929625468997) (lf 119852807847988) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 1099000917242314812) (lf 16040943819) (lf 16040943819))) (node (node (lf 94568470126724) (lf 3178869) (lf 7453367404769078444074) (lf 94568470126724)) (node (lf 64325524299797) (lf 1117009263874179088) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133264076821) (lf 9150512912042392404040) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880275) (lf 765688906225369100) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959644179) (lf 107212853313564) (lf 129757136912476) (lf 3959644179)) (node (lf 35738221912093) (lf 7600833269868454576168) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956382669815962) (lf 14966489108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 846758097832935444) (lf 8255135803) (lf 8255135803))) (node (node (lf 270365) (lf 1135014320695902262) (lf 7453367414664683094076) (lf 270365)) (node (lf 56630151012359) (lf 7600878308063751618604) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852564549) (lf 1564728) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 1062930883168370708) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3178821) (lf 6936741474914936373286) (lf 1105927)) (node (lf 1433647) (lf 837764092583575568) (lf 1433647) (lf 1433647)) (node (lf 5302231057) (lf 7822284278442500816950) (lf 5302231057) (lf 5302231057)) (node (lf 139104396091627) (lf 1062972120894373958) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570256915) (lf 3359103) (lf 115460666966066) (lf 5570256915)) (node (lf 1107989974220161174) (lf 837755296490618908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134705007206549) (lf 963886874261880908) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187076642734132) (lf 120955675049996) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 51129237020685) (lf 1080971124227833896) (lf 9002857882564526833714) (lf 51129237020685)) (node (lf 139100905906333) (lf 7379517376979811090472) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103053766869) (lf 1826852) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 97866467393556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274378863047984037892) (lf 1080969474624847936) (lf 990895278289256508) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 7822320301741961707564) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 15570821224) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 93464394285092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646761) (lf 3162451) (lf 945847186716295206) (lf 1646761)) (node (lf 63225610018867) (lf 136347495333904) (lf 63225610018867) (lf 63225610018867)) (node (lf 50033618231379) (lf 7896071256936496496698) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 127550328864831) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836931262867980292) (lf 100066497314832) (lf 108864268189756) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 7600923335263932383260) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 8855392031758801862734) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 7305757406889440149516) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 1080958479508570156) (lf 990895278289027128) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 927833887450169384) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585337443753328672) (lf 122610311200804) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 139104664527037) (lf 801722103438393364) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486322024707295297670) (lf 116561319460940) (lf 945863679793578052) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9150539918246993887276) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 122607492595762) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490077) (lf 846774590507466788) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 909834881834975268) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 1080981571400237142) (lf 1098989367538155594) (lf 129205167055019)) (node (lf 51132458688581) (lf 105558217064500) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579047833768) (lf 129755190755384) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42334217805837) (lf 3178857) (lf 846770192461004842) (lf 42334217805837)) (node (lf 64325524299827) (lf 116553870311440) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076883) (lf 9298086860234290741312) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753663541484) (lf 846753699786424332) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282159251) (lf 774708756574732316) (lf 120959835799626) (lf 12282159251)) (node (lf 35738222026797) (lf 9150539909450900865052) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398278219) (lf 12818939916) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 8707773006888699510796) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269903) (lf 138551552344116) (lf 990907372917112888) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 837764092583641132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 860285396771553322) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 7453376399873705295892) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 115454627168292) (lf 1409392645)) (node (lf 59927477723173) (lf 1134992876326060048) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 954876376337989684) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 1004418178778546244) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3252619) (lf 9002902914162754109482) (lf 3154239495)) (node (lf 1499191) (lf 756690502795198492) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 9298113886230101524552) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 7748398199865981878284) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 134156257230956) (lf 10537361547)) (node (lf 68723570810925) (lf 9150359772062875484200) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369947) (lf 1004410478975811604) (lf 8389369947) (lf 8389369947)) (node (lf 16980598971) (lf 945837291111481364) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319069) (lf 107214866579514) (lf 8560172059089269456956) (lf 1319069)) (node (lf 98531217821732469624815622) (lf 7822257251347178405932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 13154902084) (lf 16443580645) (lf 16443580645)) (node (lf 1056881) (lf 765703198936973348) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1237127) (lf 3293509) (lf 107763280150566) (lf 1237127)) (node (lf 11142328850567594819598) (lf 927836086473162768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 925775) (lf 7896107283534492270646) (lf 925775) (lf 925775)) (node (lf 132507057823917) (lf 122609103208522) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403094675) (lf 3506559) (lf 134152364916786) (lf 10403094675)) (node (lf 31339772813353) (lf 954848888547082268) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364884) (lf 1135023662652096588) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028069) (lf 801717703244398604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280084) (lf 94568939159596) (lf 9002893911361545863218) (lf 85837127663781805736280084)) (node (lf 9298023808194401632412) (lf 7084387486198430908456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 138553297944788) (lf 14965735460) (lf 138553297944788) (lf 138553297944788)) (node (lf 139105067245805) (lf 108861583835156) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 30239724216359) (lf 109964249628744) (lf 8707854098070271393852) (lf 30239724216359)) (node (lf 5973286983) (lf 9150485875051465343020) (lf 5973286983) (lf 5973286983)) (node (lf 16040911015) (lf 16376127604) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 458788) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5033271307) (lf 3293523) (lf 846767995316830246) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 1116992771199516688) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 9298059835337991585850) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 134153237332056) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980840616371454885892) (lf 109962102112272) (lf 120958896275516) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 9298023790048298139676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 999917328870719638) (lf 9150666037728258162766) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 8560136003903971360780) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730837) (lf 95668450983982) (lf 891820483057057848) (lf 121508719730837)) (node (lf 11806492703664705568800) (lf 1080956277062467624) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 134155384815652) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 909808493555810324) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57728185999399) (lf 131952334995532) (lf 990899676335767620) (lf 57728185999399)) (node (lf 58829979639883) (lf 9150666019036560490540) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404841) (lf 1062972119552196658) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473695) (lf 97862440861732) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 1062957271447273508) (lf 1335429)) (node (lf 8633913991695816810658) (lf 1117012567442522202) (lf 1062964968028831826) (lf 8633913991695816810658)) (node (lf 51132458688525) (lf 927851479636181044) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 1004410481660166204) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136398098436) (lf 3342697) (lf 945849385739550762) (lf 81000834017453136398098436)) (node (lf 33538930286629) (lf 136347495530512) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995625029) (lf 954873077803089992) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 945832893064970252) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 107212853116956) (lf 120960372670546) (lf 14429905047)) (node (lf 33539064504349) (lf 9298140883638609985564) (lf 33539064504349) (lf 33539064504349)) (node (lf 12765696388745191309338) (lf 1004418175020449804) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153058410315284712) (lf 990868890010189836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1564823) (lf 900827140072210486) (lf 129749620555832) (lf 1564823)) (node (lf 1026937276696404162) (lf 927836086473228332) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876069) (lf 1004411579963850794) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 8117477200926966628372) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 120952453791780) (lf 4630683653)) (node (lf 130304812884139) (lf 900812289282998288) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717255) (lf 981901273039798324) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 1062972120760156228) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3539321) (lf 990885382684606506) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 774704901304713244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 9298239987019668127816) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867061) (lf 97865930522636) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 909824986230226994) (lf 14698111123)) (node (lf 106115557187741) (lf 864783491727261736) (lf 106115557187741) (lf 106115557187741)) (node (lf 6241820749) (lf 122605479329812) (lf 6241820749) (lf 6241820749)) (node (lf 16846250171) (lf 1062930883167944724) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 981891933633462330) (lf 7748524327043827548220) (lf 319523)) (node (lf 118210990497927) (lf 864785691555921964) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 13557555274) (lf 16443547845) (lf 16443547845)) (node (lf 17249050817) (lf 91265370996772) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 127554489745446) (lf 13355835527)) (node (lf 131403384938639) (lf 1080959575597105168) (lf 131403384938639) (lf 131403384938639)) (node (lf 925773) (lf 1116992771199696950) (lf 925773) (lf 925773)) (node (lf 9298240007368016167084) (lf 122609640079442) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 107212852920336) (lf 13556596792) (lf 14161207443)) (node (lf 66524279136297) (lf 7084387479601361141788) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 1135024762163740748) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 846753699786588172) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506572230805) (lf 864785697394393132) (lf 9002902918560800620594) (lf 121506572230805)) (node (lf 516155) (lf 7896071247040891846696) (lf 516155) (lf 516155)) (node (lf 138553297895580) (lf 122608700391460) (lf 138553297895580) (lf 138553297895580)) (node (lf 139105067180221) (lf 127553281785876) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100616656707719) (lf 981894683016511560) (lf 7453376426261984362564) (lf 100616656707719)) (node (lf 7047028805) (lf 963864884029259820) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 1004406082942500914) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391763) (lf 13556596772) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11476770955) (lf 3391835) (lf 1044926379995103270) (lf 11476770955)) (node (lf 133603213598867) (lf 927847081589604368) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211795902611) (lf 900825483691229248) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911055) (lf 1099000919389798492) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108525670547) (lf 113260637044752) (lf 108864805060676) (lf 117108525670547)) (node (lf 103916399583387) (lf 9298059818845317169180) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401685) (lf 9298140914424935563348) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 7748515293456293724172) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939732) (lf 107214866432052) (lf 990899676335603768) (lf 8117414157133615939732)) (node (lf 1597507) (lf 8855364989270316662824) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1004400584578973734) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872510601273245884) (lf 1062930883168108564) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15570641062) (lf 138551552344140) (lf 8707854102468317904964) (lf 15570641062)) (node (lf 99740291233317385788735498) (lf 7896107279136445759534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388489) (lf 122608163455032) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195173) (lf 111055640920100) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 108857557303332) (lf 1335431)) (node (lf 1417261) (lf 85765396856848) (lf 9003074072938827055186) (lf 1417261)) (node (lf 5167947789) (lf 1135017065582231604) (lf 5167947789) (lf 5167947789)) (node (lf 16040960235) (lf 1004418178241675324) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771370446980) (lf 3309933) (lf 1098971775351849002) (lf 85771370446980)) (node (lf 64325255864357) (lf 1080977167783411728) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 1117002666804346952) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 1062926485121433612) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 878304192388087836) (lf 15570108504) (lf 1269787)) (node (lf 68723570860061) (lf 6862963506918730334248) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 1099000914021089292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754200461544) (lf 8707908114877520871436) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 8191210140627507527822) (lf 981884785264377910) (lf 1062977062656868408) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 1135001672419278892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 1004423674591936554) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 8707809040083765051412) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1613957) (lf 3440961) (lf 1098999263142838308) (lf 1613957)) (node (lf 129754989961386) (lf 1080956277062172688) (lf 129754989961386) (lf 129754989961386)) (node (lf 1071978770998050958) (lf 1135026961187029044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 110016824881924623630630988) (lf 1004418178912763974) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1204243) (lf 3391869) (lf 11945836594) (lf 1204243)) (node (lf 135801968418983) (lf 774704902915325980) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 981897974504865868) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 108861046964236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 8043618171440365453450) (lf 107213658619944) (lf 1062947375842525234) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 963862685005807656) (lf 139100906021021) (lf 139100906021021)) (node (lf 6241755165) (lf 122606686879780) (lf 6241755165) (lf 6241755165)) (node (lf 68727329366109) (lf 8560036929110215540756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1400995) (lf 900827140743299136) (lf 909830484728037436) (lf 1400995)) (node (lf 7896134315035445444742) (lf 9150449846254446313516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927751) (lf 1564760) (lf 7449927751) (lf 7449927751)) (node (lf 3162371) (lf 846770192460890148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3244363) (lf 6936777503711955402790) (lf 1384583)) (node (lf 1071961176664227982) (lf 5100699664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 598033) (lf 7379562422871689527354) (lf 598033) (lf 598033)) (node (lf 1135039063399366828) (lf 1098993770618060882) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7748434236364146507923) (lf 95668450738192) (lf 15570108472) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 9150422815860589019164) (lf 66524816023593) (lf 66524816023593)) (node (lf 65426915254343) (lf 1117024657037197388) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980628) (lf 945832893065134092) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88521223348365) (lf 107213927055404) (lf 9002956961756329164850) (lf 88521223348365)) (node (lf 1564859) (lf 7600959370658021179432) (lf 1564859) (lf 1564859)) (node (lf 761945) (lf 122609640030244) (lf 761945) (lf 761945)) (node (lf 141304224653533) (lf 7231925398996240449556) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6715398561535624495238) (lf 113260637044812) (lf 7748542345840383574084) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 1135001672419475500) (lf 13490512069) (lf 13490512069)) (node (lf 66527500509225) (lf 1004411580500721714) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 15570108452) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11476885643) (lf 3408225) (lf 103365502009386) (lf 11476885643)) (node (lf 1089973376418857106) (lf 1135012667535654928) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410953375891) (lf 927847081589702720) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 666609714423037964) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 119859854393360) (lf 120959433146436) (lf 954848892909928580)) (node (lf 138001260109995) (lf 981870486714155036) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901719) (lf 9150566962934502342742) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 7453376395475658784780) (lf 2039929) (lf 2039929))) (node (node (lf 221207) (lf 13086851124) (lf 1062958370958917688) (lf 221207)) (node (lf 680003) (lf 9150548923247225389096) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1004413778718703654) (lf 1876163) (lf 1876163)) (node (lf 14093889000144529899582) (lf 9002857866071852417044) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 90068884532266470469812234) (lf 1117005970372755534) (lf 9002920943954426413126) (lf 90068884532266470469812234)) (node (lf 981897982089117834) (lf 900819985864507444) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803273) (lf 122608834625592) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 134148203675684) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p30345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d445953679f1a47cc24a91eca6cb3eb48fc849f24394d8e3c1878b0ed94d861bc803701da4c2c1c844878d5e121a9afc387070213429aec12f013205ca9adc7b50ca21dba1dac55b0dee0ed42795359a20a3d6c24f911a890f037424353578f62159c96a8c48a6ab0e143178594860b0d7c18253538c2e01b42bb81fd111a203641c880ca6a306bc0c68176a69f034c244534da68a4d229a5cd671abe123c6b1534980a207929a3c5590ab6120a9a2c5d30b9e1e7a136c1bb04d94d0e1198e8aa6830e1c0698486a67f1cbc18252cd8f6a4b3299ec387090d4cee08582c8a67306f42e581e0849f02ac127430786be0c1a99bc35f0e5e0c1a99ac13102f14cce317808304354cc63d086b70e8d097e1b1825ea65f0d740d88370a65b3a9475d82291d954cae2ce85e4a653096c993c6790cea1652992c4d90a150e361bc838ca64706e403681fea61f2a04578808917853c36115930e9df73c349918efb08223c72991cf0d2646103c77e5323882a3c367878f0d084e3bd2990c423083e10348f1531f8f161e0438e531d8f461d1a98dc10d09e14c661af86a10d4a0c228fbc417082647da98bc03326214c561af86a10d4a0c0a989c1b900e207fa988c5a307254c3e21585a30c2e0de40dc806d006607fc4038392909f21f442747df90fa1f7a986c5b30ece1b62985c8510fc320e43f052618baa4982984c0e5029d4c1e2d685cb25cd4c163db8772a60719941ad80ab04990d161a293018f6e0dca1b6c7a506aa06b4194836ca5ff1e9c1b5477781321ddc02a802aa5fb0de420e85a3071d4bee93887f4a5f320543ec52f7a5ce1ecc3cf52f5870615742ad83c4a3f701c40fe48159172205280cd0190b5216948fd5019a02e168480c52f38b2a1b2432a52f181ba122a15cc35905714b4e1aa92d2a5df0e0c02b80b9078909d6015810f04ea0b1a976c07907fd4bae231844f15194ba641d880f9192203a3f2c8c10fc94b9e39587290b294b962988bd8814f189c33e40a38146004c05341e3837a078a971c079080149860de9260a5c318ac20083fd004a1cc42ca437586ba0dd296fc5af0da2182296ec72d0a961dca21fc55d017210fa96dc07908054b6639884790a454b5e2d686230cb14b56420888191062202969c1ad06dd4b46393812b05d94b3e1af8737259b19ac3cf52cb808a0e6a964c6af01ba09f2963c50f081233420bec69f0b2a1bb436e417b82f6060c0be52c58b3e0722961c5c300920eba960c6710d1d4afe01d809ea57b1194265471f8e5e1e7a38dc71f0f061c6a95dc7b50ed94ae644d87f8a56f1cfc2168644a56b1f0442352b3836a00c411881caa563185c1158642a55f06cc08e47dd835e04723e2c84d0f8a1f7407452ad82d60272955c01101414aa617b819ea54f0e3c952c6452547212c44dc8af11354a860ac809ca533059404e4807a532201a94fc041013d4a763e288a90d894a6e37d8117058d17760e385dd0c85216e42d92999172211a94bc1e900d14a5608d8119033d4a4e2d38037096a0e4a948c6870d0a1e7a947c6ad0e7209fa077c4a1018603ba946c5a90552072a945c6fb022e13c2944c7fb11461f72943c7fb0f8a1f7407652858e221c4c3cf528380860e6a940c66f0d1d49fe0c3818504be1e4c164527d8ce2097a93dc72d0a4549de03b809c800f102c0034693870a49da346c68d0f0a1a4a93cc615082a191293bc62f0106100293ac7370605033606780cd033d13ae27586fc887f19ec21f525386c6097291dc55d0cf6110a3bbc15302be02640cf80cd24751dd63ba87810eed48ee0de809f0056054c0af923a90c707049294007800e000c43152738aba10fa42cc87d10b1214e45c885a8f831f04429481987022062938c8b9100d217642a885ca4df105487f526d821a067a935c6170c2a429a436c7c510d9224600380010b760eb23e1c7c3112121563e18854a4d31c0476648638c2a0fca401c8bb100520662db84c9073d09661b182588f931f24431480191722002404c819115e202232fc111022a00aa32dc65f0af6196a087c113021e00aa933c109020e00aa1b9c35d06e5499639681330a45498e34785ad0d21498602e81e4a4bf0cdc0d8837298930d541b646e181a209f236dc6e10afa1b6a5a6cc4905b60b3416c8b4c9893497c62482cf16b1497e16882dd1689497675282312111496e7458fe104563eea92cc1bd04a20852634c2311d992ec66348321061a2ec42958bae98d3496463483150a562ef2634c52b18d149665dc9257862a319292ad255091e128c8b95255a2ea125c8c6525381a21a9413e5251830a06340bc5187a4a245dc2099186a4a3105c2149170a49b49348c5842b22e1493620c841322f149260c3818f02f1071e0da81c6a48b4924922924d20160a148a3524f8f121e041048306a493492414d8283052e3fc2923d24705360a5c7f1524d85120a7c7f3524b8a1e27b2922d2452493492414782a51fc949267ff828b2281491e7e782a521c549167f99131052645b2921d0f30d0643c291fd23f08ae1174920c463150148fe91f8a9508be327291fc45508b22a2291ec7890f0e015491dc059033d48e63c38781027a148a91bc043073d48d602080fea46712442518f9ca4630de4255838ca45f08cc1148ea4a45b08a41178fbaa45748ac78d8429244548ae21584271e2d) (ReplayFast.packedGroup 6 0x4fc29f9c7bd0d214fc6624874927df228c41e53ed81f203cc01553eb88e64c6a9f4c25904be19d410d53e78ffe2142087c10f05914f963de9310a7c71ce429341218242053a9f0c64f0b294f7e08582c6a7bb1ccc09a827706114f6e10192528fd31fa44624eb19d6208c485c53d980a2078a822c22520894f5e2e581e2a7ab16d41cb53d38f4e31229e8c1330a494f3e2ea83c2a79b049429a85178e46145a9e5d2b90c894f260d780fb02e94f1e09e87390a494f161d884410f2613ca9e1c7b118914f06085811ca77f43fc20f8ec6a77b01e405253bb883a3af29dcd0db0952434a9dbc04f00d14ed63389252a76719ec92953b1807e4ebe0298068a6b34de49ac538f8b620e5a9b3c86d10994d4e451887ea69b20343f7534381ea047299dd0e120fa434c7868eb8a65306c41ba404f809a013c0cf47c78f8e1faa98bc5ad0c114c460d983749113060444453078cde110297fc5a7272d4bce3378688a5c30ec427952cd9fa6169c7f152c58ce2096a95bc0dd0d5e09fa956c011003a03fa953c7470b421d223bbc0410eed095e1b18256a53306e49a9427586c209d2946c5b325e549fe1bc92a6a4630104956425d837a09728fdc361267547de1b1932891a306f49a648cf837a4e3a466d37926cd232e2d092b6919310648fb48c788564c5a460c72b25990e7e1c2839e917f08bc9a1424f86b6093a45dc1bd260d22e61aa92fe916b0de498848af8c3a47ea454c18924fd229601a928c910706d4962487d80764a6243cc38525c10dbe1aa836e849b0d6c12641ff837207fa100c1b9040107f60dc81fc87ef0df41fb43a986f60ea21d7c37b075d0aee1ac82ba83a306dc0e843f386fa0fca15bc359056d0bae1ab82ea839306d40e441c5836a07120e5c1b5039509be0dd826e86d70d541b5436986aa0da21b3c35506cd0e3e1bc838e908b00dc918438b86f20e2a1c9c379072511be1bf846e87570dec1d543ad86f60eb2236c37f08d91f3642287cc908721144214837908a20da414c8451051060644181808097220c02547e791061f9a41cc88310f1003e41c800e8fff20e43ff47d590721f523e3c87d0f8d1f4e43e87d290df21f44374813914a204a410c8b5104121c645a88708197230406548a3918222fa43bc8c110ed20c64608830903f230440f4885919222123e5c8c90f9521d64648874905f232441748239192208a446c8a3115121ee451887a90e7228c439482d914620b242fc8af10bd1f4645787d0905722ec41547f191721fc23dfc8b90f7d219e45c88668eff23443bf488b91961dfa444c8cf0efd221e466877e910b231c3bf4577911215da3f9c8870aed1fc644285768fdf22342bb47eb911615da0c0c7f103011f5e3f781808f9b1fcc0c047cb8fd60602065c7d70195012e3e6804a801f1f2c00747c78f8e003a3dfc7bf001d4eb602284c527510bb61ab82ec85df0d5c17743f186fa0fc21fac37d07e911c61bf8470a46712ac919538d87024e329c4c55927114dfe0d6937ea6df0d7c9b7527b8ab249ea9a4c1bd269148de1c09236a637156c98d5355837e4d5299fc35f267d4d3e1c3934ea5a71ec496953138c3a4c4a976c38525d94bc635792f0a5b70e1496d529386f24a4a959c5a525654a3e0e0928ea5a30d5c96852e3870a4b8a961c37b25854b2e1c092caa5070e0494152d98ab24b6293ec36324f949d61af9274a4cb152c932425b86c6096a130c36304c1110e2ae8442842b06fc10a4219837e086210bc1bf042d4eae1c29236873b0e041ce439b87020e6a28fc5590a3d0e661c08398a7530e041cf439787020e5a202c38508090ffe1c283fe87fb0e141fe46e183821b8221ec55d087910ee2ae843a8883157422042c586c20b12164c36105910b2e1b082ca89070e1c241430986be0c22181c35f06050c061af830083cb06f40f241e1837a07820f3c1bd03cd086e0df821aa4b301ec92c4279838209e213ec1c104f9122e1c3848a890b0e1c24241df837a077a1e1c383078513d62ad84f489e7156c27944f18ab613c2161c36105850b1e1b082c6a4bf0d7c92f428183820a0213dc1c104f509fe0e0827e843b06fc10e43c587060f121e0c38307810ef61c183bc877f0e0c1df4401870a1002201c385080512261c3848889db156c27644ef8ab613ba1b8c35d06e1149e2ac85268a47156429145218ab21482292c5590a494e1e1c19386a68f0e1c9a35333837e4cca1a2c1b106894a2e2ad928aa5930704964529b86c24a6a40cc04510314e9e2d786d8a74b19c4348425d83be07942e7825ca747034c07f47ed8fda0602985d30b07214e862d78609273f161436c4825916a20929ced3930d854e6e338868aa73304c40b953978d864e561c89393909e22aa9c8c1b306e54e3e02a938503c54e362da839ea717191c3268594a71304ec93d42578f3e095c0cf538780ba17541e25385816a02c4015439186f20e429c1c5870042078a9c0c3610de2042c163537f8f62159a975c45725d54df67aa90ef028a3b1a927c139249d4dee9b58688a6f34de424984ad09523e129bcd379094212747c353799f3612d48f34487870e121a9bbc3270a764d5a1dac10d07694dd60d283110246053a9b9c4a123d14dc62d6860c8fd321143f45357835a4d5a9b7c72f06054db62e5860ca6d719b43358594a6d30d8408582c29167)) (q (ReplayFast.packedGroup 6 0x3774a828e4884cf099c6e3457780ee0872134c06d0121099e6a28daf1cde00e41338e4529a207a4707828511061fdc3e194e90e0e39aa133c2671b6e54dc13486171b1509a61338db704d21a742bb85dd83d253422bbc0391cde0d841b1805103ce160ca9d81c70ffa213c6d98dbb079a0e3c213842b1b865464687426980720de4a9e81bb06be1fbc3ff94d103d2220c0e38285043e089462093331b25099e01c83792a7a06ec1f384110c2a310413482670fd61fbc2bb884f0ffe226c2ee838eaa7b0d841b185b92a6531063c8835f0f360d841b1821f2a76160c31881e700360852134c411007239bc0e587fd109e0e3c1e68db284cf0d7c1b0826904ce3102a9dc35f06c6087c11282171b1554e62c181e6aa6f0d7c1b195358c5e020c10e552f9ae60d841b1952f0af254ce02881e6aa63185c3f8552faa1635cc1b083632a5e019c0ef552f80a235ca73cc59f03e20a7473c552d8c3a0fcaa95c015275154a62878afeaa4f0d7c1b09504aa4b0ebc237952390da215aa06c59f1cf350344414e758b520a4c0e44e6f86c20d8c734c5d500ba079a702ce051cea39bc3818e689ceb1c1c3828e789c0b381470687011c25398e2ff87149c13398c73a87051c114b6e31192daaa43006c04f542fa85e053aa8fc5b12759547603787fd0fa60252a8dd4290395546628c92daaa2f014c1e1551580e218741fa434f8ed605c41a755118b6e5442a89c3e3271d54462619236aa1f0d7c1b080dd0d5e0a02a86c6230ca9542e01f839a8c83226c32054dd8b5a5372404c003000a07fc404826ea9e30d7c1b194f0aa130d7c1b193f6aa0f05ac1a455058d4a09eaa81c31118155406a0e8094a9ff01b404a54fd80f2027a3e8c7d10ff153ee35194f98b5e1b72a7bc16d246953d65648ac706262b4aa79c70114cd53c603b8214a9df16dc1cb54ed806a4a1aa75c7890f2e1c72a74c3cd0b764caaa73c69d019211ba943d287039153960e586c329c722343fd54e18e7605041a654df807e53761f1839aa9b716dca6cc03f2751535e3b3834aa9ab2cf41698c10a9a71a8c9a754d186c20d8ca67c05103bd533619288b898bf0d5c3928884980b317c60683131809317e18c832518bd532e01c838b29934f9c0e354c7837e06f412d54c58f72180434554138d5a504aa61c7250e915146015938528a1530636686d5264d52fe3c187930d1552f60d98370a97704f439c8522a9731ecc3688718a6a71e949a954b782461c9417654b586820dca91ec785247a097a15dc6e9020a0aeaa59c5ab072152c62978cdaa95f3f840f8912aa95b197c27954ab9d9208c47ef54a99d7208c47e74bed917e44aa561cac317da14c45624ac38a5e150456154a79fb644841188ec4a94b045c27a54a38dca1c32908c12d02e5478e77d88c923c610ac90840db81b6035c0cf54a1a41a3c6c20991f0a93f18ec31b8bf0a93b14f429f852d162d526e0bc9335025e086a915d22b23dd526629e853f0a6e2c42a4bc01100360292550c459088a2a82a4ac35f0262067aa19c0b70cde50caa49c131060d52463c087330e6e498c2ca4ce999d21144553548f99de118c2278aa0a78719ec05c8440a7274e4c35f483184463512393cfd11d76088c83f42efa8ce49120fdc1fb061e1c9c09593c305de20c441e548d80ee522aa22d445071d522e3128218a8470cfca115489835a4f0a541c44508b211545415485a90a33be66f844519dd521622b845d193d2ab6a428aad08ae2a5aa43c131267d521622c846319bd29be1668a6ea9071a9436e4811824a14cc98446118e4e2042307c60f0af218420edc0b503b6097aa40c0f501fa00aa91cc781247151fe01d809ca8fb11cc2785471a8e204dc13c547b80f250aaa3cc5b30db14c0e33d9302a8e34b24a38827aa8ef18b410d547581f605daa39c7230e91515ea2b814ea8e31ab4291546f8f164a3c163546d85861bd413f546b84ca4b42a34c26505d9519e0688278a8cb20bc9685463822e13ca9a9c56726a61d1aa30d38504bd517e1c383850a414c0e05c825e902307ec981881105dd5176352930ca8b710fc99993b2a687017c0319267268600aaa25c7830f0a512aa2cc7e902a1515e3f38834902320c44085455808249daa29c041013951461029252a89f0434970544d824a14529fcc1d304b609643c993f8a897074c12f93f9832a0b2291cc13d27f248e2a24c7df1015511e0e782cf20954ffe19a93fea76702e49d941218faa2142071c0e3024151162f294438f862122a20c12d01e605da615c7910ee5299e5338459185550fe021938ca82b0d7ca0a543d807a013c015543ba6a6159aa1cc03f073150de328868ea86b15ec2c586dca8670ecc220543198920544a17c7e7108150b603b942b80760282a14d3e7072150060d78172a7ff500410183730306061c9ff53fb82464feaa13c12d025e00aaa12c10d09e54fee18f93faa84704c499b542181f60472a0fc7830f161dcaa0ec7d51141506e7638ebd081e3b02a0cc1fb20fd505e379879ea82b1ccc18294138d521e7aa08c1b10f7a0dcaa07c1b1266950362f287c30fed502e0198094a81318b410e54078e6e0c1a9e9c32b27a550163de9390a8071edc9c8540184061e043c28307031e4f6a9ffd3db27fb1e3418353fb8e4a0bba9fcd2c906094fde3128216a4db156c93653f58f4e) (ReplayFast.packedGroup 6 0x10a4ac4850f00de211c428884d10ce1f5443d8e5f1a961a94068827f05e205e46a9814b012a15141978ad0812316cc6e495c3091a13242608d7b010e1e3c3c3855b0316064c2ac8179012238c47178e2b1c66385c287814b16262c543688ad1162e0dcc1928aec812300c42cf8091072256241ec8e64812300c42cf884710a2214c43387d50ffe53a40e381f11c02104c03780951c16389470f850f0d66380472f841300de0fc404a83f5012215cc0d180ad08e203140638d031c17052c7054d039a060ab440f87ec9af700c42cf855b0aba08b4ae28e171c4a388470f8e1d0a1e5624423880110a6219c6c98e5f0ade15cc6eb847108da218c00484d9055e386c9c3955b1af557162d995c38ece553aae0c5ab29d154f6352953c910f15642ae92ec8e131c244598886ab7f15643b28554ab7b15cc1fa5575aa22062c0c98559103255d2acbc7690a9d338e26c843119c50eb602485c3075921ae0a0959690bf104430a886b10da217c42683f5000622d2a95c05325e94d1e24293470afa54aaaddc4bd2aed56ce2ad855d2b6556e61648862a53b4a744264d418af23502adbcacb0a62309aadac497199156ce02983df077d56c63b28559098e153aad7c5b5275956b62098392962b156427f8b14ab5712fcabc55a9818603a2ad3c39327ce53a2465c22b119556962ad85590aba0ffc1fe80230b16122aad1cd5910a156862628550ab3f1e1c3ca871cab3b15642ae80830c5e1012acdc7690aa55666352827e8f8b00bc061837f093e1f1446355978e761552acac43508662222ac9c5590aba0ffc1fe80130af64ea2ac8c88d0d7d563e2ad85592ae156361788348ab1700e4a648392ab1310a41c955818332062c262811c99af156c2ac8cd10a5e335a555c55b0aba560467584511555561e2da950a953b156c2ae95871522111454e55878ab61574ac2c45108b232f2ac1c3470ee556062ad855d089e118c54e557f835a1ec4391852f064a53349f7d3ef0e8d345e24684912af2345aabec0d3091555ee33f8656aaf3156c2ac9572aaef1a8c9a3557582e61542ab9c0d3090955c61c392f09a2b1dac0b785529a1b34549c38d0caadf15642ae956d8c460ff2ab5c053077d1d363d2874caad32c442978b0aaacf1ce409e8306a7e31e9c39193f0a83718546fcc5a31bf14c86990941aaacb06f40fb53cf80ba4f3a576c5290a5e148c5765563897a0e5a97cc7b90e391c7e3da871e84df030434c829501da4be4137556187b21674aafc70703de1792aaec21f0cb9556e0f681d09b2701bc20b8d92914b08c445255598b920f02aa9c4650a52554aaabc2a5045a072aaaac72d0a3d554e28f850f082e3322aa8c50f1991553e31282370cb955363128658aa97188c20055498d7e18dc2f055478c5e100aaa2c4250d06190aaa1c347048955062a781330aad54fe2a785570266149aa9ec2f104fd54ce03786152a6554ee30b822b264554ce20c83f2aa5f043427754a58df65292a93c053078953a601c81caa50f0324145826f250e072aa6bc023014950c69b38392a673065c0c4811c869f08ec1af835d069d4ae601180a0a50f20543fa4e6f834a50c2735c23529e1397e064869d08e139263b28e458b661b7a71cc4110c2a191271ac2b105c1384e311865c9c1f0c4c5c848b78f5a1c341b78843908622da706c88d113938161958bb29be318cc11f4d598fc203b23f7cd4504c635642d585a90fdd35666d78ded1a1e35646924de98c2e190a6acd50f1ab2127c25a95271cbd356601c8de91ab20aa40e487fd0fbe37c40a080f09bfb006c0504df186be0d846ec82789ab337a401c8d59250e0d7c1b0829d1be137a66f482669bf30e4c95186429ab302fc6ac4df1aa0a384a6f6c35f06c2519a6f4c1eb1b4d378e38186c29bb30054011809e9bab08c40e348cb8c2e232a6c9c50f07e9363e0e28d73a572190a6b4c5bb0d0635a26b6c0950a6a49e26b4c3d10bc5217621883f290130b9440440078862001c42e88909acb21741f94d618d464cf26a8c1c927ce0e3a133cd731aa2099a6acc0c306be0d84a8782810d4a397a6aac245047a189410e4d5186c20d8c0fa93389a9b201c1c74d49a4e207fa6a0c5830cb9099ea9782671a82167c2ce8d549a8338d42d58d6884cf54bc1338d729a43160c32a47eb8b661d9436b45dd909a1a6444686c284cf099c3c487970bba1c743f58a671ad235343838d608bbb099c3f585dd0f121e5c38b8e0514cd177613387eb1cde371c6d98daf0bba0f3401c85b306c20d8c0e487fd0fee213c3e1839129d2123437f86dd0b0a54ca684c58b0db11fae6c987eb1aaa37641428df88fd7364c73787eb1ad235646a483cd1a9a0d7c1ae8289050e0a0c6b68d211aa21d9c1a6834b028205bc0b5821f046e35946848d41085200cc1c7812129fd1fae737835f06c20d8c1ae80391c1e1fac14582850bba384c6c78df50696087c0e387f70f8601440f38e0d1bfa1614a7486ff2619363e3b38df48fd7364c7378df10fd637b42ee8d8f0072378c0e34d8f86be0d7410f95091b1e0884a6b8dd49bc70f342d987fd0fee213c3e1839129d2123437f86dd0db61a8c3b28de3092e37a2707cd930526368a6eed4290391099e1338da31b270d7c1b0836304f609e42c28c41803a079a3f5c35f06c21faa3f7c35f06c238e4a828dd88fd7))) (q (q (ReplayFast.packedGroup 6 0x336a2b1c00f1b921586406886d1ce1144e2af8e4e8a23156c2ae85bd0b7635fc9c38e3c87df11ac1d287be87d3156c2ae85bd0b7635f49c38e288377011c0078dc90f0e156c3ca855d0e2a0fa47158e3b1c62129438081bb1afa144428783ef1c5e0f1c1e9880b1c5216141de45119afa06642ad87950ab233d450b84cb25e2376c1658c5d056237ea1f7c5bd036e1c042cd837d0a1e38bcabc880b07de1a543f987c30bca10ce0f68d56837738ec7188701094a166c1be8d050ab615642ae93871c5216ec1e984330a22143c717838725e255e44058ddb07de1a540dd87f1114e1b0c1498d568a2306642ad87950ab233d450b84cb25e2202c2c28067058e4d22219c55b0ab215746538cb5196610d421985630ac2144c28884e109be22221f4c795001e1e1c38a80471b9221ec1f4880d8e061c0470343e980661674430958910921f0c40683e893c7156c2ae8d83270e390243dcdc910f616f42dd87c890f7372473880330b3a2184ac488490f861e543c3871507d221b63838e1490c312bc2518e70901b00cc2ce85590ae216f42dd87c9101a12bc265958919ea21342979590901b00cc2ad85590aba0e1c9789579091a5624426888d0d8620349c38ddf0526356a406cd77052634fa3e4c55b0aba36249c38e4a87d310a4019859d06f2156c2ac83e91caa39c42519589108e214c3e4880d070e4bc4abc8df303761fc466d83ef8aba0fbc29880fb161120362ac84cb1cc2143c67a480b8ab61564abe47c98ab615642b986951b2655f473043e9806616743c787870ab212bcac48847109a22341f484cb19ea14bc29886bf19fa2c3c34a86990d2e1dc419f846d1bc90fa6257859d06f2156c2ac838725e2034c24586950b1615f435f86c30e761cfc3a083e9036a0a4c3f88def1bc2375c6f3861d07b236442f082372af50fa62ce83791aba35ac6b18d4b1aa60f640dd85e10fe219fc30e8657046e350a023c00f1b92156c2ac8e511cee166c023848d0f920fa4719880b1cb20e1c9788deb1cca1a641ec8701272e0a4c6b3480b9ca2003c02392bd07d3372473b87870f2a56ac72c87151cca1c04405855b0ab2157467f8ced07d233523e4c48d0a8a000400280331c6656acad98e591cca390c34b84d907a65492023ce771ca255e472c8047006638cc4068e64808f39dcabc8e590d2e37242cd8e5100de21843e488651c661274209855b0ab215746638cc919760e4c23583ef008e211a432c04527192186abc8e591ce6106473b8dc90f0e1e5438a8e6509261c04666480d892621823e4c1b51acd15162ad855d0b7a16ec6c293871c85003e6e4800f0a8a206443287c9101a38ca023c85306fa011c1f9480d882600cc6e4859d2aee3964037837d0ab615642ae880d198e332465d89e3072611a423583ef108e011e3df87f1008e0e946b6480daaee39642488e648f9321943c7886d0b3a21ec3e495770946395a3e4c4172aee021c40687c91cb521ee24b955290db105cabb80870f1e062c0c985591c5e143caa985390a76337457f81790ece0d1c71b8bd90462355a432d577010e39347288e2b0852125c4328e530f93062c0c98559199214bc2988ccf0f922bea432d5771c9a3944715849708521e3c3c385590c662b446648bd50a5e14c4667958315f521862ad855d2b66338c721480b89b256cc72147c98ece05e22a2d577010e062c0c985591a7234cc0ba8d350a1e1514585848f1a6d15166998d392aee34d43c7853b2aa503162cf80310395003e0078d268123143c72f400f891a021c6e4819d032613242608091010a031400785450456185c4308aed05c64c8c786880b1c5e38ac71987c91b25218630b859900da06e426084c9091a371421688611c9a38ac6f0869d00660e4c423885110ce2c52430c80d1c5e143c6c9886110da397c6ed480d885a00cc1c9884710a2212c42987d5113621ea007cdc9091a13242608091018a01b40dc880d1cca39647288e3306fe18742ce803308260e4c423885124e2219c4328aed1bd6032434e846f001e1fc426c80471adb16e497a8e4290cb0b8c99182231acd20366e4848d0992130404880c500da06e40438193033a02143c787870f2a20347268e4f1c56167401984290726211c428886710ca15cc58a8de10d4a2bb41838d038e3a4c3258ac4c11c9a0dfc727848d019211bc00784d9008e38f497a83830b125202432c86724e20dfc03681b910ca2bb46f080c90d3a11bc00787f109b2011c2dc92f51c792196171932304463572406c61d162a38bc2878d9310ca2184406886d1cbe376c57682e32646088c6ab4b158c3a105c2ce80330726211c4298d931b792bb6352846d81a209fa062c78f0ab6064c2ae8d951b32366c6ce8d9f0b3a00cc209850f07b256b442388511092212c42988670faa1f0c44d8d931cbe21ec2b785731b22368423686a501a209fc26c83071b2e4c349c38d430dfe35c40f6932a81231304264848d0f0e156c3ca8559012215145768e311c5e38ac719850f11920312576cdc506f2231c425889b10a21f544238853085600cc6e4859910f636e2568c2311ab921ee03786151b260fd443d82311abd21ee0378d6c8a8b1e1c2ad87950ab2394c7398e6d1cb638dc209850f018b334427f871d19b5024626084c9091a021c6e4818b032615640488d571ace357c6ae859d0066) (ReplayFast.packedGroup 6 0x2be41f787ce9a73143c20b8afe99d70314add855f19d6158c72c4ceb8a8a136454e4cd1962632f62ad85590a7e14c46684b138ab6156457e852d162530c606295bb0a8a1764a888c310abe221c72c8e5109b21e643c3855b0aba10c465e84570d2233aa618c0c50a8a544473295bb1cae221c727850f0ab215742188c3099631364a7340c58a8a0e842ec8db11af6349c67f80c51a720f943ca85d90f0e1c742ce8cff1962358c7368e07007207c46a392fc99631e643c3855d0bb21a246588707290932c63cc87870bb21a242ad8e031c2213643418cb09b0b06640c5811c9b070a446b1477d8a2a1df43e54b7989fe2de26bbc55b0ab235d6351848a9adb019c6594d698d4a1b626b3c29d0391339e67384511549351e42487c31ad13436a6a8c009863102465f4b0f8ab615745874b15867e1dc2568c0d101fd278e2db92368a8b36d42ae855b270e35d2288c0c3092a03b21f5c4a10d850fa62de85bb07d234346b68d4687d317642dc85bd0b7654ac6bb8b151a4e14442b48d471ace07c461882970f92123426484c71c361a9457689e307d215141f582f107b22b446cb8427044a532a6bbc5bd0b76144458a829d1a8d35b62888285162934362ad855d1aed30c628885bb0b7a17640078d271a1a2c5414282971bbe30c470d4d678a220a7c58a4b09a9c6072231fc89b0c7d15c60b685508a2316ec2de85d913c635ec0078d0d161235b4288848f0922124c2a283e92a221f22288c5bd0b762c246b68d470bb235ec58a81f11a4e003c686804113c61c1c3ca87870e3a15a42b885591b020fa444385111b061f246b388a7115a219c3ff81c9000a11c4287854502da56826c1c5b709920e740338b7a9b0300e41ec8ddc961335ec58a8d270b7a16ec6a389e30e0e15a42b88d392b5655e43e483e9091a00e45844d7b8332062c6bcc0e1023935de6ef93871aed35b62ad855d1b024e1c71f4d678ad215c46f14d478ab615746ff93871af134362ad855d1a1934ee2c5857d0cb9340e01c8ddc962b156c2ae8b14818b03146a34c3d80ee08621f5c7870f2a340a062cd27018a56c46e240c587d6349c0078d11187a03142ac92db1b7130f669c87870f2a1c747018285052e3794a2e8e1e986303440ddc16b246903160078c311a220fac6e48d27018a30f4287855f0376390261ec55b0aba55aa062c55b0aba0f949c39527187a20342c185b30f321e1c3b3823b018930f60cc87952b7120364068285052e375a406cdf70516374a1f5d59f07d51a5624b840f2aa10fae4068dc90b3e349c69c85b3001e15645338c311a224b6c61e8379007207243fa87fd109e0e3c1c8848d2b621b7434a83eb081e125c72643eb8b3e06d42a28e5107d61fc261ec55925b634e42ad8e2b1c5e56c4719850f187a13fc7184d39898255e2618c8191a4d20364068dc887db16d494143eb8ab215741f683eb186134de44785e099ff0f4c1e68e3099fb1f049614ce383721664a98446984fa0c22062c6910cad003e007956f018a11a469148cb897255da234c469018a003cace8dc91a8633fc6b38d371aae56ac6af8d632696232c6718d6e9197166438086971196383467e4d379ac600cc2168617045601b42cc83d924fe0e3c42887d50a82025267fd59d1a86185c115806d0b3233fc6ab80330856358c1ec8d368c6b18d42f04d37a4fe1cec69b4cfd8e7e1afa67dc6b919f5338e264959288d303146b5437f8d2e1b0a062c00f1b92031467e84691a762b441bf95a51cb52b462ad855d0b7a16ec671437f9a725674568859f036a15642ae837f0c260ff269cd59d15a200c42cf87f5038e07c4708437f86fe49c43f893230d3a1a5c1718def15da39ea234cd2719fa185c036800f2b3a031456880311b92167c0da8087048215642ae95a507fe0ff46de801b0b0615ec97a8db50b7611a4216842b1b8a4eb46d8446986fe156c2ac855d17b22f4c5eb846b074a11a43e34cff898a564a67ec00f2b3a3632568c23104463682062d56f001f003c6938d47018a00c46e4859f036a36e46e6823115a2106430a806f18ba33f424684c5098e33fa568cdd5101b07c46d440c5806237242cf95af1a7236c440688510ffe34546d6822d15a203146e8828b10f6369268ac5591a292b4611682a501892036ad78c5d2b6237245688e4d1caa12744064d399b92123426395af006236c46e88dc107b231746de859f0e021a5c9cb829f1b5120361c883d910190eb621883ac9a6f15642a78555091a05041c981218242025267fc37d0fea1ff442795ad1c5e38ec1f486970fe133f62ac87fd0ff21f4c44d80950c8a050439d855299eb167c0e34ced909a21cc9924ce39c8e4e1c6c34cb582de1564263959a800f0f440034ca78c4a086a652c2b11af9317625d957895a32b446e44b158b7a16ec587cd3f270e356a584c3d9272d21ee352887a95a3203420983d9071d21ee2638e4890db06b43d8836f25aa4dfa406ce311c9e39c472b849d2b59202e090838e8ac7156426195972ae9011e3b486de801f021c0c58193001e011c69c8d3302ea105c69e8dc90f0e1e5469b87150e02218440641bb8ab215741e884311949011e00780470376144c2b184172b561e1c3ca85590e2a202c436887b0a1e123c67a487b9cc21294666486d901a03ec430c531160520362ac8cda9017105c2ac8e570a1e)) (q (ReplayFast.packedGroup 6 0x28bc1918a68ac6b0064013809eac630694b18563388ae29d2b18c3232aa158be06984caac5b4adc57684ccac57005c012809eaa430044a9056179bb209fa4e8d61713a211544f056298bf2193c3464e859e6200c474256278b661952042c2090109589603f961cac4714c464156218b9a0f12b0fc6a504f955463d69550ac3b18a410e4cab8a6214ec655561b8b9a0ef240fc81f107952b6aef94ac95c30c34191832515c157fe35295fe93b7276c28484ff13a9586616d8c5097ef142427f8bf693b7284427e89da9917322c227845718fd585e2248445139d5856184834cac27189c20049bf937e248c191897a9ccb01d4039819e94773994b098a3aa7d31e6c3cc825304aa4fa2954c79b0f3257e4ae792a8ac27111451c5611889228eab07c0d905e609e2b06c0570781582e3148218ac1313f45bf560780fe067ab02c5cd28c5580e26684d50d461b62b00c3870702132aaffd5dd09a157f608082ca8fd31c8c29a81250fd157ee29e852f184d57e6314821690230c8c408495baa4e0f924acc95b12b21652afbc7670dbd57d63c287931cc557ce2e2860aabe31d9432e533188fa1ac233ec5850b1619f23f4c14f0fd24cc296cc54725b12ae655c8ab706222e3a55cc323061a2ae2af7c6d92489044e16382c50226078aaf6c139043157ae5cb8445172911d623a84f0abd306f40e082c4abcf17143045457a5d20c7c0919456abcb187c32c4d9b8cee366a7cfcf9f09223e2aaf1c331157513e627c8bc9179e13ec5e355e1abbe165208ac4f109da04541e055df870e0e0c27655dd83820e1c357859497d70b6c58d4be3852a3fba283c50909fa2faa27cc5070a0213e45f3450797c6141c5f555db88ea4c6aaecc7690db5575e16c94ccabab02ec0cf55d3834e288a5efc5370a722f7aae8c42d1df1573e03d8218997332e465786b9183d573667086b91859572e39181250e8e1fa40a746bd8d7a299a386c8b311461adc38642b9904a0ae2ae4c54b27a1571e1788216ab87022c55e55bb8046007405d543b822e0b2a732c4591cc93e96a1d874c8ef3118c2278a4e8e1b1d143bc870c9f233e1c7c883cd1f4956e60c682caa7d34fa40cf55b180720e4aad6cbe90a7a2f52926d24d1dc63b642088edcab5704f409a8488ab4f045c16455a180720722acfc78d0f0a0cfc3b947d180721f42320c6410ff154c606c9530ab3721dc41e47d1a992469a134c03104d21f440e35473824a5164a39559780ee51faac8c2a9096a3662ac4d38725de0962ab0c3c1016a0962619cc3308a22992535ca6b05a2296a5bbd56116ed560e02c81e4aafb01e4050557b825e04e41a8502da02e3a7c209902caaeb18e431d8ca0991732142228c8aaac704f41844cb7996e18f464e5561888a2dbaaadc05d03c5554e31c863b16e52a7e54f8445152955461b5954590861c3a67dc6b719f54fa60c793e904b154c6179827eaa4b099470654e98f0a1e4c38e54df8f421adc38654d1a9a22eac1668bbea9bb2f4431b8bc2a54301d495054d5908e1f041d753e985ee01fc9f454d385ee086aa68c2d105b62e8a9bfc33904fd4b569bf92d524c9532e5cc8be90d6e2f9aa5bc171014552d606d848a812f1e143c987148127074c8fd4003812e000c049549187c2014caac4be188a22f82598cb310c6e2c925d9d491064a0c345d95491975a0c645e0500fa922403c20c8e90a92310ac2088e9497e31af435c8bf0a91b01dc050548581aa09f25c1cb2d16de18f45c1546380a60f02a2ec12d01bd1dde0de87769b1f16946c752878d3a4a1aa28d4c728a1506e3c69490a53308ac94c53d38c4e100a13ac59104e949fe2d1927e9bbf06a46ef4d818b3a36029d6c5992a894e5e208941a91a353444684def8b8a37ba6f1c45f1bc536662d58d989bab00c46ea4d67806a359a452c0332b591c7e1af871e836b06d4452534b8b7a55829a3c0332b1138e62d18e38a47b02d491e51a78b56469a72fc22b1cbd4cae3de837483af044c0eb4d39891a34e2991c5b72ac54bc602194dca5d30c7ca5b52bd834a4f4a463c379118d22be0dc88aea4cb1ec41b4521584725232905c4c129a547062ac9264a34f00e41c74e779cee469c4dd83111269469e189832b123939de4d489cb063e2482739c34b06a604c41844e6588a22d9a72fc06d1cb7185c0fe4e598a32100a729d3e9042939460b780fe9c8f033407f4e438df6518a71ec5c50b8e1e7a71ac1eb050a38d2719c5b129bd38962d892829c2306c4a5a4e0d8dce0ae2705c07700e6494a703d20b2442143c90a4e018266148a1dfc05b077d37fe0c6818502e937be30f85ad0b2937ae02b819e951b115422f84491519379622f845d08aa2a520ebc1d70591378e22c84631939377e1b392e9049d3776a09827e9baf375c21384112381375e8d68415234d374e23385331f39368613282ac9b3f18bc041854b0805366e33985948a3b020428e84029b3300e4ad34d9780ee086a6c9c7850f1a1db26c8c7b30e29361e3dd93109a8f06c41b94d39892a12b42558e3b2aee38ba675c1a7029d30c6205843119812c4e2ad85591cca12dc9a347cf8a9a05d21f7c2a9052a352a062c54506f6062c0c985590aba176406295bb186233ac68c8e57001e00bc070856302ea39940a38b131a72393cace83ff2ade36740358e6d037208ac216809515fe) (ReplayFast.packedGroup 6 0x4f82b65c6250cb9551e0419546ad870174b6156c98bea17ac2ca56c7802a4ae278cc017004a0282781cef91e060f3478c56c5ad8a290c0478a1ead8b022c0468ab6ab870234ae156c38baa0f0297dd2fb039551de37b84f285f30be4a3b56c19e9a09bc86154e58b0615ec3064cb9a82609ea656ccb90d6a306435b8cac9f5716a4a724f8b9f563e2c2078f988d7b02d40f246b58d6a1af2b5fc6ab0d4e1e7a27ac6f30f3e1aac27a56bd999e308c35b8cccad7702c4929560d896e4f5293ed5590b92583402e927cad7319c4b5bce0b28551a86350869f0f3d528e0d487ad29460dbab5ac72f061119a63dc92c0849f19a40e7824ead6736a46d39290ad631bb43758594ac67192cb1956af8dde0ec4970819508815ab62ff92f8ad5717c42fd92e6ad531ecc3b656a7897a4ea2b52c6ef09e541de89191290946441282bd07720ae07c40f78fb0ac370ef4b0d96a38ba21e7ab50ce3d0c0d31be6028c6ead3f03e40798363270a067c09793ecad3b08848684bc5979a292c2298bc4ad37531c015938500a2097ab4cc1bd04c135d626a8d7509995a5e18c832518c95a560d48c4898df31f41868c6ea5134a2407356538d46120a92bd2572ca62e641868baeaca70c841878c08a4af2ee492b8c109f833f04b2a9652ad271614b065675acea43fc89484b51ea95a462bc85830cad5a3e034804d00a6110283bd0df20ee3f3a02bc3c300ae49ca707cb8f1c1e2e7aaa2d54506dd5a3687f9117093e3d52b45c04507315a2631583fcad0f15343ba56858686500ab41c78d0f021a2ab40c5ed0bee4b9ab3fc7810f161c52b25c5f50bd64b9aaedc5ef0bf24b9a062c0c51b91323e30080f18f721a42075c5ab093e030ca76400581e200140754c63828e052c7a54ae795ce318c18f8c8eab932ac45ad831f169d569e129951aaab712d4a1450879d92088c84341fb835a07ea848c633212111d637984749bab16946ea54878e5a57228f2c6f32bb542f637d95a699671754aad4c57867e521a622d0bd23ca13dc6594b499692315c6228c8698af0b4c16f8c56988b0b5c6225057a0ae07ac7ef4b47968e59fc16b82df18855826b04964aacff31441698c7a8b8b1a142e2507783da412a7dbd07703e207bc7db5077a07207ac83b4f0f884a102c76e4ef59e1e1074212840b1de959f6b3e841d084a3b62b3ed179083e3b8ab3dc2311f791eae3d58566a4bb102c8b8525ba3de3c5c209920890c3218466d4ef1a8fa1c14383912c9d1f3a3c778522f8836102487c4fc7a4b63f1c92e82231d95479628290bd995a13fc6544fc1aca63aae25484ab1eb53a46748823104563f02748ceab044a3a42747d22f1d1d3efe31383fc9e3f410485e8f1e9e1f3c3c206841f23c93c3e77e84071e1d3a3e7df8e8f044a3aa27dfc2311f7d4de65b1845716b923364669379095612447d0506fa39241bc0f69002acf316b432c51b987920f5c8dc54e3a9c61b1ab3bc5cd086e518aa8dc0512cbd33f667e88469aa316ac01c8d50a17300e4a8d4b77a17243c25b3cb7708ae2d9ab3ad6751eb612bc7a65675896612c488250b99fa207b48264eb19d6242e2b39c5cf03c14d3630e934d115d2d1e5a88b6505aa2d1ab38c6150c2e4252b37cbb705a62e925a4cb7116a60b545a4566d9ffa3b8c111909c9f8f496c112925c9f7f08ac1198fbe9d633ac47e3822b1d312d9e2278b66a17342e478d8223207554b6038952cacd71254253921cacd312b425284931f39599e5dc8ac106222eba9c4d3892a9559967458f21028e3f72b31c5b52bc91f1e02487c6a85357042d58039285141ee112907aacc357049f391a6acbf173c0f1540d83da5032966d2cd0b5216ac882565d8d2e4bfab2dc6990d8959661128f40acaf420c1129120acab448c25a8f52aca7441487e84ad1e995946423885307e9535e00a94d6ac9f1a5c36245c58b8a59362d6860aac972d9427f8b60ac131424b0450bd844642f2758c2251d61489e21b80a6a43f489c24884a9243d489e913849d242d4f2e11893ca94d71abc53550a38b464d82848c5a320313fd684882251fe9422684490a2abc3102c20e90f8a45b42041128fd2a213578488083c922114226916908904423f82b24c227245e4222851d07f21e608947e850098a623322803cee3081a462a777ceef0462401a778cef12146088c80440a5802e009405256479f3a12747c45645824a14c467547d18b561f42b12cec90e063b32af6d11d21fa443434a9114abc30f441eb90f6a8fb436c88f8703224509a61118268a3c74dbcaf6933e9df7088c81b44e38dca138a63ac0dd09a12c66043823c95bf51f42aa4a7f94fe0c4c1958ade94ff2c641888c749443576caf04837945e288453f48298f361e64314821d2c4a01ec0cf435786ae1b9c16882650efe20a441b817f9c1a05fc17648c99df6478c464842d08524792b21c31918c1590647c844511e958fe530844914b9210e42194deac7b06fc11e4a5b94fe0cc452d4a7180920742510ca2114460c7c538563b862e0c6457748978fc2225a510c31306562882b1cc6b70f4206a416d94cd2947210ca5156378c3e1952b19c6530b2929eeb198a7a94df07dc02f81e694d703742444a5994b229ac53e4a5994de0b6c16a8a5894df29bc5334c8595062a345404a6988c611646424a2f945e0c941958a1e945f)))) (q (q (q (ReplayFast.packedGroup 6 0x111c4e1577d840608f2a61c31f298558063689600aef719ec1c183850172110aaefc6ef2bbd5de690991ef093a4892bbbc383070e54babbac66f08755dce099945eaee3281c22b89e6a47702e491d576fa4c24c0a5f5cb2117d62cba816c1af2929403e807902cada300ec9d75503865653d2570d4f515c2540a9bcd3cf260655aa7f8d6d1256e4e0279ccde526f13c8e79182a50ef53c8e7f88f39051e3c8a7f8c28d054e3fc2bb6c75f0eaa1e7a56fcadf0aad5daeb5f8488aed315549f58556aecf1a3c34885c926e15d9619d9398aec75d7c16457618f6a3502bafc5d10df6545abaed29502e95d6e3c191fa810b04e40424b0b8a5a14fc29b8b0aaeb317443779516aeaf19bcb0257558c3e18843cf57538836108c77c55d59cca5752690c5791a4153262d594c8ae3b19c4b8e57519f523cc41498f66ae9f1e0c1ba574da64e16543129252ae972a5c2828a8e8d631e0435857498e9e1d5426a54b98de252e2ba3c7b30e3940fe81f8f3097c32f845294d098af63422ba2c0dd25155d0e0338cb2ae83404c817849f1e615cfe14e84ab1a055cf608895c2ae7700ec1a68244ae731c743d986deae6f1a8c244568b81665a2ab9ac6c90d9e1652997c341265d532601c94c8ae67116453254c9a9920e428d7c7bb235d5cc60d7969f02395cbe0c3811cae5b4c0c349572b866231aab94c50509ee2dfa8bdd173092645eab93cf8d094a3e22b92c41f00660e3a9cad3950d895c8e28c8554ae431ee4b8155f58f7257d4348571f8aae155428c84d0ae271894b89548b846e522a525c58b14955c763da8690ae33101cb8c56e58d465b92b8dc24500ee08fab8cc41f1e155c5e3c187930d215c56328823eae27329c10b807b04bd5a2e1fd92729a0716ac68156498eca589ab10c66f2c41570e37784f0aa93189411c8d9697fb0b5c5fe539b8f6a4e6aa1dc10b2b054c2e9858004a65b0c2cb24932c917f22fc7f0822d1d953da637d943a9cbf433c1488f5a9497081c8fb48698b7a557a42bd5c31495215625c8f688fe7091c72f451b8c56146c20146358bea5ac2065d54727660ffa006c0cb0fd9002626c85bb06f61c04249869710d2003400483af10ae1f0442a888d111e1fcc31a86bea28f1314b4548a78d2e3eaa434c6970b76168426c870108de21a443387c3114e55227bfc5b70dbd3da6351851909113d7614982a505523d723bdc77b05220a8c8a3477b9efe0a2c7b4453388ce1dec29957118de247ea0a8c123063e0542a39c53528e55c3e3dd9390adff15ecb7f54f5a9ea2b84b1d8ad6aa0f541c99c5347895e4d1aa83c35f06ba08eca8355a3806e568ab86c5850afa1832898c2652261505e2ad9416ae17504c14057098afa195272cc4d51cb21342b83c4c32da716dc9d456bd88260e32aabc5a92aad5a6662b83050e661b7ab27d07d217e0b948685607807a5b4aae6c4a7094a3d6a81fd03f0966129c81e503fa07e12b481b54df8f4e049429a8e6ea4df10449374215852a3f8a089c215042e008c089549f8af2161436f4319863203a290bc21500f6581a8d7c6f10e39044e2c1858b04fe044a136d6bd0d6a5732064c0c904d945c63c9951b059142ae311840287a346bc1e891a48bfb17cc2fe8594a02f163c2c0865c9f4f3e9c76c84071db93e9e20f840d22e11c3620e870c9f4b08cc7464f9f82de091278ec0d309e13bf62d68e910ca93406212841d1df118f6a4f8bef0c7a3402748c5830af61822706c5870afe18226b9c5890b021822631c1bf2d312c2611886809173390c65990bc9163180497c48978de20b1a40ed42702e51f6e74890ab202e088c77e47c78b4a35cc6ea4745974a2edc16a8bdc8e1b107c20d8f1c8e1700f4723815725291a063408fa723e2127c90b46819f3e12ac24a91ea8c8b0b4c0e7904a8bc7185c322435798c639f40a48eba85d72bec2a08cce836f06dc3e342b78b522c24b2742ab8eca1d9c776417f8f4e0b6c45c883f0e1a20f2093c7a51f49040e2da950c81d30b4413286e70e4a1e8435b817f103a22c445e8da10556537c38587470e8a00d42538599020620cc97482ed05d6049c30b822506ae1a0407487db113614f432141038d6e1c943d0826505a205fc45e87450e8e1b9c458870b0b3220746d094df055600d441282b71c1a07b42de810306ae1a0425385410a1203a444b85e282ff208c417817ea89b15040d393528a6714cca2657058da61b2c2ca467986c619e43cf5703a6d61a42b80c5c9077904ee01e80fe826f04ec09b56dd80765b72b7fc58b0dbd5166a2c8746ade710ecb799272adf704f439a84872df55bf609e96fb8e720c12970c6ef25c15be6a6c83e4adcb0e142d996e4adef01149d44137826e00aab7ac5c92a2d5bce0c784390a4d4f8e27784ed032a1e4c2204735827a4f8a398c7310e6a1652b78c66f24e54ef611d93bcaddf01141ce56ed8102100ab75c5c70de61652b74c7b50d1d0e7e25b803f073d5b9e31086230a3d5b963118594adc7160c32c56e18f721a2244ac873112934de3e08d36a77b01049de56df82da53f601d94fcadbb01e401556db90e6215ab6cc07300f249cab6bc48d28715b560f88d66ada7034c01556d18dde4c6a9dec16b277909b634e826ca69b18541fa4c8583724d32541cc851506114464a56cf8d921b3c6cd56cd86c21bc43cf53e18c92) (ReplayFast.packedGroup 6 0x3562500c97b2d5a15fc2c683872852280410f8eaf0cae08947894a1babbe13f44c24a018afe16341c3897b28525ab410f82230462195c85948cd8b2215fc1c08385070e1b64aef8985140213648a58ed3119a4562500c38107060e148a891491da22336209897e808f1234014838100320e1c0238e511199011e24685910afe011a4e4c9c91fb527feb2b8fda9393420c1118ec4938b08c48014991807216ac4c849b7893612c48f349a3a6be260a4c8c40f286202424b9c4c711d9257e7ed81eb20a5205e2d595a090070ac4064881710061dea42dc3c908625c9442d9532918b04c418041d187020e0c88440e3a1b6038c1c083832212038c462859100520e0c7ed91070b5600e44af81e903ea071c82987f50092170c40081d1055e0ac413e90c892bf0f1c010801900d124a614b95c0918b0e0487e48b18b56562a071c02707020e147ed80e3116223144af8973132247bc9048411244650ac11d8929238d2646bb98381070e14b429b8a05130303ec266495f81c6257c4b9c45911c902b6056897312c32604bbd896c92bf2314458816d1fb6268c46288b102da05c44e48fda918b21fc07148b181c658d443f4835906a0d3243fc381070a5c648f0840d1df1217eb87826a906b1cd42aa469baa062b8231dd4a11162478420c8ef88acf361c1354127870a0e1c093855488cf496c46291e1082e3be2071cfdb0b2200a41c0838708ce0c2c4af897f0d36249c31d86b3106a123442f84cd01c2038c4fb8343067a1d9c135827f0acd217e359892706160e141c3876913ee1554a2687350e4a26ba41ac92712fe1644014857f0032279c07f86df01ca14ec3b48fa28d37257c1a389f7067626bc392834104d60c2c0d6863b0d664d4c294852f2ee627b231dc63b12fd159e1c0856722ea0a148a645678fa2469c16c884b12c2465c44d8e38824f1cd46c3834c81c7069c1c08385070e15043d2944d024e47bc90992092b96159c34d885f08e221fc3f280e28c7716440148381070a18ec14f828522c2483c8f9827f234e0b8c1788847106a42ea31dc59100520e041c2899122ea09fc8d382e305e2211c938863a932344ec14991988c774614989909888cf3f6c23383812356469c42887ff2b82212c44d87e1007226444db863b239926de2c8857f136e27dc36f89c52ee65e1c8e349c5891a05041c391c5098e56a47be4991870246acae085910afe26448e689b70dbe27dc4e284c713933df414e9164938b249c2a091c6936f0e1c8e28385237e0e048d5873b1c72472c3b291c72aaa492a4c8c3812356570431dc29f22c9119e7ed84670c7625fc4c8892713630c8ca01826a93230a8c15282971322268c263919893470a8c14b8f7293231644014857f003203fc36f8fa892e702ac472463b92fe119c31d4961870a461231dc95f124e0cc418b832313ee26bc135872f260a23d4328863a88cf3f6c2338381070e479c8d388510ffe570414b918c88cf3f6c4bf8297054a0a8c7b985910afe0e1407d977713ce46644f486df08ce521c4f64929852e4652476c02900323942458c4111161235e0748218918b103c2148f0a916310ac7854835a4e24c4a413c4d10ed213323e6c6f1116119962d581c68cc7199433189712ef627823d0c78b0f021c623bfc50f2a291dee2e18a708e1301c430e96508dcf1e2c3b7466782022782223c16f09a109ae476846308a227244e2810187060e14bba40e9888e03a49f2826b265e15fc00c977b004e163432c80a1020118ee23189f088973d743bd426b8e124f94498977b08a624a20d8c1b1265504061c083851dea4bac4f840e9888e112c46b863b27fe1c24bbd80e9015a28044d88d870202260418c89fe81d318ec9ff87090a5203a4080c1a30a5216440148d8704fe04040a889a3134e25cc4c887a10d6e1c9418f94590116266a0a8c1b302165d3c163410180520e141c3811f024a048c4db89910a4e042ca3740e9a7fe0e141c380e9023e049409189b70a4e1e0498840e9a7fe068cbbd87cd1b0e0544080810504d6381c6c3831f0cce03a422889808ccf11444ff426b87060e1c27789b482a316442bf86d906b21f2c0c087e3104e20d40a889bd12ee0cc4984814f136603849af415182a2263c50d82d12a49054646283592ef6091c1bb8725063e05449fd92e904ca09ac4c08a670f421b9ca6192a70efe199c94c47cd86b24ffc0d187cd020204147038d8712c226144da83191421381ebbb8a1292c30e0c1c384ee8c771c2431d977b08a2258231dd3e50c7527f61c2838713561cd44eb463b8e1202240a0802700320274bbd857f0b1a195c4fe8ecb0c7218ea4fec45113f9235e22388d70e12381cbc44e0d8f6e4c42703c0270b1a4caca0281870672086c9da48d7ad0a111a384d77b2c81112e223977f27ca361c22587090f53019c7064709920a112c48187090bb6019c46d4709920a1c2447d85910afe0e041c388d7243647d424e86dd24511c2648187a92ef623e43318381070e132c35987092eee23f2384c385070e13fc3728e071cce1c24bc188fe91af14ec29588d72ee623fa225c9032ef623e422588f0af135decbc2463b8c7627da31bc6370c72257abc3c52f13d95e16228846313f95e0e390851eaf03432c89482931fb95dfe22c977eaaab0e141c39554aeff5dec4e1c45113c1111e476977b138a)) (q (ReplayFast.packedGroup 6 0x8b42d590b9052e3db2094c4d9091a0e041c18129201a4774152822d0062229a094c06f070600cc209838d108e214442688530ffe22341fa856b0ae604a4813822d12524602094d2ff06621afa006c4fd091a0e041c183870252131c0069201203a47641528143845a50a2006c06f028a050c27e81a7070e137c270800d0f4a0cc4199814d0066104ca14838d206a211c97f88532b7905360378381070e404471691ed00621cf4aab8fab0fea15cc429959507ed00361c08387001a40448f682a5006216a4a719556801b01bc1bb83870066104c1c68847109a214c44683f507e215ac2b98575074a10d435f87bf1cba0032094c14507020e1c7c28f2f045a50a414b8f70818f13f42468383070e012c03780a90066104c1c68847109a214c433888d07ea0fc42b585730c32186c0638431236d031e0d3848d0a52136426d84711c32030c063814f1ef21f8c263888523761e9435f40a987020e0c1c391a909b24692024c0492eee02a44fc812791fa118c0808a0e8153011c2868049024e04a4054814d03fe080447c808b13c10806bbd88e1011625c20a6c32312c102a60a680a903430c8c47240a98a5206840548383070a10f447c41ff87060e1c77384d91dd106863d88355034e04946248383070e210441d8181034213748db414d8a1a0504055855509fa1ec41aa81a7024a12342948381070e1b4426880e103fe0c8c10087ed0fca0534231808b0cce27c2100c38107060e1c26e84e1040107fea1796948253241422c89f2824f050413581b326021552057d70f1209012e1c18385070e46d426c91bc8093111422888f4808f5ddc02580470b2200a42bf804911da280c09386df025202bc13e4129815a03ac1548514824f1d8c3b480470092049c5048a030b2200a4094851504fa1bc438c41298ed6011c024804b13ce0e041c2900f053e4932093c047009213fc50140498b2215fc09386ff00924d7c3b486d88093049c0b7804909fe24b2024c04b098e049c02380210b0e0dac1b280e90252079c2c8802904fa0e041c18385070e11ac382905d22663b3c89b913522723f9402485c3079607fc26c94d488d71644014827d22821454168899c825300a4070830b0b220e141c3815104fe4dfc0948a130e6a28343f481a311f90dae070830b0a5209ac16d87ad034a0dac42087e709fe0e141c3937508d626d439a8a0c88d70694092814e824f012c023859100520e141c38501024e09f413f873502522844a5c855482531644014827f05e20b8c1c1846b0ed225cc09485530e961df43e586bb1db60a7474047cb87060e147c7829d22f91df6849829d1e851d2e1c0838322de0a747c041ff8b562292094c57f0b1a0e041c2838709b204a43a590111e5e40a474b8fc50796104c7868845206607fc423474b87020e141c3829d1d063e147ca86bb1e8911ae2c8802904fe0bc41718381070a0e1c235874b09b2481c78a9035216a1aec8f6474b87020e0c1c291ff1e0e477481390af0d7701bc20980310b56088c30e86bb072511ae1c08383070a11ac2a985a9053e45f476d909322de01bc45282230c3a1aee6a488468aa70e0c7ea446b8afe16341c08385070e1364094829f202240a474b8fc50b4e3c344529033108e1dac0ffd2712aba4c4a094c381070a0e1c8c18ff91dbe425c8b9806f0826088c30e81ff0796201c8d3412780960e0c1c3812708d603ac2638515053e04a228ac383070e457c26c9156824f14040258381070a284409384c70a2a1dac4f4924d201e0a7c8ad8ed50826453a28ac04b0a02284409384c727022674023838107060e141c38a131b0e09ac166914122663b3c89b913522721aec45283cb19d9049e9af8769024d1406025830b0a5205bc0b485490a9a4d7c359850108d6284c50687a527821c8c4ce8747117a20bca3589b5066e09ac166957e8a03164401493c104f911ae1c18387015a03ac14e8129a26a136489c40eb87060e1c7f684d91fd502b61c183871eca13647b0404b808e14a402580eb02de02b4bbb8984815b0c2c2c88029070a0e1c094891704fe1cd44c384fd08d60494070838107060e1c47281a3015a053c3f181a10f961374100c20123b111ae1aa835b01d225b2100c383070e3c04100901c834321d426c84e10ef904a60d08129070611ac26c8feb226a455c01c87052cb911ae1c390c684030224a1441a182520e0c1c283870a020f2c8a88feb22a63b448ab85ab0d2e4e74452412987020e0c1c3914b09b24522075c04b008e268a057c383070a0e1ca52810b140604740c181af11f6154c27e846309fe149c4e98a07141217fc98f404b808e1644014857f0d661da44b986d9119a09f413f82f1131e0e1c1c28735130e1c8c17195df130a234c185852906ee0e0c09484d909ba11ac0d080eb1d263cac80d8fc3006601bc786861d0a221d2c3ec9711118649c43df81cd009602bc10040ebabbe261426c802100320e0c2d585151d024d8407583c7252d14569e081af11ca245c04580891b3106861c08383070a3bcc80690a523ae3e04018822301da51249894129931e0e1c1c28735130e1c8c171830b0a520e0409491df21523bdc808822312a24c4c19a9271278209ac3fa81a125664fd2094c98f0e461bc42948385070e286c4bd96ad13164c7450088c31d2e40a4797883900665af428a88510252) (ReplayFast.packedGroup 6 0x24ac03384cb099a049c48686b301c2245c49b8143029e03a448993832e22246c13e82cf039e41a482e906520ce418c4c88fb2829f0e141c381ad2bae0b6441f957f104224bc156873504c6247c9c082651235050e18581fe823f02bc27b811f06160804b87826b0646263c0938982823f02bc27e800d07020e1c08f85310286053c26584cd0d6603840d089dd023e00341c38381029e132c35984cd01c20684298814307060a941f88a18854b118c48441a18a62069c3d295ca829f02bc27e84f713a6053cbb84143824e02bc27b84fd13a6011c2c88029003203fc4c181a1028609f437896ad2ee106860068383070e068426c8f9d052240c20d0cf93052240820a1c00d07060e1c8ae84d922a9049e0069600823f049c08f87b10acd049e05784f7001a0e041c28387099628143d0851e823f02bc27b800d023e55543688a04823f02bc27e800d0b2215fc1c08385070e1b7c26681430e6a517c28f812715da047c3908541270227744c789bd134e019c13281050dd2253417682cf057220ca0a1c0af09fa275c1c0838307ca17fc50a846311fd049e07086b3070a0e1c39a945f0a3e2bb408f8721270233ac3f187e7105e230c3a3898f137a51a44d340af808e00341c08385070e24b40578a030996133435980e1130a069c09386d1142615043d283312b96283439a89b515da515c9c082651339049e4ed80a90202050a057c48d008e24b401480190a7603fc0068381070e012e9198f89092a47a2023c047024e0034057804b00ce5dcc5068a030a5606844ce8941130a0b3c0068381070e463c24891768343019c37897112d5a4e0cbbd978511f902be27b812709fa274c057814f87020e0c1f840af824e5dc2023c127015e011a093c00d07020e1c4c040ad891e3e12006c0ad001a04044e840adaeee003409384fd13b2118c47840a987020e0c054400d83420034481845913e10036bbb812709fe13dc00680270032115c4f989e700ce24fc152897f124e02b40b8816d029e1524b87935f133627b413586b305a655fa152c141013d06861c0838307e20684bbb812709fe27ca0d0d777024e0e041c1810107ca17fc27f8aa0829f05b40b393c0829b45ec2548491232504a60d78173018f063408e40af89ee13fc504404b9406140c4ea400d8252053c0a684d7001a13dc27e80af13b6274c06381a10ed61d7c0259391137d06861319381132e155428689fd04ca25ea063c2632702265c2bf858d0a9a06bc07d865d12f65d9413289aa815f04a427f84f7029e05342bf858d054a19543b5804b015e0ddc2a683a4815f053c094814d0afe163415286550ed6012c3b284fd09fe13dc00680af0116031c145828f1d4102be05781a104d50a961c0838307ca04a427f814f0bfe0404550420186160cac42f414f8252003413184f709fe13f44f389f3139e4e044cd86e9029e1b4438d85ff13e2118c47a414f87020e0c0a783f113e1053e4fb87a504c64e044cd83590a52198c0a789ed0aaa1c8c07d81af110a25fc9af88bd04ca1acc3a189af2eca18da0a7c385070e1cd44d7826512fd05361c08383070e08040a6814f08320dac77b420187060e1c152820108263c4c26c8f0486d71364779414f87020e0c1c28387029d0536215841102990a961c08383070e47ac26c91da829b0e0c1c283871dfe13647844143828627e2006d777001a049a023ca030a0a2842006c00d029a0a9402380ad924e15344fb4047801a011c0a6836b015a07fc27f8932815b011c006814d054a0dac056897e86d70a944938529035e152407d89ed26be05cc3d287230d6604c43a389af28ca22f2152c4f713cd053627b83f5008e012c27f814d14160dac504414d808e0034025837707ea16442bf814d07ea011c006804b06ee02b44c780fb035e5c3c0b9826b02620c4c4bb40ad8b2200a4056827d01f603ae0d793c0815b03ac05682a5098e14520a6c0fb02990fd627f8047001a012c1bb854d09ee0e961c08383141213f44e983a507e317fc1f243a588ae281a1bbc4f709fe24ac499970f03fe09ac49b86d1122e0c841868911123e1cbc9ad845712610daeb87826b064a260a100c383070a0e1c90284d923f907feb87826b064a245a054c7a907c9003600684ff0251012e02581ff082602a20a6c6d926bd04a6bbb812793d2116447e40ad815a0a8c075400d82825ddc023802900320e1c0068127029a012c0ff80a90826279c094849101fe3dea0a6c141070a0e1c27b8a092e1e09ac188814d1365049e5018a110a06049c4ea414d8e6a1542093c3810706049c4fc844f07ca17fc5074143888a27a2094c381070e012624a84ab23510036bbb8529070a0e1c024800d141a069c39a8547136a284c39292e90f4a0c7ca2b882f01c222f49af86b30e8d0036024848d008e0e0c1c384fd001a07fc063812909b23a4c15282a31e0e131c74041299d2e0a941518f15098e3a0a063c0270b1a0e041c380c709b23a5c77b9429043e0c9c11080e904323aba063c0270b1a0e041c18ef31d2650a4110821f064e235c756400d89fa12341c08383070a0e1c0638145001a04a40a68143029f477c26c91d6829b0e0c1c28387203613648144129870a0e1c09484d920523e5415284c7240d04a61c1838520363e3c15284c723fd00360a284fd091a0e041c1800d09b204a42638f2b1f02))) (q (q (ReplayFast.packedGroup 6 0x3c642b940e3837e08fc0e081bf01d24dbc4d688e90ca2116c4dc409d81c6069c0c0830f061a02744a741818302069c071809d12ae0c544bc41a7834e07040df80e926de038c4d4809d0b2225521b4cea504423a2a0d3c0e328220092071c02501d20d14071418181d20d1401240e3838206fc074936f01c623a423189b881c7038c186866681c723ac23189c6804b038c012409d8a2a03a2012c025038206fc074936f056a06f404e8955121e048c0d381810a024134174824b04920da44a980a52806255a1b4c265129d06060e081bf01d24dbc2ba40a5856a0d6c0e081bd0f625224420883b03020da4442409d838206fc074936f0aea02942b9402581d2500c01281c1037e03a49b780e312ae161c83f40258aa2087c0e081bf01d24dbc0128017013a186c7524551843e07040df80e926de009400b809d0aa223542ba81bf1d5202344924551863615ca074c0e9043e06fc80b9088827b0c34166913081d303a409e85930b02163c2c4806711ba117c4ac413d81d216042c781bf047e55942b5813d2c7a1864331962b0aa215fa331c59303821604af7456b81d255940df823f2c7a06f497881e90382007c2c4850121a23f44142904d21ca0ac4ae087f510021dec87383e1078643b47b483d51329150e22c897c8a030704860413d8c021952074c0e90c3204f44ab896b127225543d38313035a5224420883b056a0d6c0e081bd037e413483f90c1039e092c12482e712a6317c0c083698dc657f209ec0e9027a150c280831306d104f609e85438c32270422c88ea827b04f4280c9f508b2241a09ec13d291220f445185010a8614f429c89e50a5214bc29e89eb026606bca3a45438a7a2492280c7a701d206fc2808df10e9114063928369935a1164474413d86d2186407481411cee14044ab89550f4e4af4392883b105e4fec49c82b506b607040de854312d204f40e7824b12a63da44b186e51109150e49c81bd209a0ad40de81cf2e22254a280c14101c50da630c80e9028239dc4b589bb06d2048c30c89cb037e1ec458c8e6e86d314fc4fa40e981d2252c33189a5038206fc1808131126a0ad40e78619139606f48268323131903a60e081bf060204c430c80e906d22484192891486d318640e081bf060204c4074832b0a02255a121c69d10124a1a074c619056a03a41b481cf0ad624e2074c1c1037e0c0409883030e42198c074899312a6267c48c81a50a6a090a1b4c1bd1f6a070482f81bf208e0c0409883030e4203a4171861906d215ac2a182cf20c115ae0e081bf060204c4074893b1286242c3d381a50ad5090ea6f824327e9150e0e081bf060204c448a81bd037e0704180813101d2150c2aa90708a8703a42a1853513d50da64ab893912ca243c1698535034a537c1b493f100620a4c2d492fb2a75198e0e081bd037e0c0c180878b2b71090e31980870485186633186192e1e16042c986d903824914333c8e308c62622331c5810b1e06fca0286572112237423189668c6f07040de93688c37247404488e88c331ef470880e28b230c844ba45758aea16444aa832d1239164618a8317121d15d64a78975063624522a9c10d2d490ad62a98591056a114430c8900856b15d40de81bf258a27ea159c2e905660ad44444619837a06fc96245c3ad6a0d222c8c5530aea118c22788f68b1b41ac8cf81ed1ff9161e2c3890f062225522c3c30f064e24722bfc979131a0c4c4ba4575817219ec6314573837e1c9a2b5c1bf047e08f4319808728e50d9e3f2883d06cd159e2ff92f28aa7237c22c896e8aa307040df833b118914560df97148a0358ac11e413d837a4132074c13d01d1138665d844f199509c6138830889bf290427f8a3c89bb172c0fa934889b700343dc85ff26f5134e03c929e88d7130c9c644358a0a2de21fbc67122e10fd67ed84951fb10fc62318a62874b3d4cae68f54870f118c22b8a4c86d31e9c9f78368870b48bc887840721fd0e0e3dc83819c661a421bbc32516090dae00687330e6e5b220dbc5c3036d0d5e1498faa85db12a424991e885731294251848f23d90a961ab937c83a30c7c609410195e2117c51340e9838206fc39c830881c758acb1e40a9801a065405980b72c0e0472013c027064a0c8c588402798760cac56740218b4e0e4200cc7b91cc5003600c800d21b5006600c80e3004e240c054860103a20082013c02701c7117c01040278cfe040447a40218032019c07440198042006403482a5015217fc00680210afe009c2c683810b0e00641c280e32d5a1c6c10f86f103ca02847db893f0c7657c423342a5854a236c2318946854b0a94006938312bd0a960068383070a5dec883910d2f0a10c447c426b90561fda100c78d0ee107fe35c82db294506860448f10829f461c7704143a24e49bc88741278f161dc208fcdd7238646c420791ce820300342bf80270b1a0e041c280e3043e1964a15863a815302a422f845511e902a60068027003203a407180a9043e0404050887f138623d2074c8f108b2273a057c54d09a5011e83e8fcf044a4382014d07d1f9e088c75c400daeee02bc023800d0b2215fc1c0838709ee13fc0148a0913b624cc26584cd01c2299c36c9555142e03a418589b081d359143f2883d01d2499416c8067129103a6706826a805302bc27e84f7008e00342c8802907020e141c3811f1246) (ReplayFast.packedGroup 6 0x14ac5ec81c316d924465ea81c316d10dce29487990f1e1e1c0c585590aba4bb46c2957902d6244401287730ee20dcc5d8942318ae485403b886303b61df248ec18b032650fc43281749237019c2ae855087030e0412443ef807637f403443818a52064c9e480fb0ab20fbc3cc87870ab65b1c1c08d74923352c46704917990614bc6444915803601a2489cc270a56308a488c5591c3a385c34a8e1e921b06640c594208493092447b840908931144513424987de10243ca85590282242c2988cbd11ee23f44868c830492336c36880190892326a124c55909fe1b9461387990f0e09242ec8690921b4f941f749018812156448743ef87de2432270c5591abe355c34a8d5c87df0fbc07d84090aba138420485590aba14ac480490f921e14e42958cdc921f333c2978cc8921b10242ac890487df1024294818b032615641f78175120b23fc47b490388121564289c90b160a14bc57f43ef9a4e14a41f78513120a563c484855f1205242e298854119b9242620485592bf630b2482c78f0f0e1db4b638d769207360c6f34513920615642ae92ed0a25240e6de84090ab21574287890199b2113c65f48e388121564adb43ef8ab2157497684090ab6238c48083ef2ae2240ca1f89051212241c72a82a91ab9242673082a91abd241e287849b199124162ac8d331a6a1a5469743ef87de34f469182931a5124062ae890087df0fbc6f982911add240e29488e3099d2406614844f184123fe2278b010a62336247ec4090ab223ee47d853b201123ee57f852b15f523e62c5857d0cb1238e32d85590a52156c0c581930b661d9c32c81770b06162ca6b949709164bd4294818b032605dc2ac855d25da102447188f91a62386c71f81492a5123e6294818b032605dc21888f7881215642ae8cbf0a622be2471c1930a52062c0bb84090aba34cc70e814915f2113c580440991c610246dc48e3aade238a47ac5b50cb123be0088dfc91cf1a5c34c8e2f2b1e376a471c5590aba4bb421084231a39236637897110e3a172c9ec473fac521cf4408868f0bde1efa384c7b5286d198e3bb887e8c6f02cc05b877a893b16ac01c849d2729150e2d384af084e1cfc94e88b48303104438491a6802f060400b85428303238c00bc8ef002e198c31b88d908b20ad44cc81cf0301236615a88d9039e239a477c06711dd23ce216910291df23d4477845511e523d622f8459139923c6377871891db3a2c75b82931d99198e0e081bd11e116068718fcf052642fa162c1af279203ec063418191b2116449e401791da005c0c0866f191e16020c0c181120211644f7418188c6060200bc1c1037a005c47a86631ae61c4416288f71342118c47348f7856a06f4a2348f5928a118c46c401791da005c33785810f721a442ff968e8b0300942c98581261a5ba436c48f1a0923ec4149905a91db23b422c845113bd23b647b844511e511ce23984ee91d73d6c7a382931e4123a614f8a6691cb16ccafb48e18b5e1b7a46fcc1b09ee306246ec5ad0cad236e02d8dea91af17ec2f8859488f31b3423c84ca886f15745ba8449086e2d84b568b7c91ab1d2c0ba48d3900e05d2467c0830c5e0862466c27f248923160e693450b960312445d00b052a3f9a2dfc0b7005510de22b8b6a8207188c2da85c907ba0e6c008801307820f0c201843710661cc4948879f0c0e1ecc0814517898253ea1d5c723075e0eac2df8431111621dc28b48c380f222f602180a088e3030c238413f8bea0dac398813e85f70bec1a645e989764d022f3c6a3097a4cf22b4c5e90ad2179a45dc5cd2d45210e16d8843299900360069720914f0034b9848a5801a5d32444c00d2e692216006963290ff0034a304635801a18d243ac00d1495217e00696068bfb00342fe485b801a5c1241cc00d2db91cc6006873090670034b75482b801a4dea09bc00d026d2076006881c90230034b814809801a5a6a403c00d284d200600695da8fef0034b5547e9801a592a3f3c00d2d611f96006969e821f003408747e3801a5b3a3ecc00d2d011f2e00696c88f7f00349f047af801a366a3d4c00d1bdd1e9e00694c08f4b0034a28477d801a4fb23bdc00d29011dde00693268ec70034a0d474b801a50f23a4c00d26851d1e00688ce8e8700349c5473d801a4daa392c00d23ed1c8600687768dd3003445d46bf801a4bda35cc00d251905f6006817c8d3700349734673801a499a32fc00d0cbd00ae006802a8b2b00342ca46678d26032c7df96ba8ccb0034942862d2e09085610a8fcc8cc706f482b4357806a1a641ab45678f72159a30dc3d72e4918667448fb904563eba308c5ff0b231bbc97c45878f1a1a4213ac57d04e90bb625282ec8aff125c4c845758b46216a2b9c3650d3515ae1858f228aa32a34541424ba7d2092a0d3c593034d09c609a82708a2b00e433245018b4e4d1a174c59f2da90b9e339968a8567003412382b5270909d62c295fe849718a4954424985b658c20d3c6f504e903a6256966a81c70c34b1d40a5834a204204ed3b32b11009615a81bf013a038ca0c802512ba116446e402581d2145401280e9068a0292095c12b0c21029605289010303115c47940a5835606f404e904d037e41fc28080a50f5e1ec44e340a5856a092407182e904960b9c04e835b0566118c4e380a51341038e0e081bf01d24dbc0718955013a)) (q (ReplayFast.packedGroup 6 0x39ec6188e552b4a2aac1d3c4d91cc10e8e0018e331b920fa43cc87870d1256cc0c582490ab215745898e711c82395c736837b0d2e1a0c6188e4f2b3a221c1fe8d9d1a32184c11583a28007000c71843a399c622649d640038ab6157400183c72ad60f3c71441238b0a15f430540038006064c2ad812306f313fc60d41b989fe2fdc0e78c4e8247062c0c987870f2a1c6453340038316240c3c387950aba048c38a801929220de4714856503261574001890108c62982091c18b12061574204949106f238a42b28003153a13fc5508cc28007062c71d88e71a0a064c124855b0ab2113c2228451086238acace956f110e365471b8d13037208ac2d086170c86226444f889d24e21f043f887d3111a54ec2e083a70746000c362812307562aa2204c18b1c76064ca798dc8833313f4678418b849237140cc818b0ab2158c2048d13023a131c2b844098492371420484c71b0910261248dc51196158c717819303321e542ae8e310812003ca4885af1c5210cca41891f058e376c40d84dd10b221bc6be8cb10a06241a219c5631c6209246e288cb1c5e1574a488e2909b2064c2ad8433186a140c46f44338f2a5ab455544098326158c7188d390ab609246e288cb1c5e157420494911c52136461a44098ac638c42ad8dc9018a22544918c4500ce10cc20449238ac638c46e4889507d203140c986ff0702355a24ec6970939248627f8c34923b15f4304491b849237146af8c5d1a45240e1248dc51a72240c71d8d3d0922317473049039a7209246e284a9092634bc62e8e2e89c3156c2ac8dd112061a6434b84e0923313fc533491785be29fa486c5850db9240e0c98db125fe37421bcc37906f638a2462c067247d22561e383d9121921ee118842b0fa121ce26194ee901b16cc48147c98046086a0c9c1931b511e761e989168ac709242b18dc48813156cb948408886f32d46d641938f9206640c5879503260734164892683271f240cc818b018a16bc08e87c9086e07a41248dc50f3a1e3c0cc878703261e5440684c7196a57a416382c90d4a520c57688c50b2a236410783068f931e1c0c58375086e0b6416e87950f0e1c642ae8c8d08a229f2285cd5f09b22c3a21bc437124609246e2850b1ade0a6c6a9816f112a2c3c62e8d5f10f603443c3855b0f2a248438c84d90e0a04ec5bf84c51aae0f2c6b6450b886e248c43d80d10492371462e88950f0e156c0c5829f052e39846c487c91c4e05bc49084d9027612342628e3b0b5600e41e58391109a21cc285856105b637240fa837516ad21ee48c891b1be510de0cc818b1af222540628795033224a416485cb2bd216bc16386a50b2a09246e288cb0f1e156c0c984371ac6357c6918b0f098e32d40688aed10f613646a994f7060e35ac685820b046607d459544378ab615743ca819912520b249c382c70d4a225406285af049237140c58297125610dc49284c7023910de1248dc51196156c3ca8769123a388470d8e1f098e520c26c843692571e540cc8929059222540fa80c4925306640c58927901a047244ac8951b0924963c387950db6238438e4923924635bc1508d2292470a7414f8d3c912b1e540cc81cd05922034490879503320734164880d123209246e28c5d112a248c6af8d6f1a96124c14d870501a2354c0b78925007a355c26280fe924b1574a488d5b0796241cb6d932492470a7c6e848958f2a06640e682c9101a24641248dc518ba03846e4800f0e0e248c14f8d1f1cc237cc0b680d1246a09f424695810b0a38eca9583d92696225472549239b921c1c070800f0492371462e8795033207341648d5f1ade342c6a5849302da034491a827d2b0216146ab952b07b24d2c6ad8895912a4c92406c2491b8a218c65a880d1a960a0c6a949219ce20a7c6b140ed81820a1c076491f9bf606643ca82c71bb6137465280c891c70304471491d923a247c69582971a59247e14e82a31bed24766a78d230532354a48dc29f1a95246614482851add245e26c89072a46539a47ec5ab053a23f2489ce0b005524462e5860a84870b94121490d99fe156c2ae956b1c51242601b930a920f136496149059a7e35ac6ad8d571a16357c6b188c709b233f2481c6250ece08dc32b49018aba30ca47fc5a90526596a47ed5b127ce205a270c4e11b4923de011848a91c7568c9494861902e16ac9f395b08813156c21a8b7a870300d4a064373835a13fc37288428493157c2ac840906e60924430878f07021e1c29487730ca224121b9c373070214a40c5819328e90dce2ac855d0f1e0e043c3852910c21dccab68771081223f4abb891d06e6395cada8e3090c30e0420485290316064c2ac851328ea24021c0c24907020d1c486890087030e0412484090a521e3c3c3855911ee23f448186d10eda194447f4381861609242048559120e240c1a1838110c206b44718cd1120623dc12484090f321e1c2ac84ff0dca0b6caa885d911fe19443444907849210242ac855d06820d1c48b8cd7121224640d684ff0dca210c662845115311386ab88dbc8703588c57243739c9e143c72b4249881214a43c787870ab209241c0890f1226246c48883732b2624746ae876d2aee20646af89071a450dce2ac84090702064c2948249121e244c48d891103160dcc0ba957909c2355c6af8d0b2b3a125c6a1956f17aa08ac6b549119222) (ReplayFast.packedGroup 6 0x259c571497986520c9c57b497782ce056c0cf497392e60ca41938b1092eb216c9d4497399260ccc57443f187e230e24b8c29d29d925be0d7926c84ef09dc2ca496d8fce0fa24b5c7b30e3125a63ac857092cf0ccc63e49658cfa1ea2270c68509c1258e30087b9263e1f3421981e692c31704050495da5f21c6c2d987e689c300942f785ad0d0e13842ca4959900e067a4a2c0d100551c8e092872328b108564a2821492af063c0ca80de92ab1a6c3b64953853a0a847f140c98192216a4a8c6730fb9253e7f18c69225d2536a688b8d17220b54533494b826e148a4a4d4250a0d251e3c187930d1d25161548e5e928752a48704941a97654d23e3c2310c2a1f1a1bcc37914cd24fe42d819c927b020403e855c9277151413e413f803a007c00d85eb027d246e48d893b1e0a088c856493b844a08c47564939946e11445af49378e62149249ac35f06d60e32499cfdb123e3d4a1bcc50906f124c6117892f845a3c6a496c7bb0e3124ae09c802a92530e343b6835f0699249eba882a905224582492ce8d1ff6051c7924923852e0a14860491f85220a7489d491b9d2640941158fc28a0f141c5e784ff1791244e09c8907826a00aa482c7190dd609f2481c66f2be5240622f96109177010408c811b0b8222ec04f8153009d239e2d6950c91bf3af420690f891b7581488448d9abc24444203910291ab4f3c977974291170d84085819e8ceb1bc43d997470e3217c42fd860511120fa433a88d88897112c4458f2691a320cca5648cb841a04e49fe925291830bc495b48bb802e1704020877d013d229e086811c84c30acc130405980b201540cf489f8b6e5a9a3bfc40f0efd227644e889f1f4212bc7c2489f892e12647c6489dac8e3eb244cc0b9260d225603f819e910f2164a6e8bcc90df0aa4aad4859aaea32da1ffc40107fe18ac291425384a658720e2c5a50389206e5a68b3314ce0b5459b40038006236a40ac00311751fce00188d48207000c0814665800619923f8c00319711f9600195d48f3f000cbae479980065d523cac0032ed51e3e001902c8f0f000cbb6474b8006229a390c003242d1c7e001970a8cf3000c33c470b80061c2a27ac00309e91b160018ddc8d7f000cb5046a180061f922e0c0031cc915d600196be8ae3000c350456f8006586a2b2c003276d158e00196cc8ac3000c723455d80064a522adc0031c791566001871e8a8b000ca0945138006525206dc00301b5142e001874a89c3000ca0a404f8006013a12bc00304ad10de00188c08867000c9a24409800623421f9c0030e410fa600186be8757000c94243a980064a421d1c003259d033600180cc871b000c3cf419f8006067a1b3d72916f502960d2832306ce02921c5c1af1bfe04721bfc0032d7e52d2124c2df0a0a21b20cec7e70e31064e00188db0781032600186290cc90316a4e8512801f1a9c16340038aba09246e28003071235ec06280870066003ca488193033a18cc6918d5b18ba0f242ba80c925fa357448288472b3a062c93887f31a8506760c98d6b0756064c2ae8d7b018a003ca488003083e00cc2ac956d0192356c6b1891b1aba0e3426c806f0862211c3e08853075215bc1f941939af6349c1d5819306fe37020c9c003018a107c0c9819d1b3208b46d6437f8006031420f8193033a366410f8223046208b41bf8d8d1b9a35ec062800f000600cc1c482491b8a1e3c3ca85ad0c4a1dac32b84e11ba21c14b59437f849210dc6e2419d8492371462e80030b56031420f803303260eac1c788510ffe5704959822d033a32d471084911c3d067624682491b8a317400183891206487c68a8e20818b35ec00180c5033a341c68b8d18833b12346bd82491b8a15642b88d26819335ec001891b0922358a062c003032609246e28d11071616ac01c8d8518ba03246e483d70746340ca5980c503e221344468e031c2a15841bf40c980061574a4880c907920f5472040c981921574a488db481930e2c00180392966211c40a87c1049237144438d8518ba067472680c91afe241c72740c98492371462e88871c9a00ec0c98799037a014426e818b055e03246f080d1122506761c58003007252cc42388530f82064ca14821f049237146c2816d0076101c21883ad2a5a067493b8d70833b000c1c581932852087c6c28799033a062c92982491b8a05b4acb438b9af6000c1c585a30b4e348c1248dc502da09246e28d6b2b7e35ba1c5c8871af6000c1248dc50866372469383e907ae31742048d5d0716211c3e0855b0a8a10c41d4850b1ac5156e00184331b920f5c204838b10921f0c1f48d632abe353a219c0030aba524421983c91ab510ce2ae9491110e00ec6bd800303261e6421984dd03160abc2048d5b1aba348c48d838b0862211c40a8853019254b46a58d4301a201dc40444338aba524469f8d5b110e000c2048d5d07164ad41d644098006101c20e85590aba35acab68d5c8757000c2ad855d078e0f241ea956b1c810e8e001819303da340a0c5c05103ea4f5a001cdc10f0e062c3ca80031c661c546e4855d153a0e8c38083a79542330c2288a96874709246e28003007e0e8c9c684b72b66062c1d38e4a87470e8c0018e330f0e062c3ca87150f321a246e4855d07561a0c73d8701291d0eae1d180031c661e1c0c587950e2a1e643448dc92b66157467787011c96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f2506ca0d037a0b0a643ccdb190e0b6c6278b70990f2d4c16e8c8699b72cec6278c0e938f126c4e391ec99b333649dd8eca99b3109420f910299af090417882448bd3324c1988ae88a4f149c2f48936821f57a40874827867a4adc413498f931e0b34b0c4cbfa1c210748694b7d96fa32fc2118ed899a315d42784cc9867a087213bc02504ee0c1a662c0d9033d2dce13381eb1a892d663dc871888d3008c09c8468969f2cec1928b72968b2d645a28b4f16b60c6459b44f5821a13d4a124cc3a1a6107c75c44f58f2e13d265fcb7d22ed31b660a8c9f18da328418c8c4a997b5d4c78b841f23dd09de1058277060907460e88c0281c7038cb954c518cbe13c24fec73d13f906e628481b897f32fe40e78c50996f01fc10e49c3a6ca270c9b9889c988b526465b4199988a140c2848198997315ccae44cb785d614e429d8b04979f2ed45e782db1725154ea4885528e871bbcba3469b8c9a1ed43a1869b282d32d669d800c937726ec1c64cab86c21ed450d868e98872e7c6218b90994b2ecc707421581c20852562cac52bc62f020bfc32502fd326e3389672881306f43c589a708112efe3f38d9097170b746278bbe85eb0bd413d4b6196c2441c1e490fc8c8b2ea45dc86451715323602c81e2990717dc2ca4c7f9fa23664872495f92be436a634c35321a1318e2ff97172d59317e2ff95f4863f0c7c5d64c5d8ae253e261acc350a0614145e74c4f85b20b7c5334c4986223812621c32b156d1dce3c68772957b2f441958abc958b0c941918ac493d71e2c4f545c38b860d4a620cee5085a46720f0c1cd03c210ce1338432986b2f1c2848be6986320544ec485b90b653ba5efcbdf2b590c6e632831b15d125b64b69370844f3a6c1138fc895a708b41108eb295931c9c564832915a5308618d8ac89837121c9ac4bfd8b661b5a563c30f064e2b1a5fbc307026a24ec1814223a1423bb4111900497eb11ac1f24137826e5bb238bc54115e500363dc9717001a16cc38b4b0b84fa39ca47dcb0b11f52f8e2b886d695df2d745778bf48def326427f8c9e89eb13d4a3b859488ef1bdc2eb4111822211da5bfd0b71df63c5a223c555088e153a5bec41b083e3b825bdc6712a3515fe86990d721ba42fc86c857f1f9d2de67668b759fc6088c8454b6d8fce24d25a6c35f033d206e5a6881a96c30f541e790f696af0094444876e962f14ac58b4b1980b604341e24b13a11e3fcc112916a962341147d84b0f844a08c475a49319d3224c47754431853e340a1d6c40700e3187403884311aca0eb257fd09d044245aa577c1cf18950336339802b019a04721bdc86d181d06de1bd81b6925f472c497903a95c33c3c8034aab845a3b8a554c22f04623b5a24ec49d21b12a862db839a84573a741158fca953f343c6e582311a89206e40d8a6705be2ff254ed66d153a08acb3d4a9d9d1a08947534a8da65a3a3a53eca7d29e92a0e916910294ff362c6e582251a8929f61938333063631aa538d121045e3f6a530cd8b04423512525cfcf044241f2393c321065a0cbc57743698e4e0da411682271f7528f688f83d721f920c610f95091061286e323864d0d36274245fc8bf1fa23aec11890f294331d5c310865c83f7326c5fa8c7703f631b2418cd8b1062343a46fc8df083e101c7604a17806e3c8250ac3db2201284e1638a0d0f061e4c9314a118b8248c2507c5ef0c061a142d680170b2a15443119272822b04540ca9272941b269c1634a0b934e4f7a504c1952e5d281e2d6865c940b00ec0344a0380fe534a500c2f104f6162c6cb49fd8c6216524fdc07f043511de23b84ee93f3169c2d5909120851cce1848733136127de2d785710db1110e03c844293eb15c42ba84d093e71e4c3c287188e6f1ccc39b85fc93e35d1494d49ef8b9251da4f6c35f071a26f61d189bc93d718c441949dd8f6a27741c6496383ee01440fb92f90f2e258a4f4c54724f5279e06a893a93cb1ce4ab149e18f6a1a2a00cc7e70031277e2b894788fcb05642e092ab0fc9277640a83c30de61d0a4edc5752679161e3c0858693b3000c1e144358ae21b742bc86fc86cf10d41b349d780b2077a1ffc3ff11912756620827c93a7191c3da864d0eae27464d3838c939f1e2c17a82c680ab0d8c12d925300aa272a4e6c05503c925ee00d897a93433ff44d08f76939710cc0f249c7896222724e1c89d096a4d924e0c74b06a526fe31089bd8e6616524bdc01112f526eea0b86f70b29249eba8892717c640f24dcc58b043526d64da900d07a640524dac3d90796408a4d9c45118fd26c639b8594935f113c54d49ad8e624cc24d5c0db267926a625584ad094e47e24d3c6f90dea165215ac247056a0d8c10682f712fd149639881370a49268e97589a2934b216c04b462b8c560e324d1c459153d2686148913e933f4b24a97479f835e1e7a4ced03920260f3480f499bae26096a4ccc6250b29265e8098f31096240da4cac38d0612151437e499380fe329a4c8c7570ec20e324c7cc4305a231ea4c6c07b0175261e4c3898d23aa1c148e4498d8e061c1c8e643d1a3720f42449c65d0e52165231fc63f1125262e6558af29313023c0468a24930f45b48b4870122c92616040954a930725b432b4981839a099c2a282bf0f3216524bfc673033d25f63d9876e92f700744044979831e061c0bb496792f2) (ReplayFast.packedGroup 6 0x45e2515cb311659023e5af808f011a28aa5afcafb01122a3a51bca3716be114c5b14c6f8b624ea25c0c40f222126ae2198c8c89d313a44d54a4b949643425aac16d01450ef6b6183bc969731bc5c0413d96422c7458d813d163d2cf65a58b55059a2cf25b5cb6b09ee2da2332c1bf0cc92cfe6c68d22965f2cbc58e82d11635246648c8b3e98f72f1c27b8bc8989f313c63d82dd18192e2e6278b8b1721377e45f8dbd069134ce9238d331bbe43d2332c6651bdd2eae16e82cf175524864908a669bf71bac9aa4df78ab616521dfc9a705910ef685e83bd077e17441644df38ece19725aecb5d1913116451b4aff89a213542728ade95575b048824aa98abe3cca114c229045e3ef246bc8d70c5b18a431683aa8d8f2bfc7fe46c18d8232245558ffc8d8332245548fa48adb1b1c2b686c09be30a7c7ed4def8e261c441f4857111c137ae0aa8058925f028c4974de7a516498427684ef0ba6560a6f0c29f05130a247e64ddf853e3f426a3c9b504fd34ce92390d08f771eec6a34c899dae3fcc118916a9707554c5c14c718f5e10ea637c4631481241e1818305041a241a58bc53b0a722c5a60fd643191117a6186832518e1009e01385e9182102b61489142809748cc02584a7015930167c38f9b092e3e8a560ceef23a527162c58d32926330146378c1e925f24bc4e2893094ef11642228a76938b08cc4e2456b9d36157c74c437786ee303c565832b1859112e2b5844a86ef0ddc644833115c90dde191837692e725cc5f48bb906562b026eecf2709564002452c18d114934c60b4815d033d0bae2ab82eb1a612c4658890589bb71cc42914dd7854657026e8c16502b2067a6e6c4d9258d37264a98dc5960e299a6b6c579273d331613f867d0d89271e4da802a9387448420e90fc936b0354662489d9386227425989c6933b26d44ce414fa30e053c6b6840f1db937067a7828721892d36b0f86a501b203545a6827a92a7254c7e78f490552438a6dcc627080523ce1518db88e1b1c3475e88f321fd36f67e382f1117d36e614890c09b6b3f44a6490e4947b1d9ca014a15942a28f26d8d0db21a636b62558f489b533f3c7a48291217d2c3636896268c5719f42b846278c4e18aa4d2cb0d08c628aa33bc6270cee26925a0ca3308c62d026a9c21f1aa5358eb098d629b4b00fcb834d9d9a56366e01b80331cf9366668496269b2b4bac54a84511981363622c8457147d254e4a98f211b130a7c7ad4c33a5d630ca6c2c4b51845360e3bb91709aff5bfcb134d7d83da416a6bdc563139528561ea8a1486670ccc1938c129af31b3c1f44c7581a231d2242c48526b120a621e843b2786061c0ca88289aef3a44b3c4c2986c21bc43cc48eb9852118c52f4357a59a0d5c10ac21511d535ce6ad88ce881b35cc2068eca9ae710942058ec09ae33ae421290e09adf2c1c556440d881a44426b6d1871db12af655e8bb49ad70f2c86249d186c2274269fd0d31f9e34fca144d658f6606726b1c8790719357ebb793c29abb4cf49ac4295896a0a52694c0391a51182e2c1857b0c15356e9e186928bbb14ec29c8af686af0d5c6cc83931fc617747e64d59870e2f6a6abc4dd24c20f926a9c8cf1f8d24762c2891c9aa3125c90c4d4f9c661c6a6a5cf3b209e127c8284d49a1a63d2424f90d880e3062c0384d43951e332e2318cca9a7b41dc69e90fd095e447269fd3b921c534f625484a521fd0fd61fa8f20895b57341d284ad225134e6418899106d134d682a912503da3f72699c57d0cad0f3691091ef079a480a698d1ef2cc240da583cef128fa437c38090e2945b2c1c2288a2c9a5f1ebc2204d2d8eee097a695cebd005e3d32694c0331d15349e7e88d5121c9348e5b784631471347e0ed87a49a3b3f44b3090e480e333bcb3090f721f2413c0389080983715e4b7143ada1a6412c86a907d075a435a563d6270c4a08f2562c58b2e1126a681f96611351027665985d501392ae67ed8ec5045a43b249ac48d1835238e742802f1d3122960c281728ceb1ee449a44fb86c219d214ac29511c507fe27d81fe8153061c05443d3802e2292004c3d300112076012881c8d4306bc3504727958e2ae2275c72715890f262e884ea875b0f241d644098f061022563c321158d280611a8a0093cf065c4f348d58baa23524b2c68512c9003e357800e921714fc48544798a8e11e243fd4c710fd21d62bd887484eb162c13a4725802e1c925b9cb731b4d0bd635682f4919702c44654d19807252ca68bc3df276134561f096f4896f146425b857b0806008c2be84889a27005c0154d118c9a191c00b8594886707342194c8582625a62004c59b00110df61be8c8490df3d248698fcf10de438a685c1cf1bbd26ce4d98a7497a729342288bd2870316f41c045d78c9e005c3df873d0bad077694d81dd2bb929c653890ec9a0f3f4c88182311d7934167908f59046239f24e0d43b1381340e7ed966121f9340668091f1083e3c6a67fc41d080e462a678c077046a15dc13bc02b026b04d413b4cbb9976114454749a999e226a4b934cfd835e4d744a84cf1a3de47cc2598f8699df3f547eb8fb100e23eea676cf4d1fa60a4486149fd802e27f2675d04f03d63f4a671c07b00fe157266ec4d109aa15242454cdba24243f48418f0d1d890d5e88290c31fa60d5c7a649158026245263ec573180a)) (q (ReplayFast.packedGroup 6 0x90e11082428a03140451042ef85de0a62589c69316252ece00b8d2c96db31ac5d94b57866e503a54fc4c72bb120c64188a9e84ab18a412a4945838225124ccc1bf133125b60df8cf08b8b17144b6499586be2652293c7310a4d10d63c1843492c718044b149eb8f2627aa58bc7b916d9286e3da8a1a801b003434647238a6a1c8a46dc3c711b526060e0898084870a2c12141dd83ba42f2569c7b316ad269658b9568874b0e9415289a4935f339c23189ae8adb22342b64a2d99ca15f49a0477985321b8492243b38766387a113c77917c1088e56982270445113e1878ada829728b4231844e829339540a581491cfd113e2278a2c95af201c0bc4315865a1c9c18a8ad6956f2e7c2a08ab698d70c8418a832f18d539567b59167028e3b5a045c08b14a1356631291e327ed0a06b6380a328460a0253dd3032b9e10f21c3c3871ab129a65348a7a9ca334cc6e24c91853223aa06cc27d04f6036499b4c218e4e300c6108b90984f02245ca408d811a287a5b2d72d119d095612a95ce94a732445b290aa8a5b309c2964387870e11645294e4f88da1b84085878e95a72b4c1114e4d8eee494a1f9c1cd04ce0fca607cc2d181e0c4c6034e4b835e005c9ae806512a1385e9088d1f80ca33f6030802a8a031e0c68f4121a1ba41f475c90e321a61404036842900660482649c06519f9314669988ea984b06acae949bf937e0c1a153cc510cbe324a14cc299054d2a4e13e827b1bb25df209ac27d026a09ea14dc01700c222ec2ae8e1700550a6614d8f5b053243d214dc29b05423d2a153d0d121c60a9c7a44a658a1e2a4a43ac19b0f3649ca35ec4ff1849116e532845a895b19546908ac510ea1af41e943a5895a0e9489184b3223933ce21f8cb319e5391e2df87af24e5390611e809f1bb2493c13f4e3fa56e133a250cfa3244a12849094e3d8c6e49ca71dd2691d913396ab9813319c938de31b84409c6307543d24e2f8f4a079a716d0f10e0243d2715c017158a5434714cc71134536d65bb8db49c4f05840aa804e85f7066c0e882fb1b5538864d18e1f8b7e1102532c45d08be299270ecfdd116243fa70dc35f04f1348e102825899271e0c64942fb869a0d7c17d49a9802a00f424249278b7e20e421e48338eb2348a392c7251cd10bee0cf82fb0719135626584d509151c969d987252d8615e4ab0482990665092175c92705d5119ea9a882885d7119c4d482ea84ef0094a9a808304ed1356b1784d49c3336bca648d4484b30acc12c4e1780fe08f265bc179266a32da70ad3b32a8e48ea708c04b2d1a445424b90fc9c1f10fc4d14d95999a13fc6634c65a1fa53247ed428d851a23cc7e64ae99822319418b8ae899e710f421d80b72cbd33969a095730b0a24da392d3b32d861c94b4982589347268c6ca4027804e038c181889c88474efc211841b1d792a8e0c7818702e5123e24790fa94533394551845319e50bae2ab8c4514520baa6f5c1cd03be099c6f592ac9c0f0acc9294e05a6361e5c6c64e0380fa552a2b9d31528f107461ae835f01c70744a7a857301c507462b981d129e9380643192c9099916fe05985be98c3303c572831718c10ee63d783b89bfb490464e4c0d888202cc85542018f0a0802514cc0d23dd049e3c18126889f113c5144477a71255b21dcc3b908ed354621988849927347c27845a78042169c9c94c1d82c6055c0cf445b983a297422d8c148d5b156c98b46ab9bfa1aaa176d4670dc21ab4a4942b985720bb2639d28f1c0114be61d852f186d14b661b852d1845312eb4b8c93061a31ca15cc2b91aa212bc6254d51857235448f94c3f8a5614e461f4c278a6e14ac6134dfd9bfa128c25291b29bfb473425791aa9a6306bc6984d8d821a13c4535c7831b190c0eab38a6b06050bb6bbc82ed23f2124490e46aba38e474425491ac86070c0c18086ab2b5536363c58793137534c60bd933508d9348e366874f102a221268fc78b0f261e5c4dd4cff9b5e33461ea8dbe9923188cb764c599d32404c209902a989712648f34c0da8523a64214903691d723ac5f5c4572e652e2e5c58bea980334c42ab469d82be25821c7c38f0c850b462bc85830b0a11b450541b78d3a06da0c9c2d103260b6c1668c5885a3064c62382d119212ffe8fd881a946b117c51c4a33948228d41688a3285ab376491a419394ce304416a8c008007000c0cf8193016600aa5d5cc4b18ee0b5464f49a7934e47ea573c81b1b4d07fe63b8c971502327c64c81ff18291cd61af89db0e69245e48b8ae6931f263c5d5489580f622525d5ca6717fe0b546064b2f965e2eac53382d717192af62e0945293130344362485790ae4c3a4b3c9671579215e4c4885699475c041e1801b016e42ac939480190024aea627d0d31f9e011c3e84b538e7a1a3a4dac01d017626d2591d27318e202dc1e14a5badfa153a517c7b9002e19d4362444380e6110a511ca2f14b6288a49ccb2308be28c2480c90112710e3e951838e969f2d3c5a94ae788a22b9a5b2c07d033d2c9e4b4874f102a3442589d4932ace5a22363c445164d08a6363822916252bfe36686d50b29134626884e715fd2d8e4f785951066334253bc6711a3d26ce53b89b296a319c443f4b39989e2d4459c82db16c92d7e542845119452cc60ca95c280af015cb80492194ce141449046418c82071a596ccff24ba) (ReplayFast.packedGroup 6 0x390c4cf43958eca0e52479cd5906d121e63dc84de9067028c0b389608dc329846d5428b85163d1a0e9c1d326051b669e3934e86670ccc56446ad883e106c68d469d91ee100a33dcf4b11e63f4233cce1b1275198e89190c905263f6a32ac0a300821a72329d1132252143c88d464b90da2e422ebcc2f08a2298a29ed31b12b514de2d98d3b0db10c665d48be717d22e6418c8bae89bf58843484409972a116452143f7959a114450f43a580e602ea1cac76b18a104e600c865a8243004400e83b28033019c0138017003216b4090865106861d9c32587610eae06742d680172bce1ab44e88ae6824300641f081210bfe04e21c5c25912c904e62d68e2a824300641f0802700c20f8c2d6823b046e005c77e86490bda1a1c34293e50b2a20a409c8271103604841b390da84e314dc4d34121802e04840cd8441147504e600b88290b2a4f945b985450ae2282c40d812121c6330c13641218ae215d44fa80fb1c6e132c3bd8835069a04e443c89948033009c11b8017003209c43b3864b067a194c5df8dc502424ecc4d14121802e04844a9825d20ad0d0675c8fcf20fa435c35d90d284e309c400c8b3e84e3009c82b8019046e34844d193b327b109769ec82d1299d04865838b4a8033009c11d830b002e193c328864904e20d0419d80190242269c82b895d071603ec36d412180c21024b568d6d1ad2282c0f2401984e2009c0d780610676192432780170032042c1ca89a6803319441388027002e0064185823704760d0419d825d0282087c40d838b02de03ec43281208717206c0d7838b023a14a4083810d074a09e46d48918874b2d1440d92d484bb09c401381af00c20cec11b801716e6415c12e810b072b04743a582d127b10976a67825d054706543a542718ca2009c11b801727ca0d34b8b96ad00c20194138930d27ba24ac98c427180ca018401385870ca24f941a686490c9e08ec11b801705460e541ef83a502160fdc1388e1f14750e962c39717002e0e942eb93dd147619bc70f439580ca5c5cb56858727ca0e544d38b071036330c5b842a3804e08dc32893e5069a5c5cb56806500c2161c00b905716f60e541ef83a504e2387c15143a586be09740f2818f030e06542c283090dc204721cac3e51aae32cc1388a7685f7206c86e42a3960e0e9a0f0c5230189062627f8a90804f019c17d8c670312009c17d8819002e16cc0f082a3162e1b341ca84bd19262ecc3318a9312ad0bee00b8027031216cc325874f0eb2078417d83630ca20e9436e8969095b19ec4d143a58312009c00b85b30c961d3c3ac81e105f619441b186ad10660f9217dc8890fce19e20f0c1890c96009c2d9801705f6005c01381890546019c0f042a38eb21d3c32585b31416269c3528d5083c30624b428651004e1d643a785b303c20a8c40d86dd1f9e4344352891d217e415c1458b408547009c0c487590e9e0784b428651043e0f1c246881b1f9e43446d386ad20ae2d04a6482a321a620647a442fb91121f9c2f897468313019c17d8189004e12b46bf80fb01fa0e92256c02700ca0bec0c4801719260e962d98017158a348432a8d99095a26646148e4127010bee0c480271afe009c0c485b305f6345c71542fb804e0624a5e8d990d9612342d98017074a08e4690859527b2187c3109711026a49d426f80fb0236046445d87970f120bea26fd4bd043e0f1c649933901c60eac6da43a583122b1c01342eb89223cba0c4c02703120bac2ff86da85d706243248027002e257436d418980ce005c0139405074a17b42ff86870d0a1efc2b88189032e508417543a5802e009c03094050c9216cc4ae94791ada35a48f28a0b103607948689057169e116426f90da8537031471140f789fe5612013c0270ca23142042c44508b22a6a013cc51280a03dc628802700ce0a6c03083a5002e0bac04282991446299a1d2c01705d622ec293823c85d70d840e8881b1be90a6e013801701f6324a042c5ed1c661a1c34289f50f7d009e633829b047202146289405002e324c013429b810a314407b80170c9e08f4324821f078e324c14c8e510aae299c1d285ed0d0e0f843428a091c121efc41493070a8a248434982ea804f155c013408598a2193c033806100ca501432480f7002e39442f683e10d0a1efc414829b0efa0264042429b8aae03fc01180d1034e491440d892117c10216032801701e6387c11e8693023604640308065002e03cc3a5877d100e2634042829b111636fc5b982ef1231009e0138c4521dd14de4c08a0a85ab03cc1f940f7802e0b5400c80f70c96194c3d9871c8a4f338c3bd40f78e3616b42f88ac51332543416a823d1922010429380f71bb1149e00b8e4713450e961d28c230a7230b21d2c5370a7a30ea16ac01705aa192c3298d6485ab149c00b801905aa31aca1f817b074931ae14c967507e10b56293801700321c6c3d085ad0be22b14432950d133208f416a93d129264d3c23682b9248a0fc2293c0170a4e006632786490031149e2938e4b0aad149eaa0854f1a422b1400b8c6b0e3616b43d485272d5e154a635c8e70e35319e2da806527511c763f3871d0be224fa61fd005228a0a148b34a23930e288c22c8376966b2cd45a18313166d2bae575831718cd1fae26187ea97c331148ca4b178d9a1d3c3ac8d508a5f30fc2974a218bea2c5a50dc3611435))) (q (q (ReplayFast.packedGroup 6 0xf3c26e83e107c60dcc2ff81030d0e1a1440d847512d234443b585750a8a4374265894b0b0214b223ac65d2a9e188c1d643cf86e606e42f680190bfe040c34386850b5a005c4e983e307c201849f282710216188c31283532eea1d2c0d787e527b2237c64383ac86e706e41f181b90032019403083e1280a17b42ff83c702061a1c34285ad002e08ec1b986230c4a191c1e7441b874e26cc16f8a3a879f27dc1e7810b083624ac643441b9a663f3c69f969d20f90f3e4e5881b07590dcea0286870d0a16b400b865d0b2a09c439d89690aea1514922881b21c63f3c24e90d28477188444941b982061a1c34285ad002e0f3c32481b90f1608ec2e487bf0e6215d498d8ca284771a1411d85510882061c995423b88ea040c1e786490372194471986870d0a16b400b823b06e61544220843b2db2065496d851b16c61ce439885eb126243b487290ef08361bda1b9ce33079e040c32481b908ea08ec328855102061a1c34285ad002e110421d8187032a01f45298b630a361ce43988423249231f42f586f721d908ee3248651043e040c34386850b5a005c11d8551088210ec0c3819500fa294c5b1851b0e62108c2f58ca118ee326464f86f706e6340a23ac103079e192471986870d0a16b400b8b61168234521e7c5ad079e197408181b90eaa1ba439786852e26005c2e285c90e521e2c39689691c661a1c32e8017159a24541f784f51b724c8469c84d517b62f521e7c1030d0e1a142d680170b06162c311879929ca1bbc591855083731a1c2d680170752156c31a860c820706e42ff810307870d741b08ae68373040c6df81970f2e1a140dc85eb07863454278946310ea0f3c1ea8d171b5d0f3e311826706c20d8c2af8dc32c1a36bca8c8aef083e343a1e1c19b088215420dcc1030d0e36fc133819706c20d8c34293712ece27bc6d99609079e06e2081cdbf032e066c30186010206542450783c310622984a838daa8207194400b85ef0f7e18043018dbf032e0d7c0cd83610f2e1a142a8844110ea040c6d783d51a2a014c2788475090211f441c854f0d5a31b21e1c50708ea30d208ac5c900ae04545b141038b9216b41cd93d5002255641e18475032a065c08192728adb4a4c150856d10992cde00b8e3695630f849d74aaf83d6359a198c03b2542245443e8564864b0c94198832b166d0c9655783251561310e1759740967b3dbc89b82911fed0cce3bb961c82b703cca2e402782b60d1c1998027247d0cce59e8347066622ec1a38b3d185f026c04c802512a10cce199816d26711b9e3c186e6985b00641224b3d82b6550c4bfc019247d0b3e1678b3c8e13026c9d4416788be2a3a0adc651068e0094384879b0ce21dcc337824502ce056c04d8099017625fa615cacd04fd30a604d809912a1307e3f496828c8316943204bf9802e005400e96c711a525562c1857b286a25525f9cd9717e5255e7c589571f1210547c14be99ec610447af45fd8eda2fa439587290bf92fce501817482572e645318bf3186e30e40958c0897e3482c9a787290ed92fa6b3f876c961f00c4a8e8b0e8bc753fca0e85e28f971f2cb3f408b81162f525f3c369054a28725f0c03d02392f6e246933d05712f3608c86a097830b1c4c3495b835e0474453895a977f0d440d8834a892b1c6c6e442eb892a12ac1754495a022125479449698f6a16bc3a786470d0a25a46fb43d78d060f5c1c74bb3a59252eca384ba9adf20e5a5c1d30324f92afe0e68267037a35e250ecabf08b228723e4cfc71b7a1f2413c480b8066202ca054b4fa1a622c47e74b45968a48aa5a5d25522ee463c24891948ee71e143b94b45968a57448f84b458852109c78d4b41821a2d8a594d33d2682035c08e4b178c0618040cc4b0f8062071a540c1bf0ce6086c10c82b30f1d10fe312866f087e573c9394453993a2a042298c94959b005400e80688177013405d4a2b970628aa358c7830d611c9e3938bc308ae2f322e6c5cd278d1c9e22a87268b9b1734913472788ba2f6a31ec8a50e42229428943178c7a338431c8cde862b1c9c18a831718411bf618f8bc08d4f13942e886a70df92b263be811c8c574e8447087130c55296e62b8a5a958f1e143c6876e958b16949e58dd48c8b191459441b7a1fa414c88690c9220e44547a991210b46185406081b69577439c87283cb21d92adeb9c871a932722fc4c98368953720541e14a939b3a3bd41ab42cf9a1a0b641678c4691073cfc83a849f20e509ae13588828c332a7411581ef03e2186234ad0eb21de439434a90e88d6b1ad45f88b9e93f327e480c4a77a1363fec112919a886b10d41c649bf8b6e5bba200c025137d0206040840094470b641678ba2921b15e448649b9858e2adc9ab8b9080ff01fc17e89b91a8d287e9bc8e1493eb36a44998ced079637020fdc1fb178513ae20888b086671e2461542c789d60b1a056c0ad20010b1e1998c4285870b0c16385d327b1274648d8eb107961f6a0dcc1b917f1267ea5790e0862f2eb418b8aba862b0c5461049958ce61dec08e42438c2e090a363c6c7164908ae78f822b161e3c7a4c0c5b72a15037e0ca80df0b7d1f66105823e8d7b1f64b41437b8d7a0dea1bfc37f2b76122a35ec6bd14cd17a62f48c1e92cb251ca12495b820e33724abc42708223e5a49dc9c51c8924ae1c2883311bd24668438fde91ef) (ReplayFast.packedGroup 6 0xde60f4821f00ce0f3c1fa8cff06f10fd613381cd03ee017c00b80670f36066c3cb83f52db2110442f849c87eb36fc3cb83f4893b4c6c68a43f5a922509458b923e879f13244df4379891a132470c4357a78e50249e84329aa72087218ecfdd1d8e08c4893430f91ee121a17fd42d02510ad66cb89fb02e50a5614a84b10956447214acf5309463d520e4c1af002e385a0dbcb6d036e0722109c1af002e05dc0bd8075025a00ec67e41c998262e7c1878c0a836f1cec652831d0652300a0cbc067032e005c0d7811d00ca041ca7493c1167e06dc68b8e20836f355c82b4197835e019c04d8017141206dc08e819707c201943398d870392084c0948dff0ed20d2a109c1070212005c49389a283930f8438985fb002e009c00c8099048218b410280830e3a10f431541b794120f844f984410193254c619409b835e0bfc08e837905fe026c083810d032a03240d793c102621e844f981b7066e0cfc0e4830904262c2a13ac06708b5084e4a98d151c6624d413a84410bad072617f80c90f4206dc19b89f3035e4f041bc84dd0136041c0868195002e1bfca1682f10392004c0168065007e018c10987b900ae17ac2fa8675079e1bac4ad873513523bd41ab82cf1285084e305825f0431072617f80c90f4206dc178809b285a0cfc4f98379021a34541718141002e1bfc33980830426288471988dd042a4b347e08d9d1dea0d5c55594a7129e341414a8d6b121106de04d8129285a524a064c37905fe06bc08e809b021a34549e084dd020e0654389925f0b5e04c41af80170dfe2d3462b80c92dfe527c6428d610dbe544c3998def285a0ad424e81e900c618046ce86730cae01ac04181b709aa35241fa8d4b0d020bac2d281c90ff620b471a90c309563d1a26ac4d513ea30e42308a6289ab2f1c60c8c79189a0b344a142b5821a34540ca80170bfe019433982b5010629ec33e449d82462454338821881930de40988017019217ac2f8923e819316bc1af80c90e650de60d782ff27820d7c08e94e90e364c7c0ca8379013650b424e87b925f215c437684d50da6266434544d58252239434444cf83d607c444142eb85d60a741428f5f09223d9204dc1af002e0cecbb2935d013619ca24ec1af05fe4f0438d931f023a06541bc942d02522034178833f1bfe0434a74813106be133c032803f00c6127412f937926924424a4f88870a924384a578a1f146d12764678ef50939133e17f81af023a4f0438d931f032a0de4a168dff02522034178833f02620d7c00b8673056a5c1c0418ef5118a12764eb905714562cec87090cd050a3f821bcc13106f111a62618f7e888b2f4c22c8445149d0dae037950085ff03ec07c80f302620d7c0d7801705fe11e400d849d0aba2f342df807324920cec1b5971127021bc4139818b156e4be438d85b31f8e089a1b5c35f0262157417f81af01e603e423c807324920cec5ab80170b7e24f400d8bcd093a508c07d84cf0aa6544c51684690f420dac39b862a88d30d7c00b84691ce616142c5857d0d4a1aa415c89f3145e260c77a87c917a9133e38d931f263211a224ec1af06be04c4079847905fe01dc03d879e88f3005c28542ff82de11e417f430180f602ea176c13105da0c0223cc0f901e604c41af81af002e5c444458059056616fc4c6818b263e524a17fc16f01f603e407981af002e11e42df85130ce6296c0b7835f10c609f417689f30b0a15f4354808305fd11e600b816f06be2c4c52d886304fa0bb44f985850afa1aa417fc3e905fd0fae431890485ff4b2417f953e879f1ee46fd89ec87534de49e143858876095421e4379969a0c221acc62311e90d561ac835517450c460e095370106271a177c29914cd0b9e34b83ea84771eb416f9544822b318408a8ad9061a2b2a08ac3110646301a06fc1950076258202bc1b902061a1c34285ad002e08ec324873f0aea36340dc837300ae040c34286870372005c11d873f0aea19242f786030b5a3454031805f2eea04dc6ed849c80af1a1408186870372005c11d873f0a8a15d432486510bde180c02b851d022a127417383f91a2a018c2208e1f0ce6037c0ad80f50aad0b9e1b981b8822b08ec32486850d0e040c0dc80170e7e15d42d68d8c80af040c34286870372005c11d873f0aea192430185ad022a06e42f786030d0a015a11dc1b90bde180c34282ef0476015e02b8270847706e41778603047609c6bba85508477040c00b85ad037217bc11d83a914d61a1c342869b05de09c430086030d4e38cca4892732de60b9c0c38379079e2f8c15c95ed070a5d2c22f8c96879f06e430081030d0e1a144ef84ca86f3005c3a4953e822b29ac08a84ec85df06e42f7860302061a1c34285ad002e188c1779333119e1d8c4dd93791ae50bbe2d681b90c06040c3428687002e17bc31185950aea15c41e7823b0cba26ec24e84792382028c1778b1713920ae465e8bd485df16b4311865d02061a143438017037217bc2ca85750c0608ec4dd849d2382028c2b882710c021dac28e84e105de50141bc8c2106d225348b2449d994611d6606956c879f188c965839b27aa197400984cf0a8e100a138c271002e1a140dc85ef1436180c08185ad0476197469d83a90c461bec59183738c061542138c1b90bde1a1c34285ad002e192413841b9802e16b40dc80190bda08ec9f2806500c2)) (q (ReplayFast.packedGroup 6 0x173c87284c908d200fc14d891324ee0c1a2e7c06d091a005c3b883d91e965324293908887a70b84b87809b058e4e042db86d30b5e434487890e51fa2144c87687711e960e8e01e8ad0811f4e041399711002e0e8c2e7808f0c3e16cc2ca43a387464c7c2b187b90cb50e8e9c0827305c25c4400b85cb0b5a16544cc9407031e0f4c0c542e18de20b84ba391af0f110b866c393810f221a941d1834b069209fc236876905c10e8e37887910e265c442e593810d4a005c2d785950216026c4e783a306a6158c27d81f52be51e46378892d0e321ecc3c4c35301360d2a170c1af17f109ae170803504d51dc61ec973e8dfb29f450e8c490df91d8e8798ebb085643923aac78b13791d2631280190cb91d0600c84f08e67004c399473f8346069453a473980da2254066473580da06bc4ac47338046348a398c06d00c6033238ece3110fd1c569d286e180ae4b0230dc10b0e950a6e45f82a5053514ae5cc853b0a5628748e08b9a8bc719bc1bc45df8f6a4a022d3c88b0d59166e1f68019118514fe7f18d7d225911865a8923e88531a344d144138e3635ba1c2c06d12c10d8e0d7881c86c301b42d780570eca5924b1b8621075636621afcd3115a10d769e188cf07090cae2d184111a9a22ba18fc2251bd10b9e036853e8563177c11d42a1806216942f142698ed6500a047c7a9012d022e047808b1439099e8d591cb10f6400a119d71b257e09120e3c5a50b3e44aa08acfe11fae102c67740e383d22dec82b40958c064e3a037c0192b0d01b66d3806f1b8e38cc036406f86be0d840378da32a0a01bc6d18ded1a4a543c6dd8dcf0b361c0c15082e7115a1ffc1748d4480df099c15881ef0bb207341b08d4503ee0a14599406d9b5e01b42d38d0f04ce35140f68039106233d43fe884f0c3501b603684130b4e343a036c06d038e36bc1af83631b56362ca9a8db700de4fdca7882171b96343c30985a304660d7c1ae8b731a8a2c3c562832b063d01be1b1835f2a6a36dc6d7821f2672038c687803300de04540a080950fa61ff46d78b7304d104566d5835f06ba0452036d33903f2071c6d7835d01c62dcc3708d451a1e145403687fd0fa6502c0a08714883f017c031802a8827107c6d741c7838e4ce2134c5151a89071e6e380e31a1e071c6e5805704d236bc21484131b8636dc3b588e684d32dcc07188311a8a36bc66887d0838f36bc6a285ab16e6038c68780331062071c3fc889b06be0d8c1ae842b04d2362ca9a8db7161e538471c42698b5600cc0e3887b08561fe444d846104d11a662ce94448c37167430d45a781c64ce2259c0c101cd11862158461256112be34c85a6893713fc3d540e9895e03a4259849b24311c561af81151b551bce3de83788dd3015c078463d954618f232ad0d11a663f44491829d15da3d2a2c9c3610df610da25bc97b00d10e7e25b839e8487169412144a38796128a274c05712b90cce0df83328767038c32a401f803e0eca1e1c593078506160c284e88373180c0dc415b820e056a356c1e50b0a06f42bc8e4d03bd1aa60d68c248d4f1ebc59146898b5e37ba343c21f1bbd19f64b68c3c8b8b16b42e246758076249a1c7c5a3071d19961af8bf6876700441d9428d86160a3232bc0e3157918d60718a1085a3162416843c38b0a0f0a315c7b5164d13a60ca84e88be3012c60245e9804a241a2c7c5af0cc915d600c80a28aa717a460745478da25aa21bcc3790d21151660b845114b9150e52e8459182914fe44a82188a5b00940d78ad68a3b03ec4a8426fad06005c3da876d0d9a20aa0dac85104de1ffc7e690cd036a3ada25fc1cf04ca4122192c045097e4e8a0a4c32516b62d0c1918ab4828b052472a8ee1028a3dd20cdc0670a3a06e46bb87b30b5a57946bb92d70a5a066c93985531b7e2dcc5b5452dacf218842c785ad2bca35dc96b88f9071a1bbc68a8e288a3b0064328923e8a27434487881f11fa113d60d788d289e316d470944eb8d1a006450e44e1891a357226ac24519920902262d6d9285512be07484a089471364654449d850a433a219c1f7086629ba24bc0670f6a015c348848f8cde1542213c17b17cd103e3da83f580ae1a421e1c6f313590e66526845f17850d3e50e853f25c90b9622f963e853705ec50e428f884e2e020e8c1d1091e43f20e8c497094644520c8c16d0ee9040e45d80e39b7e040c0718d4503a20d3c7358daf05ca5b7c53f8dcf16e6372c6db84a909d5038e1728dcf01c6040c0c88dae81c735141728dcf010e040c3f78da303a205b40818daf00720d7c1ae8b731b5639d43fd888d11fe1cec07141d1810e040c3f78daf05ca2dcc6a280391b9e368c6e184af052639d434c88610ff6150c207888d1b9636dc47f93bd0e8236aa0c8c4a91b7d040e5b9810305ca0d740c88dcf0f220d7c3c4836102da05ac3b88dab28ce2cd41478da28207040c3cd929f2db2268a0c8c06707da0b9402083990f221e6c3c481910f2e0d7425f84c50eda148c07d81d112520a6a081c10307ea040c172878906c21e5c1ae871515cd0de602b868e8207040c3cd87890d1d0b966d3837905ca0d841ae94eb10350de61bc804105ca2ac43cd819b16e6110448085ff16cd0de61e182e586f253c41b0886304ce0d7c24e8da71b16368c6d582e5056229845d0449da9e206441ae816b0b850fd613381cd03ed) (ReplayFast.packedGroup 6 0xfc414c864a87e35a1c013801706c630d4a1c897d1f820a64394872b0f960fc223bc1af0c79111e82b8b3e8873042c39a43fd879e1f3ca77419182d606421facbb7059a2e921e2c347067e268ca2d93f7070e23e43b3895308da05ac2c08de116f10ca63c283c307e9079e0c7825103ce0ca499f949e81030fd4311801909e2281c1fe83e5010210e41f2805328f6005c03281370d7e11da040c01909e2188c50383e500a6350400b80811c060f14227850b03660d4a1fec623003213c45038d41002e0f941fe844702de05a42a7806512a204741fc8b18888f155c1fec62300321c5c69d84f1140e0f9422383fc88ef4fcc1a944478c461524223956d07621a721fec6230032281c1fa93f300320d4a1fac6230cde0ff41fa8519091e1d04342866d0cde1e4c29e43f5891e0fd400b866d0f1a188c33783fd0102148cb7292e30d261a1400c84f1084611dc0148919074e1c0c5ba962488ef2c1c5ee43f58cde188c0408685002e19b43c683fd0a465b9404b43c38c46005c326876b0ece0fd4337866d0d0a1cf41fe961301024b8c23b95dd07864b64009801b09be4ea421188db27525be469e8c968e2f16cc6f945dd8bba1c5c657480b8c8e13a22adc49121d5057e2d7855b0b29016e02d801d0082054c0af800286bf2bb43528ad106be0cfc04d86da8f771d9409c439187b216741c84467802e1f9a215c1e9035e415c00b87bb085600ec0ac8ab10a62013c45680230cea268c9f285ff083510ae82b8893002e0504215846711ae07ac6758fe11d16168c91f89a31bca0f8445680b300d610f46a9880a91af10ac82b81e911ad119e7d8842b0f76415c0f490591d4608c446b8387247e268c19d824107c2119a46bd3e5128e47ec5a496ad0bea1ee42a889030d1d10ae44988d719d641642158ea291af07ac7f08e8b08563f4a3ddc8930f7622ee45d8cd928f623623ddc1e90f7652f464347bbae221eec45d966f119722fc461d42d211122ee1228103185d22b603280610efa2542449ce3320ad18662469439112a186445680f301f2547cad7816f10322b1c00b83df112522be07c80f318ae508c727807b150122b62469513007e5b4c24a48abad064aea44ac619091a06bc00b9439007e0f7c71980612752234cb6985b501e6364c449ce1f13c2268a30cc48d035e005c2a796d700c2019c0328e33100e4ea446986bf0af216d407983ed0b7e1d1c03d84450c3228ea443c55d28550c4e6258c1118120c4c61d4883853a21fe01a928903951bae00b82b3040a1baa1b1c1af00c201941c283628393500409781c885d7352462182eb050a247c7b34875802e03e408c8734809b06bc00b8195009a02cc564484f802e018c02f87348dd719cc0cf412382461bac5ac444f821a06bc5f08734856306a4158436586ca599c193844e8e430164390479d987233ec67c44a18d6e468223cc7b50fc9069685f90db21b2437c86a879d209503a623c80e92cd23d6a0d1ca1d034a068c524447981d212847ad84991f350be641682f883df07bc0f581f120f107be82081ef1f7101b60368478906701b449e483180da389a416c06d1129037e03680de903b01b44b4433180da0cc231ec06d0c7920560368a9a886b01b421a407f80da01fa406c06d10651fee0368c8c86ff01b41bf452780da149a3fcc06d14a51fce0368c008fe301b460e47ef80da26223f2c06d18b918ae036862a8fa701b44bb400380da000a0c2c06d03091eae03689aa8d1301b434447a980da276a3cfc06d1a8d163e036858e8c5b01b4316479b80da37423ccc06d1ac5189e03686268f2f01b46bd469b80da1a6a3cac06d13211e460368c30819b01b4066478780da27623b1c06d13b91c8603689ca8e3f01b44eb470b80da25ba02cc06d00b11b4e03688148d8b01b43f946c380da1fc235fc06d0f3d182e03687988b9f01b43ca45c580da1e1a2e0c06d0e4115c6036871e8adf01b4385456580da1b122b0c06d0d7d157603685c08ab701b42b8454180da15ba298c06d0ac9147603685608a1701b4936446980da157221bc06d0ab5036e03680da87db01b4285404f80da013a1f4c06d086d0f4e03683e8875701b41d5438d80da0e320cfc06d033d0c1e0368017257610dc57f42e180320fb2157c06d037e235a139c9a50a6214ec2a08cf684d701b466280231369089e0368895043903665e38bc91ba62f2a047c0d926dd008601086f12e8e01b400b802109f60b84b8886f10b96023c30087e9086e1714569408fae22005c01084fb0f660b849c083072e22172c3d99381002e09cc39785630f522b4c0fa860a804301b4170971127021bc400b808f1fe200843529599002a008c13585cb11c216bc38985950a3a1e64316862729ae062c68a830724762a34b56822684d700849c0808f05c25c3c0db8aed1e960abc37f90d121e23f44289865504d50086010871a860f01b40fa8acd04fe1b145bd812280430b84b87808f036e4e0495b8ff10dfe34cc87690f51fa243ac2d484930d2e1b0c455884f1c6634548728abb00720082047c2e12e1e5c4404d82c7011e0c1c38d818b1c6634cc46590ed21ea4394a3f84a9117e1d8c63f4307a70209ccb88801707a60c1c2348777031511a603685cb13620eaa183c3d32e2201449c082730dbe023c170970f01360b1c00b931f21a243c47e8851321da)))) (q (q (q (ReplayFast.packedGroup 6 0x1a94a16828082c301ec3b4854d035e009c1a28c57021e0584a1a82b521122e3c4a6964e82c301ec3b480270a9a1d6c3a88127021e005c3f182ff211257aa093c3ab0fc9043e33d80af851a0a2c79040938076009ca46844b00f61d443ad8769211210cc033939b0e4d01fe33884ac80f7009c04980af00fe01ec033914680f701ec04980af02de34ca03dc093015e05b40b7807b024e05842c5810f0812085c1b4410f8b1602bc049816300f6043a0b0c16d02de11b4a118d9f02c222fc77a8b9482c3508c31288ae824f102447988be821f508c08c82e6815f02bc033807e815f02bc91f40db973a032622b8b94815f01fc049854d015e025424a40af92a63f04611845914c5024e03f80170126032405784948193024c4a9827500fd024e06480930eea20c40aa8017024e11a2049c093021e036a093c0b30ef9036e0498c508193268c049c01700fe02bc3da816500f60d1407d80f30126364c10083290cde1934b7b81bb290e4c8446d806703f502be02b880081271ed41bc407b80fe049c049807b015e044c07980f916a20acc0ea8874815f024cb5c807a812706bc093807f068e018c10094410e3901ee064812700fe005c03d8d930126096c92981d50545024e00b807f024e032403d81610eea06bc999948703262fcc2c1857b0b16024c03388a70c0e122c0fb925901b5024e03f8017024e032403d877502c24ccc0c98113035e2fcc1088093140206441a280af113a05ca0c8c01700862542064c1af024e005c0989423067e08340b28177247a1df203dc07b0322049c10080c90327055407980f9056611a2064c07b276603220c8c1af024e01fc00b899b24a607540c781950d4205d4031838480f706bc09386252a9201eca4d8a0308d205d20b9c1930afd024e0d7812700fe005c08593f90126512c37a86f9105a4d8c0b28885194d05963978b1482c31ecc2fe4127824e1ed438a41279c1e152c6cf93b30ccd044e6ff81af02ea063c427410f878a23aa074c0f90e6902d65c581730042288c59082cd163901fe01380e9021e049c03f816f022602d400b80f301f203ec2df88651c064c845e941278226043c0ca8187016a03a4013807f068a4924699854b2b5e05cc5ca87f91f4d044e1f8810f816a009c03f83450226508c0878b8b02e603ec3d9802111e2288ca3382cf165613dc331410f868a009c87180b500fe06bc07980f901f6436c43a856f003620c40288201024e43740878809094a1912089c07f022604c4234411381d21894013807f13f611a205ac07f016a055423480b5067e01fc074816b004e01ec01480f3022501ee03d8ca6822702d419f811300fe03a43b087ef0eae05540b78161068a03e407d82b30f564da4167881b11e21ea443282b8816b03a4013807f02d205940ca83b3002e0da4312807b2b9e02d43be416982a604c44c9416588d201fa089c02700fe044c1008b550a9a058c1b482550add044e074802700fe0d1419f816b02c205540b2819f0216005c0b48029194e044c9fb41698f0a1e4c38c881a82cb01fc0aa816102d61e343c2879301d2009c00b8345032a09540ae80290592206c07980f91b2216fc1c5415d84ae1eaa074c07f0322009c07488bf158e1b9c0ae838d0e521cbc2369245081105763da838681d301fc0c88027068a1cec0a0833f02de03a40ae87b317163f3c87190e121ba3ae401885a9085a0a8483e933321ae0dac93c415d81d201fc0b78d9326c60cfc0138017068a1fbc3b6815d171605cc9ef8d91183e1fdc5118f3882bb009c03f8191067e05bc0748d930fde1db4396815527922fc486e85810a55044e00d8bcc81d301fc0b7936302aa058419f8191004e005c1a28fc7128625ac40d810b1116044c05a86a080ff009c1a2807f067e03a424a847702ba4d8c0b487b50f663a4448e821502ca365c242416988ee057401380e900fe1db40b4802700fe03a424a847702ba1db417c872b0e524d8c4a9833f002e0d140b28d97090a1fdc22d448584c628243cf42f9802e1af419881699bfe3f1c0d782f882bb11dc013849501d2254c03f833f068a05a40b8854d02ba3f1c4a78d0512864ccc4758485271e3bd46c28d06890b17fc40d8a09111511de24a807f0ec21d5c2d6843708ee18240cb964c88ef015c24a443f8b62542a1f8c027035e037a131c04727be206a10acfc7035e2fca074c3f104c601fc19f80e9256e0852074c07f004e47049ac80e902e21862131c345004e01fc19f82631772153471f821507e1098e01383f100fe0c2ca44883b105e10fc10a833f175e0c2c13192b725a247045f2443f80fe0fc419f854d1c7e08521f8c027081105ce5c88b1b17160b4c0108b8c80ff01fc0138299081101fe1f8802700fe0d140d7843f02e65b1c2a5854d0ebe50fc225881b059e23c4242444b821600ec40643f1804e01fc0d783f1087f22941b493990c4a20b410d43f1853223ac03f81730a9a50fc2a592db004e0a648718f4921a6292c25a843f0bad05ce01388ef002e25e49a8803b0e6901fe0d78ac708ee14645519253114a1dd429486e7004e005c1a28173273220b403f821b0b0615ec1e988bf08962e2c1f8864a8a3311dc56380272d6d11de01384770532230c2044477804e0d14373968708ee2a3428c8b8b053236445ca9513117514661a280270eea14a423b8a8d114a) (ReplayFast.packedGroup 6 0x59dc9e3415b8d4a1d743a98e430da61bec0c881c10daa1ebca3140a5943a2edc5ec8b9517aa0fd40524159929a28745db8bd9172a02945ea412f9c221912096c12f0d4a04b413d8159032216dc3ae87530ac61b740e0827f003a008c00a815b1a5e061c4ca415b87be5d7a097c12f134505662db86a5025a09fc00a81c1073609ec06a80671b0504be35285b703821cf43ae868e825b1a943ae85b7067a0bc407581c11f8e2d4c1c341078c0a53e2075c02701d60cf405140eb8d4a009cb0b40c1880618ea03dc0170e79009e03d80270ea6041a013c0c10a9a009c16240db9f8e141a013c07b01b603ac0d780c101f6041c0c8875d02c20d1436886cd091a009c00b815900761f74085810d285a19cc1e489e728f61c8440d825b034a110ca43837e820f030407d81af0a9a06ea075c0c10a9a05a403d86d504de1b4436681af02c2009c00b83450f0a567c3d387af2bf209ac3c9951b20ae098c36340db818215340b4816100f603ac21b80db25be1e4c18340eb80f6030436880fb0a9a05843da875d0426183a06dc07b018205a40b08437071a251c96f40c1820e009c03d80c101b6508cb63959881b7041c0b281af004e01ec03b80db286a365c098833f02ee5b1c225961e81b701ec35280270f661b3c010809b06661b0a060c107004e01ec00b8c57025a03046cb85830af618a41e994348183315c0b2816902c2009c1a280c1021e42245c780b52c9d030609680db07d21ed40838165035e05a40b0807b002e0d140a0875302b20644338866d0f5622248fd82631036438485f8fcf1e9236a42d280c110fd036e075810702ca05a4013807b01b605c44f1812f052a33b2097c409052a2a0a06dc10f2112036a096c16502d201ec3c1878b0f26049c345812d021e23aa096c78302d201ec3c58793024e1a2c62b810702ca0584013812d1b2e50d40cb8330825b1e4c3c5810702d201ec00b812d0b6e4eac318817c825b041c0b8807b0d3e03ac0b281af004e38440c2888681d7315c083812d01d601ec3518027002e4ccc6cb94870b0615ec314943509061bbc1e940eb82ca05a40b08027068a03ac1678da9008e2e62075c16501d504b6013834518ae495c083816502d2058403d91c102b604b4167802127be4da437c94350f2600ec9ec8d971c0d04b686890d91b5205c45cc8c3721ba011c287933321ad041e0b281af02d20584013807b068a041c0b6878f033e04b4097959902ea06441258fc7016a36a40138169035e01ec0b2810702da067c097812d0f1e56640ba819104963f1c3b481332e6e2e6444a8e1082eb05a40138174825f01ec0b28107035e05b43c78169004e1a7c3cf812f02eb22fc0878408825f06bc03d869f02ca041c0b6878f0f3e05841a280270f0605a43c58793024e067c09681332e6e04bc0a08769032600440e38fc702e9071e3c9878b0f062fcc72987972869064e03d879302ca041c0d7816d033e04bc096878f02d2009c0c98fc7101217020c9c07b0ed206bc34f8165020e05b43c7879f02c20d14013878302d21e2c3c98127033e04b40999737028205d605a81751b5214aa0bacf551fba445c86581c70522064a0b6c18f15461da40ba416582d201ec00b80f301f204640b287690fe253dc45f85bf004e11120b2c027023203e407981af02d201ec1a2814102da0d7c62b81fb04021dcc9248179026604bc90581652936394c2c18abf2869059645f873b02ca14ac5d890f31fa23aec83f842d0541080662b80e102d20584013807b0d66005c1a2830b0eba1d4c0c8815502ba1984125819f04b20b2c7e385bf016a08041068b9117122eb425f8ba2841b4b4c41d880f041a290c5c28b97049e2e32106d2d3107e2084156820d04ca2e1c6858a46841b2e9c2288a44840302d458d8b21163a2c7c969881f1b4107ee07c807b02c2046407981af02d2005c3c1878b0f26507c093868b02aa067c15985bf0f56075682b8b6682d306bc03d87670eca05a40ddd351023905a60b4802702320eca0b4c1af00f61d9c3b28161004e0d140bd8179266a03ec099812f02d22bb465380b52c9e43748688bb1171d064e061887e82cb3f7488b9127210a43bc12190ca82c3058403d807f0eca1d9c9289249109d058603d807f0ece1d940d7816101e6054c0b241918eba1d4c1c641139f8e05ac844410994e205aca534107914a1da46ff409393fe3844632407f8226024c0ac807b0ea61d7401381af002e01fc1c681070f36222c084807700f2382c31884330b8e057a084c1090e6105ce0b98a171fa505ce01c80351e9901fe089802700fe041e0398063014101fe089809302b201ec3a9875d035e1e6c083810900fe142c44580170866019c68a86750aa1024e089809302db054c07981af02cb01b408c855c8127024c0b0c97926a2213a089c09302c2044a0b1c1af105a2a020b0c0f9012601ec07d835f18ae06bc01381610eba1d4c0aa81631f8e05940938119049505960fb925908d1058e0b0807b0ea61d7407d802702c61e4c09389e100ce1c9a0b1c16102aa01ec07c809301f60d7c07981af004e005c1a293df00ce0ff436288330e1a521c5ca8bd507ea482c5a5416181f2024c02f852c812701ec3b48093117e058401380f901e615340d780170ade16fc2224161812601ec3b488a51546213a049c02716aa112c03d809302c2)) (q (ReplayFast.packedGroup 6 0x7d404a85f90c02180c02b85ef03d2005ca8b80d522423f6c82990db220e032c30a910d1066017c01e894510be432488a828510050356300860300ae005c58b811900be046c293877b0aba090406d40cb8cfe44847ed805b21b6363c14f8285052e448c86490ed0183024c6b44013812a17e4301805703d2005c33f801322423f6c2d2805b0182363c32188a10ffe436c28a829f21fa0f3c89140c18c26185430b910d2106020c01e88d1054e014c42f405b8182529a009c60300b6059406580130036008caac80b3021a05d424686030bf24b2c0fa80950c02015c0f480170206149c06a89eb01b905d600b80e901fd032e02b80cb128e4c6a0b6c11b0e71032e0b280170196014c3be40cb8c0605940b680d3002e032c42f416d802e1dec1dd855082cb043402b894709e5032e00880fe80b7015c00b80cb008201e402d89472959016e0658079002e010432f805700b60eec4a38f1d0055016e06580170bde180c1e0805b09a5032e0fa85f90c02180c02b85ef002e032c5c18d5302ca090461a850102da006c1fd955882db005c02f877a82cb17e42f7801701064d543178e0508fa100a065c5f9002e032c317882881970254300860300ae07a400b8fc7048230d424680fb021a54bc28b832508e612ec70e88011585025604a80571c66336204ac603012a180400b81030076032c0b281af12a2229c04c850682cb180c2fc928300ae03bea7e88d8812b17e43018057012a4a0c4e140958bf2180c02b81e922423b147ed8d01083210b40188dd525960254886911d0fea1ff47a9848d073e130c43387df222a03bc89141618ed208ca0adcf49050a3d1a0acd12f044a422a0a3c027014503be154869708e20adc077850d10d504be00b834b0eaa39ca096c41714c9042622f8a58820f335c2b840eb853a3622065ce3303ea180c02b81e90cfe087c07589431f8e341468388bf16ca032c7198ef5095623f47458fd71fc2231c42388532a6610bca4881071faa05041e58856820f231c42887e10f8a3f64002828711823f32075c21f1c6617e402b85ef002e00eca3d80a311de5b1ca4680a113fe201c8448073296e1c2c2928d75162d0396719805703d2039410f8047285a250a072cdb1169d03769f2810323f63f1c120874481ab250c5a740cb8c763b147ed91210f8e4432060c21f021251544ff40bb85ca1512053c4790db502963d780ba81270154368848d014a1da43b380eb025a0584b1682e305e20ce46de806717164cea02ac05503821da43ae876712aa035406080a5004e024c075870d014e54145d987c906720562053c3a30f2647ec15e8067023a569c0d98fc706922e2c1718db12675024e3b386a500aa53e43ae8191004e07043b48955121a035406080a5078e54c43a983a301d6029c04994852a0a09f496484350f924d241788339004613bc1d88b8b20ae0ffc62740938df60b0415f8487023a415c45483672b8e024a053c0670149015606a80c1014a1da43ae87670ea61a940e080270d9e029c06e85630322218ca82827d25922ecc3f382f10672008c00e863101d636f402a80cb086501562b180550f2e04ba06ec75d0d9e1d4c3b480a50182035401380a70f265d1a053c6a5038210dc1d582af020e17fc3d78777014e03740c583e1074638441d680211b0e0b3a06ac76702590306352833d04fe0354011876904f62bb43ae87670ea6070406085630322255415f80eb09aa22a408e40c18d4a0cf413f80d5004609ec3b3879301d6090412982c8814b1d743b3875301821b3c052856301b20394075824081cb029401080c081bb037495b830f0b9a122206cc6a505e254f40118332814b030436787690ea61d9c2a386a504fa00541ce9505067a1d7400e92c9290a570c40a833905e22ecc431802701d6029402580d90fb6274448d84a313162a140d08af281b32f1c22f8a50814b2d1475880a481831da43b386a5018254145d9833f067a0ce406c80e50dba16dc0758b45294e0562072c0c10ed21d9c07240d981821a943b4876701b21b74072c12d1c0103660609505067a1a9413e802305e21da45d992c910c61d9c2bd85af0daa16dc075804b186a1f6c115840307b2232464b40c18d4a54c43b4876702b605940c882c1057e05b42d786d50b6e121c93d80c1004e03acbb183a30332121c86d8147294e28745e38b9301ca03620a3c99d1e060f347c8829d028e2b3c5848a1c81831a94a98876902b605b436a848724f616dc2d7857b0b2e1d743b38753043e0d1c19e8aed04fe02fc011801d102a03ac56681e90332436c060817502ee262c4db85f082ef47bc3e8903682eb267478183cd1f22051c441416d8ece04b43b387690d4a1b74b1682f105c60584246815b01d636f42838cda82cb056c3b4875d0ece1d4c35281c101d604b40b2816d0e7a158436e87af02c258b42a08dbd22122f120b6c767025a03ac3b486d502da1a9461541658ece04b4075802702b61a94a9887690eba1d4c0b285af0daa121c93d816d15da09fc011801d01aa4f4c40a88c902ea0d0c88481fe82eb4abc1a4416d867a0bc417184871b7a13e488e81d119b505960f48767025a03ac0ad87690eba1d4c35281c10e7a158436e87af091a15040b0962d067236f4884870d179e2d3a0b0c33d15da209a0adc6fb0322390c94592b70ed21a9406e815b0912) (ReplayFast.packedGroup 6 0x1a3409bc1372b0d09ce868870721e104de1358273097a3694012803f07be0064111813721da0f8cb8b820509da55b487490e721de37348754273804a00fc13583df0032088c09b90ed07c609cc71683a684e7317c11141378cde04da111c3df044504dea1997751c3e13c43118475026e11ec4f4426b84d6219413581032872544ca6c85b70e36261c1ef8273043e2a341ae83a684e7544ca6c85b70e36261c921868d048a2fba137c4f718b509aea89803f2da609964c3871b05dd05c62d7817084c72fb4560425b804a04a401d895084b318dc50440558d4a015436f414f829e599a12bc5c902e109363eb8813049909569398b310d4d094e2469675269e0ae20fdc74f03f509461e58cb126ce3462127c3d910d2510c1c8424b90661dea124c06100ca244a121c0170c6e5bc2046c07d011a287211dc2c718d108ae3c1878b0f26524c2b240a5802e1ddc0524223840e268a10bc051122200549eb42158b0615ec0b84213848a0a6a108c4251d9108360bd80c50445081e00c83592cc610ea102c68d0b0e147c291818f260e2612101d50b0af2545a0edc4551911053e1b2831a828b053c0a241b5853e12720d3c2991782299a0bac395027105c630680130c0d05964168e0681630b8c0b98dbd1a0e34144a781b50725005600982010dc21e0c3de801501620434279949107c2357c0ba81708163004c00a8e3300ae19c433f8d1527862d8405890d31f9e438465f85ab234e212c44d831f20fa05944a1844482cb25ec00b8a052b2e382c45640b18ce2004c00a897b0dc21ed43de878300ae005c10685cb28761d2c1a980b1117e565c84440b18026005437087bd0169005637087b50f7a1e0c02b80130ce2005c00a820d0b9602c40ed93df0c36059450493b527b60814103973b034d005600a80b180261b846af80b10f6a1ef43c182010ce2005c4bd84dd2922097c9628733284a065450482030a4e217c490874b02ca1b6c358834d0ef1005610f80b10dc21e0c02b867103b64f7c8fd85cb1c66059450493b5040a081c0d3801500760914a9e90d307aa21ba0d3c67103b6004c00b84b7034e320a0b2c03d02c902c686d86e10f6a1ef43c18057002619c400b897b041a1374058861b06a629c405a420d84022ffa058c67112f61b843c1801709ba4f7c30d820d016228243bd83a2841b19c44bd801709ba186c37087b50f7a015c9ed834d0465080610080570cd1080633880f083ff051c32d41fb8eb20e320f1d5dd1419071e17a960f0e41043e14c9505021d06ee388862702bd05160a2807c83530ecc1b441a58de629d2088c0190203004c346407d834a071c0dd8111156601f457e86e5144e06a457282b115e206ac11d85d909d606940e381bb02222acc03e8afd0dca289c0d48ae505622bc4080845115f250cc33792d3107e21c4436852929461acc0d5823b043e078c44c83a109c6119424c8afb07be132a0f1c5d920ae1a34348976103c506ee03e8afd09fe071a088c1a502222b9408081c700fa2bf437286a909fe22dc3d692d3107e22cc38785d90d6621b42948acb10862c1424b88aa8203040457281c702222acc16e8aca820306ec0e3407d820206a403e41df8e6e4c7a0e3c1a508922be45138b03038e117c57841c78cde1ba42b34111a7ca019c578845d160101f65728a27002e0434032806700fa2acc2288af925c2513c1d88b030f26092457d81111c3d06a651393e508c62c0203ec067156601f416f8b030c22069203eca270352019400b810d08a22be4970944f07621ec458186e30f2654bc1b7883f1166118c2af81c71c3e10ec580870f00fa11fc85585d9297d071e513810d08a24f1457c41bb85b62b2a0d2cb0108c6289a0d0d10324de43e2063c183018d064e4a391fa8323130c2db83970fd61d9400c8d3a82f3365428284f719a9054682e81ed227903a624390bd2591033606680db269216142e9857909ba2adc4868494819b06cc06680e906ea1edc2ab40e982de52f2066c051007a01a408c81b3002e0334074874b115a201c12e8073066e05e2066c11900a20e8c06682c303bd03361d18051007a01a40d98017048e064442f80cd1bce063c12880b902a2361c1ba837126921e043db85830b72527c184852306a209cc202821f0032064c9129213241242dc91186970b420df20c9d781124106461d1811900a206cc41680b102a21ab20c2cb5705a105de755965482eb2b3448a80172e1a53940ba821902ee254c699811b023200f431a83ed00ae4ebca9889471f8e25243314177a74e16bc3da881d16a505d6b8680170ce212dc01e8953274e1ed440e92c082e3005c010810b29ca284c0b891fb077e16b44a34171959a0084b86827f14ce19bcb47803b002e062c9b685cb07524ecc05c85ad19560bf43858dbd0a8614244dc416581a21e92072c1b306ea1edc6c393e501b6254c9d08d6d2692111a06ec4631465036e0d993c081971ab482b40958aa61a5203fc2951e9a129c87e405b892e34ea009c0950bf2015c30081e927ca032c009848d1c6643f47ed88b110c2087cb2b805b294e29c4499958d02e201fcb0140138bf2180c1cb80950c06004c053c167192d004e1b9866f002618040538fc08197025430186010196035637b84fd0a123352065c09500264f94301860101ca07d485e8bab0a12117c54b40138026))) (q (q (ReplayFast.packedGroup 6 0x29e20e1c0f326d208ac8fd410980ce03ec0df802700be005c43a80f301f216fc08483bd1c86066486d86db22463bc46f88a6682131b6c0848cad131e438a084c10921b6140c2848ce8837f019c009923e837b099c77541bb8ce209820dac323064228720acc1591fc506b62488250834b07c43b8417f8b1205fa00dc5ff0035007e1ef8202803b007400f419d84ee233a0cac23d084d064e2ce83d683230d845fa41898402258a0c3c1ef0b19060625a856c81bf061c06f417f8af20ee20b2c1bf0a4d056e0de858503ca162c3528a0a82972d740ed8a34827f1e041bc412f984e297a096ca4108b22dc2091c195030e03d450441119c6601be088806f0d1a48fc4d18aad160e2064504806707be2cfc9e184412a36415a088ce3301e201bc38d94e90b6e2064b7083df002e5be44d18a0904f5041e536846318a903c621f89810e3501be091810700ae2c1c078806f074e117c0888c9e820f041c091c12301e220640c8812d004e1d9c152807c825b561c00c80f10a6d048e078859b05c2028c45e802700e6196cb788057074e14dc5834111837219bc34887b50e820f7cbba410781e201bc91f8139004e01f400c8139004e028c55689a3070e081c04483dd1c763b12078c0170b6a353c07887b900ae5c5c34888111016182c3368d3b0032216a078c8190b6a03c49ea9237003204e43dd954d0ece109a078c0170b6a2c3436586d1097a160c30f8623027209540b240eb83122a5a037c06f247e088c037c06f01d60444ac340eb949a01bc2da863314be03c454c865d065e187c0d28c8f06da2a5c41e88a301d503c624b806f80de297c0838a99147216d4526865d0386188430f81230a6e0eac07841239fc61adc3748a96820f28e42da8651004e293403e80a314be070c1968e8b1fa22864140876b1fae3f74b3283251fb2147c09640eb835a05fc35b855f0e99021e1a58027069101d607794c880e3028c95f891500320f1c039807508d2087ca7e8071010e03acb309429020e12ac2038f98820f101c90640ef9b5a436a075c0a3257e245403880192205021e00c810680e3028c95f8915003201c4185823280e34afc03b8071122a01cc03a8469010d01c605192bf122a0064039807508d201dc035821f29fa54846ec8017007603bc0918ab10cea03ac01d8ab10b4a0f1c10f966100e207140e581eb006a3cf413889a280e349ac10f87f524e2214c09781fd048e01c2097d0a510ba429a091c0ef01464afc48a83c7043e048cb30910103e22cea091c0a3257e245400c807300ea11a403b821f29fa3764075c29d052e03ac7a540efa57e028c48a801901dd021e1e380a3043e53f40438f49006a59c44378db120fa435c86986b3272e10440c0942900fa49fc072873f0f461c8a075c0e5078e0a14075829d0246321c0ad81731e9a3d447a0961f06561f44b88824703e2062c7ab412397d2255c049961f02161fcc25c8834820f3d6414e90e081b3167412740bb83a2445c88e849121fd01562c081b505123f8a027c353047622fc05a401b802602ec01084dd009e006c0638a09122a2b3471980171b0e080402a820100ae17d42f587b90dfe19e406c8e53119e163c77a89f91f8202c454940d9825e009c2e140558bea17ac3dc878d0cd627ccb05893f1112015473940bb8036015c0278e330bea17ac3dc80170482041c33796050c5227cc39e80d9127e1a8c5b080bb05d62d7a083c057048217d400982170326087c0278acd1c6617ac3dc80170dfe163c083819d024623c431784e11525006e009804f122a096c02b82130026013c48a8e330bea17ac00b801b2eb23454bab83d32ed1006e02b85f50bd61ee400b801b0a3604fc38881bb0cde1e6209fc76f2e3d013e027803d13e6004cb478550809f004c01e80690236013c02b85f50bd61ee4388814b0b1618b431383e913fa04fc07d96fe829717ac3dc8017091e057a090c6970926136423740d78f42001c98f4097802e04841258e3c8063155c4a5402f8af216143768ab6800f17cc3444001854e366c695802d0062025c1f1871b000211ac554802f0ad500066cd8d2b012e0f8c38d85b700620a641ef828d0b76005c1e380010dfe0a8c14d85990d06001c25e86a30bc2136c44787c111220ebc21784d70bce121c06b889702960e7c796802f1d29052e4d7826f032e019c594814b16ce06cc49282d3191500c66cd8d2b1c6600c46cd8d2b005a2a8438d4031806a3d240188d9b1a56000401686ff078e0f7c1f18e810e363a1c2dd81f10b3e179444787c1075e136444f8e828537000414c829b05460a3426c85990d0616ec69b83ae854f3a1401a88e2812f025c91f429f858e0d4c012428b8b6e1a9403d40979b3634ac719829f0cd60a2c00b802d012e16dc4ba42a39d3e00bc79b429f9b360e0c695429b9e5e00bc74b42999e6a00bc74e428d9d2600bc795428b9c6619b407842818c46197432c8761078509c600a818a810b021465d416588a61174660844d1529006e138923e8023006c008887d2542013a07ac01701fa1dec07a816484eb1ad4a654273a39e40141188eec826f52fc97c4025804a38cc09b842884d709cc876402584ea0f7c9e183e300ce009498384412a362ddc59f4025804a0964135427b887a19dc220427584f6389413a923e84f7542c2d88275026e091445f872684eb) (ReplayFast.packedGroup 6 0x415c2ff8d42810b350c07085e3010903866a187b50f7a32045478ccd08be325c0428ccf0f06513c0bc8cc72c72308a03fc15f0e2605c2038c68d0c9e192400c814b20ae2dec028802b00d2154401bc03d14121102015ccb324c24f3c0ee928a80170a5403f90fe800b00dc3f08005096612ac86481450382050c01b87e101ce02fc00580050956123409987ff0faa03841c481552e6e00ac4cb95c1043e01c401d8157238e56640088839278d055e10f822f0442488c85b95492afa4f1a038cf1716fe08b4a9e91c68057215401580710712570474c8c59281501c655c86a52a7a3924758402b9ac207041c4803b02ae0144015810d00e61f4c0388fda82af358485e961e82ab051401b87e101ce02fc002849f095604cc3ff80e1205e0554352848d0712484c724868082ab57041178225238a54f485841458fc20014070817682871ffc0f488170fc200142558fda826712c4002409b8006026a098c133028504ae03b83ac82174f8c22082590331041e91f806107c2268c00b8131028a48fc0338b3f020e38cc085812b155a0b745f5412ba47e268c1f08107002e38cc2fd8cd9003204ac32c4131a47e019c59f806100ca268c1f093c30316041c00b8e3300062544098804d0046247469786750b5a10ac08541459bb219d2085d67d02ea2df2083d23f00ce2cfc0858107028a0b5c1698aad1b0e29a20a2d23f00ce2cfc085810713460f849e18145039e005c2ec81f3100a208c15d81532a5e043405493c482a7334c2318a90828b2fec2318a54821748fc03389a307c24f0c0c597111d22042c7218b3f00ca005c7198145134e4da48b881790b5e31d470f413b800604ea0a2c9a3247e0f849e1818b12bd04ce14781a08263000c0cb412f947e11645b7412b8af6162c3118c70823f000c5684113843e232a084d0ed0ab6439207dc17b0289023604696c5025d03e608e8061049503ce95e959b279903a659284591461032e0f480ca813706bc9ae825a8133000c0e440959282551a036d05700bf2c1c0964059882a4d32001c003265e017a001c05f000600640364003835e03e4001810900be48fc0368059013219c425b405980be06bc07c80f30006026c04a8059031e0acc3a382d10e3d01b602f809505aa000c07980f9035e09041228155022601b202cc2d5047a000c0d7815500b2169a04cc2370255025600180f9035e026404a81550a61025604c923f012a026407c80f30376026c02f800301f206bc298891502a6355204cc09500be006411f816b0481025602f80f301f206bc04a86eb02a605546168460812b042404d805f01f603e404a816b02aa08dc0138099023e4ea4637857b20ae087400180fb035e20b4085810d0e3603a208fc109012a05ac0aa805f046e009c40c8099813603ec0d780992dfe047a04cc09b2a6a23240d780990b16047e08c82268133026ca9a80f301f606bc00b846d013228b4244810d105a0d5a04cc5210572243cbc08c22812b026ca9a810900be03ec0d7812b026202642bb8357004e15ec2c5934f2dfe1c2404a811f04a60c4a098c1af00be0424122812b8472189465b410980be000c07c81af02ae042400c853082271bac416810b0e3d042602f80f301f653dc7cf40e986ce206c86d409b8262017c07981af0136017c19d80f3047a0bb41f981c281370824036405f800603cc07d80f9002e046402f802701d2026c3c782b30b7e04240958301022504ae36d8275016a438a084c337297903a602f811901e603e40d780e9033e0acc2e0811301e6046408480f9035e03a40cf82b3004e0d2c0c2813302d605bc2e0805f01f6050409581630db609d418c909f234646747728fff188214e415041638212009c6c3834a826751b48fd412b821203cc07c8003023206bc074819f0566009c1a581851b0e4ca4bad8b2e8213000c08c81af01e603e4074819f05661704013805f297a06dc8688113016903a60aa94bd02aa055c013800301f606dc07480b517be459a074c13302aa054c0ab802700be046407980fb01f22a340b1858b2dfe2334297827280bf04ac084805f000603cc07c8119035e05540cf82b3004e005c2df80e92d2223743fd81d481d3042402f800301e603e408c81af02aa067c159802701d235043fd40e981f6042402f800301e604640d78027177e026c36d81b1025605ac0b78017035203a463981bf103602d44d38b790b6a1fe4990826c837f43740148bde83531b6c4f2805526d214bc17d418582aa05ac0b7800301f606bc6f581850ff504ae07d8865035203ec084805f02de03cc07c8119035e05540cf82b3002e009c2c186230af624dcb7f858b0616094c0df833708da015409541bf81f603cc07c8119035e042402f8155033e162c0b780170b06188c2bd8937004e5bfc12981a90b7e12240b5834b14520b8c04d865306821e7423181c4835303ec001810900be05bc0aa8017004e160c311857b126e5bfc2c5816b03622efc171809b10ca094c9908c870681042608c80f301f218940b1405f835e0dc402f8003016a03ec01390d1036e026c2b9827521c5017e08c81a88007000c9f288c4800704240df80fb0e3600bca7481cb298a03cc07d80f9035e005c033805f023253bc08188070efa000c4198b611dea37f20e5c1bf021203ec017871b004e5bfc00b84e90d7107165318aa705b6)) (q (ReplayFast.packedGroup 6 0x2454041801b042a013c0288b7b0b964db4034807f0b2e00f410f8fc71a0e34144a78cd9043612d4058404f8106006c10a8013122a087c0078551009e3f1a041c013043e0fba038c50b01aa436a036c00f1285018e00b895080bb00ec337800f02025a3a02dc5510cde013402d801300765a3a02dc01b0099012e266804b014d015e01e816c80a738cc026c00f0d1900c600781008057003c32d402986b6093200cc0191671007e00187dc8033007c080400f8062009c014801f0032003c02b83e5005616d41d3865d1a122c1a018c029003e006400780a300ae0f94b8b802b0b6a2ea401f8445074e2c1c0c884c9097a016c102828b018207ecb65820c8057007c00c8017101632d2014c01f001e19bcbba80570d221ed43a083e4803f003c00b805700525c5c97c85510cde5dd422086910f6a13c402680a300565c8c085801e8057015cb8b92f90aa2003c3378441009a5dd401486910f6a13c488483e727e6005c319802b00a600c2015c0c501ae00ac7634053888202a40854031831e013406f80a904b2215c93d85dd1e2d00a600b865100ae003c2c380710aa219bc2208029016e013403180a904b200c2015c967017a039c04481328053003c33784752ee9007e88488571d89003e00f8027003e014c015800f00520174262809880bb003c6a0805d2a4d007e02e800f01063504a93800f0056020c6a0805d0052015ca19940510f25c5c00f85b300da069c033803d013a33cc9a4811b27be2354188401f80560174041801f00ae00a4a02800f1a82028c1e387490cba188cb78818f08021bf446f86550a26349a041c40f00a70174029962080bb00ac007802900ae16441d8805d2806009c1d38445136609ac190832707ed017601583b100ae164400780291a7601745fe80830aea155c622808b280a069a045cd3b10ca501404589730dfa026c15c86930605022e355808b1dd9026e4b986fd0db20ae2041c02b076e005c00180819412113a02ec05d0006003c01583b10052015c2c894050a6e0b1c4c383a680bb00ac1d880570b22003c014805d2ada5014086806707be0d8c2ba8555083603ea02ec0572e2e4faa015c00f0052015c01593af2da2501401e812900ba164404081a70db64794a3c408180ba00ac9d7803d159a5d5c68b8053002e19343da86470ec61cb4ba485cf1c090176014800f00565b449d7803d02525014bab8d1700a6015c00b95170b0a17446a0862b0b8a1d8c2ac974902c6053c132402b80564f3c079402b80560ef402b800f03a60554014801702864a2c94d89f10d5e01742ca86232de2063ca03827e80bb27c4945866f06f21ed402b971703ae1f34a0280170b6603fc054841f034e20ccb78402b8052003c07985d500ba4f3cb618e690e4a02e431296f128b6020c33780170d360de402b9717021a03fc56f92390805003e02b802b03ee00ac32480190c9e005c2ea805d279e5b0c3df866f00c6003c70284811c5d003e08b800f251500ae00b864909d200a4a0280190c9e194402b802b20ae04b404d814904d500a602b80f100e203c468b8053027a015c00b9717142a4be49f2813f20ae01b48fd812301022454b688939168e522c01440818b66005c0408d3b14761b5c12c96f0824719c412f81230db504fe02985d5138232ca09ec0f100ae005c3da880b0ece014c26f86912e3a01b445c8c9a81e3019c02b80f3279e03c4b8b931a81ff013422740f380ae07da078c4e509ce015c00b85d500ba5b0c33787950de603c4054844f06a503c632780f10c92078a078c1f7046e1c92074c78d027d01b60fb806c81c7088c91f405bab0e06e400c97172d5a038c02d849728f1038eac381b92e2e16d4504806127be03a407180cb03f61d22074c3df14124c1c51d40d7944a29cc54580f3150d0086078802100ce282468b83e329d211044d1402181e20f8c01040a581ae0f8c05240d79b4a1c6a052ce3310e61c6a046c6cd1389013e98182188043206438d400d8d821c1c13140078006046c08c8657002e001c36886cb0042196c00d800c8043000cb8780070da2046c08c8657117e013c03381890e4d001e001811b2e1e046432b8017000e05dc02780032e1e001c14f803d01fe034cb9e80cf00464ab401088630236046432b801700ce05e2003c003007a03fc06980cf0046046c28e802110c65c3c08c8657002e1b24367933f014a0c54003876502965b9c47d82ab187e0232003c0030236046432b802110c600f428e92ad01fe008c06780e92e1e4cfc18a8a8d000e07a405a90d0800f005c001811b0232195c0108863007a147495680ff0046033c069973d0d921b3c05280e9151a5c3c99f8315004a1ecc09e8067000e035c0b8879107a103a699f821b03ce329c316905703ee22fc074417983d20b1ca4f96ff0f0e05dc55d817105ce086c0ef85e882ef5bfc274893a82e32a3463d81bc812b356c04a416f965a01e4b3e4037806e5a3a0b5c21f125d059eb2c8f2082c72f6c15c80d32ce9057e00b87e90755055e5528459014d055631288cf2b9e5bc20a5c17d03f505162de8698828716140ec817e82672ed45e893f11795039e5718af727e22bd2070c5b107ba095a053c167192e019c042cb69010a029c6c38c8101c2073407392d3107e20940998c5326920aec1da8cc682672a3c37896ad1995039e16c8c2281c3) (q (ReplayFast.packedGroup 6 0xc40254005805600c40028015007a2824063805b009e00fc01686130b06545c086850b0366015c5a486fb0b262b7c2689675014d015e007867f000e3d240248df91ffa56448d1402b8aa219bc02d802b0099012607780068057172410a807e802b00c456693af0aa219bc0624013806200ec0098915000a027a009cc63009a17b42fb8e33000a00741e3803b002600c4007806100924f94074808d002a062c1d291fb005601dc93b867d033a026c073821f0fb2236402b80bf021e01740458d1c805700c400e8005009a38cc1f093e5002a062c015405d800e43847a480ef2145012600280a3009a38cc018801503164f941f08005003a08d4015d4fd08360eb2014c21f0055005e7fd8d350fa1001e8698007002e38cc029805c802f00fc00b802929f9005e00b90d6805301e40314025848e0b8c069401788160442005d0651fee07b48c4400780a64382000c6c90d9e000403d810729d1000600086d10f66057c09380a9247d0006000809d0d921b443a194db01764d0400540018d921b3c00b923f118a00043b4809d000e041c00087691e961ecc04e80c1078e02943a887650dfe1cec87883e50da6498405c861300924b2401484ab004a41b40568380805343c401491ca809343c47a580490d0200a68d5906f083a0192003c0a5010a0422000c6c90d9e000403d80a1134500063b480010f664e42000c6cf0ea21ecc1c684670c261bbc37683ab0ac61d943b4809d0d921b44013873b000e022405580b5011e18bc10796fb2ca602940148d490d020c14acb89d518860004267822f01921902055c027062a1d940b04089804e1b443a887b30ac602243b48029060a0c543b28232800f1b3c3a887b3071a1bbc2b18769013a009c00381b5061a0c8c05a8add15aa0b3405b40078ea21ecc1c686ed0ac61da436486cf000e04d405786d10ea2009c04e87b30ac61b3c3b48007016a0e3437686c9026a1bbc57580a5268202ac05bc4f721b502ae14b82831fde3fa42488fec8053060c0c6818f0ade0472003c6cf0ea21ecc1c684670dde158c3b28769013a1b243688027062a023c0fc862f041e5bec01480ab267e06340c18007023902ae13e94d71b7900a650e8b8906aa29240d18ba317762ef40558105024a1fb401488770a6502d62b1838d0cca082c233409d8da2027436486cf002f01ec0af801681672ba4186832315b500960128ddc802f003c00b40638006018a04bc00f2a9902560b492dc811b003c4a3408981a20faa02fc57d02b5015610f831680a7025c03380950056025402a800f00a602342d98027147a1d9c3b2805f1332028c1b48195016a130486e8089069d017e0078c1a80ab003c083871b012a02cc02f871b20ae2c1c24a8e0d023604645338d3300aa1d843ab808705e6071c15f815c816702540154053801e268c0298097012a003c09c8027014602cc0ba8422816702cc04a8097001e04e4013838700a6066c03e83e50762054c29d84f7223a4ddc1348a688167003c04ec15708ae029a04bc00f247d0256007897e808b361c3c44041801e0f844b2401d803a282498383e100990076337801d001e159c0208b3701c20132020c5e30f6a007400785670f7a02540208c6f0099007600785670bc61ed43de80950082000c337801d012e0114b6c809e812f000c2ab80970aa90116337801d0bc61ed4001800f0e1a01f404e87bd012a0114877409d800631144858097813a0fe4121404580060dda020c0030082011407e8c450aae1b6c386826d06ee474204ac03d012a178c3de87b50f0219bc00e809701665bc4337801d0bc61e043da87bd012a20cc04bc003128a344c0679614812b003c337801d0bc61ed4001868d0232025c08d83e1105a5dd405b85570129022e41b89171971005e00b808a81cf005c68f4057802e015a03fc01700fd038e00b80f881bf005c12440d7802e10e206ac0171329034e00b825c818b005c70f40c1802e13ea05ec0170c6d02e600b8888816f005c42f40b1802e20e2054c0170fed028600b87ae813b005c3bd409b802e19ca04cc6830421022e3dc882a81135b9c2d9800f0cb10216260808381a604ea040c59f03e225c2038c039083a064a009c1472d0a1ed400792c1004e0134a90801327ae53f403880130aa217fc1f092bf1c66106c0954071801e177a037cde3151101b6abe813080cb1a0c2b485990c7d01766b8806e806700cc0a24053801e038a011c00f03fd00160188023000a003c02985510cde5a3c02e803f2cf9014e00b8023000a003c456805302dd008e00780650046016a032c1af00064f040414005800a01b40418c6300c901b60d7800327810196002805b00974f94643400580da003c00280238bfe04da002c1af00060014025976500da005c456802300c201944038a09111609e427a852901024f946d4837a80db06bc001805b018e2824038404b800a000c00b8c28800b04440018f49035e050400b800f00da00ec1f788ef01425b1ca3d807700e60f1c040880700d65bc444590db088a08a404494b7095621140258a77010a211c42892c91aea214c00289a1167a143402c406d835e4cac0368bb725a621044408399149a06ac0d78003002e003c03080650102234c5eb852909362f742b384448103000c03080808113003c7fa917881074f9440d404f809a005c00780131c66) (ReplayFast.packedGroup 6 0x401a801d001e001c6c380030016001c0d9806700c252f41ba83350f06001482b91fb01ba0132002c1b306ea1e1408c8009000a0332005c019000e019c07240078006019c01880070081001607a80048013091c069400785b20062002c005000e1164015400788c6001601b845714a9000e1e380070022000c7e780012852254c7e78003078e003c0088053000e000403a90571a3221443ff8f491bae43440099429052242fc86f800505e241f430b8070800b024ca8282bd003e036c1a64003807a00440038053078e019c0308119023600040048ffd1a325324a14884724e2000c8d18293227e047c4a280e3000a01ac2ae918b001e427477181870c3a1aec01281fc80070f1c008800700a600247fe8d19108e214c08c811b010a464400180e3000a131c8c5909d0efe466a001c05300120f1c003801102363ff404291911a32211c43380012992000c01e90db0746147489f8cb129ce45fc26b83e111aa061a004cfcf000e046c08c8061007a00441c48053078e00e400480d501c600142ae924d153a59c4b3087d1071e0054005800f0e3600b42ed84a08017004408d811900c200f400480d50aba001c1c4805301c6493401c8005153a59c400a83c70fa201ac68c884710ce214c938800300ce0214263800f00fa002c02f800d033e037c23680d3048e396c84a909b211a024484b400d817a006a005c017001614d402c4009878e014c00380110236000c01e811f0276147406780210206008c006800f0011003668c884b11360e2436d8a9f0e76003499f93010d8238e492696610166458a004c067000e0e2402983c70dfe4e0401789cd0011008e008800707122df40534021802204ec05f803d023e020c0278103078e00440038d19108e219c86d802111da21ec0119193219e06b4a73918109ae0f8446a853e80470f1c00880071a32211c43390db052644e434b812108de44d426b83e111aa0542010cd19109a223442887ff28524acc31c8ecf11fe3b92008c0070712436c24680490022020c0a640118092001c86d8491010a4362004d05721be412cb3e80331d71001603081648003000400481108003008410f80010046004c01d802700224ae4689807702ce011c4ff8173000a2a0c25585a3072621443f080ed00521cec01f81590126014201fc705030100a610f80010046004c01d802700224ae468980771506168c0108173000a27fc0b384ab072621243e188510ffe011c0588a090052010c022806707aa00fa022c0130b46087c008803b06621ab41e38b11155e4d2c7ef8ab10229010e06d83528053000401d821f004e004495c8d1300ee008450480230026035c00e800f0196019c02140278226087c01180008043040c0004005843e52dc0364001843e00840028029008a0014009804b0002253ca5380130e0a52a2002c01d078e0004029894f294e004c013873b00ae1bfc6c380050d0e341c02a84a91a5212ba02bc00f0002014c4a794a7002652ac380802c8043014c45f4001843e000445f83690b66025a000c21f00a6015c02d800306a61da40008021128600740338c8680b7000c7e3821f1c1a06cc6c3837506a21b6c54f878105ee13040f0831c80af015c02989430026341400794ab0e0e0174706805a80bb004c10f80871b7a01541438a6700021e2202dcd870026250ca5587070095015e55c94a72b8a272202acfcd04623ada028d07b1f990086004870c801b1d6c3b48021012a53f4007802100021d6c3b480950eca01440168035001a05aa028c7650ed20912010d5470ed21d9411f9547006a1da43b29088800b0014010404f800a055a026c005025d012e0028054808700145154041800a2cfa01fc00510b100de0028a56805700145fd400980560014319803f001e00dc020804300961094766840d01320f6c1cf806f1d8600241ef8ebe8097109401f800f1d8a00dea8880368087369401f4041801e084201fc005020e00fc02180372da6206424684bd084244947aa911701863f7404090dc807f10942108ec6806f00142094035800a0e1a018c00514d100b60028aac8057014c009401d800a48fa00dc0051345006600288ea802b168c95288b4802700147f091210026440c719912b002a44bc380802111d2438200ad121002600748814013802a004c89780190922021488c4019800a041c8708013225e3f8401c8015007a44ac4cf80d907b2360482c94c9052e0a14028821f21e643340498945003601ccabd846880274384002801920b212a47f08039002500662548015007a014400c83c707b201a40fa912a803300147f090e1003210c2009c0d90025007640c8014803736f45764019820e267a00acfe1002a440c7ac912121c200140d28012802b448400a8fe11c6644ac7ac90e105d21ff43ef829d006a144488c932309290056719912b1eb20f1c1ef912122163f842dd90e1006a1c1c73c4013820e44aa007c107000b4f940268005003a003c2ff801b074e436c02080f701d5003e002801d002a004c018800f15c2106c6318004802b005400c84450d26003c00982408037004c018801b0835006600c8013001e3f1a00cc693002b0074002c013001e005401f80052cfa4f9402d800508aa0062002c0050aa219bc0188036800b154400a803f007a00c448a8a09005600140168049014e3964b78402d80b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30345 : (runProg 6 (evenMask 217) (s30345,get4 s30345 0) p30345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h40 h48 h68 h72 h76 h82 h88 h90 h92 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7238 u82 82),(R u1 Z3 1)⟩,⟨Z1049,Z4648,Z7786,Z1049⟩,⟨(R Z1920 u102 102),(R Z5514 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2691,(R Z6464 u92 92),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R (R Z7401 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1287,(R (R Z4859 u72 72) u102 102),Z1287,Z1287⟩,⟨Z2125,(R Z5718 u102 102),Z2125,Z2125⟩,⟨Z2860,Z6892,Z2860,Z2860⟩⟩,⟨⟨Z512,(R Z4038 u72 72),(R (R Z7528 u24 24) u88 88),Z512⟩,⟨Z1494,(R Z5162 u102 102),Z1494,Z1494⟩,⟨Z2250,Z5872,Z2250,Z2250⟩,⟨Z3085,Z7003,Z3085,Z3085⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4392 u90 90),(R Z7659 u92 92),(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5310,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z6272,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),Z7128,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7261 u82 82),(R u65 Z27 65)⟩,⟨Z1081,(R Z4756 u72 72),(R Z7843 u108 108),Z1081⟩,⟨(R u40 Z1938 40),(R (R Z5551 u90 90) u102 102),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2731 113),(R Z6516 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3817,Z7440,(R (R Z296 u72 72) u102 102)⟩,⟨Z1304,(R Z4881 u72 72),Z1304,Z1304⟩,⟨Z2146,(R Z5760 u102 102),Z2146,Z2146⟩,⟨(R u113 Z2943 113),(R Z6916 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z619 15),Z4146,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u15 Z619 15)⟩,⟨Z1511,Z5197,Z1511,Z1511⟩,⟨Z2343,(R Z6102 u82 82),Z2343,Z2343⟩,⟨Z3124,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z758,Z4458,(R Z7686 u92 92),Z758⟩,⟨Z1765,Z5340,Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z6344,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),Z7162,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7290 u82 82),(R u65 Z66 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4782 u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2028 u104 104),(R Z5589 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2775,(R Z6584 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R (R Z7490 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1383,Z5081,Z1383,Z1383⟩,⟨Z2172,(R Z5793 u102 102),Z2172,Z2172⟩,⟨Z2988,(R (R Z6951 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z671,Z4232,(R Z7577 u92 92),Z671⟩,⟨Z1540,(R Z5232 u90 90),Z1540,Z1540⟩,⟨(R u48 Z2364 48),(R Z6174 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3196,(R (R Z7068 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4518 u102 102),Z7708,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,Z5372,Z1814,Z1814⟩,⟨(R u49 Z2608 49),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3318,(R Z7192 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3666,(R Z7332 u92 92),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1181,(R (R Z4818 u72 72) u90 90),Z1181,Z1181⟩,⟨(R u40 Z2049 40),(R Z5654 u102 102),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2806,Z6672,Z2806,Z2806⟩⟩,⟨⟨Z459,(R Z3992 u72 72),(R (R (R Z7510 u24 24) u88 88) u92 92),Z459⟩,⟨(R Z1418 u12 12),Z5137,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2198,(R Z5816 u102 102),Z2198,Z2198⟩,⟨(R Z3017 u90 90),(R Z6978 u92 92),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z709,Z4284,(R Z7626 u108 108),Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5271,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2466 48),(R (R Z6214 u82 82) u108 108),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3218,Z7098,Z3218,Z3218⟩⟩,⟨⟨Z965,(R Z4592 u102 102),(R Z7743 u108 108),Z965⟩,⟨(R u68 Z1854 68),Z5394,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,Z6420,Z2668,Z2668⟩,⟨Z3420,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R Z7246 u82 82),(R u1 Z9 1)⟩,⟨Z1057,Z4668,(R Z7808 u108 108),Z1057⟩,⟨(R u40 Z1926 40),(R Z5525 u90 90),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2695,(R Z6478 u92 92),Z2695,Z2695⟩⟩,⟨⟨Z261,Z3769,(R (R Z7409 u24 24) u88 88),Z261⟩,⟨Z1292,(R Z4865 u72 72),Z1292,Z1292⟩,⟨Z2134,(R Z5724 u102 102),Z2134,Z2134⟩,⟨(R Z2906 u104 104),(R Z6901 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4048 u72 72),(R (R Z7536 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,Z5170,Z1499,Z1499⟩,⟨(R u48 Z2259 48),(R Z6034 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3092,Z7010,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z745 79),(R Z4410 u90 90),(R Z7664 u92 92),(R u79 Z745 79)⟩,⟨Z1712,Z5316,Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z6292,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),Z7133,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R Z7266 u82 82),(R u65 Z32 65)⟩,⟨Z1085,(R Z4760 u72 72),Z7850,Z1085⟩,⟨Z1942,(R (R Z5556 u90 90) u102 102),Z1942,Z1942⟩,⟨(R u113 Z2739 113),Z6536,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3847,Z7447,Z300⟩,⟨Z1308,(R Z4889 u72 72),Z1308,Z1308⟩,⟨Z2150,Z5768,Z2150,Z2150⟩,⟨(R u113 Z2953 113),Z6935,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z631 15),Z4160,(R (R Z7563 u24 24) u88 88),(R u15 Z631 15)⟩,⟨Z1515,Z5201,Z1515,Z1515⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z7043 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4470,Z7691,(R u15 Z766 15)⟩,⟨Z1786,Z5345,Z1786,Z1786⟩,⟨(R u49 Z2550 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),(R Z7166 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R (R Z7307 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1141,(R Z4788 u72 72),Z1141,Z1141⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5606,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2783,Z6598,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u1 Z426 1)⟩,⟨(R Z1392 u92 92),(R Z5104 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2182,(R Z5797 u102 102),Z2182,Z2182⟩,⟨Z2992,(R (R Z6956 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z690,Z4248,Z7588,Z690⟩,⟨(R Z1547 u90 90),(R Z5238 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2381,(R Z6182 u82 82),Z2381,Z2381⟩,⟨Z3201,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3201,Z3201⟩⟩,⟨⟨Z888,Z4544,(R Z7724 u108 108),Z888⟩,⟨(R u40 Z1819 40),Z5376,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2623 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,(R Z7198 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3699,(R Z7339 u92 92),(R (R u68 Z190 68) u72 72)⟩,⟨Z1242,(R (R Z4825 u72 72) u90 90),Z1242,Z1242⟩,⟨Z2095,Z5658,Z2095,Z2095⟩,⟨(R u63 Z2826 63),(R Z6678 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4002 u72 72),(R (R Z7514 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1465,Z5141,Z1465,Z1465⟩,⟨Z2231,Z5821,Z2231,Z2231⟩,⟨(R u63 Z3037 63),Z6986,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z713,Z4306,(R Z7640 u92 92),Z713⟩,⟨(R Z1628 u24 24),(R Z5278 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2509 49),(R Z6222 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3222,Z7106,Z3222,Z3222⟩⟩,⟨⟨Z970,(R Z4600 u102 102),Z7755,Z970⟩,⟨Z1873,Z5402,Z1873,Z1873⟩,⟨Z2673,Z6434,Z2673,Z2673⟩,⟨Z3458,(R Z7217 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R Z7251 u82 82),(R u65 Z19 65)⟩,⟨Z1065,Z4688,Z7813,Z1065⟩,⟨Z1930,(R Z5535 u90 90),Z1930,Z1930⟩,⟨Z2699,(R Z6488 u92 92),Z2699,Z2699⟩⟩,⟨⟨Z270,Z3794,(R Z7424 u92 92),Z270⟩,⟨Z1296,(R (R Z4870 u72 72) u102 102),Z1296,Z1296⟩,⟨Z2138,Z5736,Z2138,Z2138⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6907 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z551 79),Z4128,(R (R Z7544 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1503,Z5177,Z1503,Z1503⟩,⟨Z2303,(R (R Z6048 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3099,Z7023,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z749 79),Z4424,(R Z7676 u92 92),(R u79 Z749 79)⟩,⟨Z1736,(R Z5329 u90 90),Z1736,Z1736⟩,⟨(R u113 Z2537 113),Z6300,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R Z7140 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7279 u82 82),(R u1 Z41 1)⟩,⟨Z1095,(R Z4768 u72 72),Z1095,Z1095⟩,⟨(R u40 Z1978 40),(R Z5561 u90 90),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2750,(R Z6552 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7474 u108 108),(R u79 Z340 79)⟩,⟨Z1343,Z5062,Z1343,Z1343⟩,⟨Z2154,Z5776,Z2154,Z2154⟩,⟨Z2961,(R Z6941 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z647 79),Z4180,(R Z7567 u92 92),(R u79 Z647 79)⟩,⟨Z1519,Z5207,Z1519,Z1519⟩,⟨(R u48 Z2352 48),Z6136,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3162 127),(R (R Z7048 u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4484,Z7695,(R u79 Z787 79)⟩,⟨Z1796,Z5358,Z1796,Z1796⟩,⟨(R u113 Z2570 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,(R (R Z7314 u24 24) u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1167,(R Z4792 u72 72),Z1167,Z1167⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5615,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2794,Z6616,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u65 Z440 65)⟩,⟨Z1398,(R Z5110 u90 90),Z1398,Z1398⟩,⟨(R Z2186 u108 108),(R Z5802 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3003,Z6962,Z3003,Z3003⟩⟩,⟨⟨Z695,(R Z4260 u90 90),Z7597,Z695⟩,⟨(R Z1551 u90 90),Z5258,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6190 u82 82),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3209,(R (R Z7087 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z941,Z4560,Z7729,Z941⟩,⟨(R u40 Z1824 40),Z5381,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2634 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3719,Z7349,(R u1 Z213 1)⟩,⟨Z1273,(R Z4838 u72 72),Z1273,Z1273⟩,⟨Z2108,(R Z5679 u102 102),Z2108,Z2108⟩,⟨(R u127 Z2841 127),(R Z6688 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4012 u72 72),(R (R Z7519 u24 24) u88 88),(R Z485 u12 12)⟩,⟨Z1478,(R Z5148 u102 102),Z1478,Z1478⟩,⟨(R Z2238 u108 108),Z5841,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),Z6990,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z717,(R Z4336 u102 102),(R Z7644 u92 92),Z717⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5283 u102 102),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2515 49),Z6236,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3226,(R Z7112 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z985,(R Z4612 u102 102),(R Z7761 u108 108),Z985⟩,⟨Z1893,Z5417,Z1893,Z1893⟩,⟨Z2681,Z6446,Z2681,Z2681⟩,⟨Z3465,(R Z7226 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R Z7256 u82 82),(R u65 Z23 65)⟩,⟨Z1072,Z4728,(R Z7836 u108 108),Z1072⟩,⟨Z1934,(R Z5544 u90 90),Z1934,Z1934⟩,⟨(R u49 Z2712 49),Z6497,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z281,Z3810,(R (R Z7429 u92 92) u108 108),Z281⟩,⟨Z1300,(R (R Z4875 u72 72) u102 102),Z1300,Z1300⟩,⟨Z2142,(R Z5755 u102 102),Z2142,Z2142⟩,⟨(R u49 Z2921 49),(R (R Z6912 u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4138,(R (R Z7555 u24 24) u88 88),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1507,Z5192,Z1507,Z1507⟩,⟨Z2326,(R Z6084 u108 108),Z2326,Z2326⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7028 u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4434 u102 102),(R (R Z7681 u92 92) u108 108),(R u79 Z753 79)⟩,⟨(R Z1760 u102 102),(R Z5333 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2542 49),Z6320,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),Z7150,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R Z7284 u82 82) u108 108),(R u1 Z45 1)⟩,⟨Z1112,(R (R Z4775 u72 72) u102 102),Z1112,Z1112⟩,⟨Z2016,(R Z5569 u90 90),Z2016,Z2016⟩,⟨Z2768,Z6566,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R Z7481 u108 108),(R u79 Z346 79)⟩,⟨Z1364,Z5076,Z1364,Z1364⟩,⟨Z2168,Z5788,Z2168,Z2168⟩,⟨Z2981,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z658 79),Z4190,(R Z7572 u92 92),(R u79 Z658 79)⟩,⟨Z1530,(R Z5225 u90 90),Z1530,Z1530⟩,⟨(R u48 Z2360 48),Z6156,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3166 127),(R Z7052 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4502,Z7702,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z5366,Z1808,Z1808⟩,⟨Z2594,(R (R Z6372 u24 24) u88 88),Z2594,Z2594⟩,⟨(R u127 Z3295 127),(R Z7186 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R (R Z7318 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R (R Z4813 u72 72) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5636,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R Z2802 u102 102),Z6660,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3982 u72 72),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u65 Z449 65)⟩,⟨Z1405,(R Z5129 u102 102),Z1405,Z1405⟩,⟨Z2191,(R Z5808 u102 102),Z2191,Z2191⟩,⟨(R Z3013 u90 90),(R Z6972 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z705,Z4274,Z7606,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5266,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6198 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,(R (R Z7093 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z952,Z4580,Z7735,Z952⟩,⟨Z1832,(R Z5385 u102 102),Z1832,Z1832⟩,⟨Z2647,Z6410,Z2647,Z2647⟩,⟨Z3412,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3739,Z7395,(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z4852 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2115,Z5710,Z2115,Z2115⟩,⟨(R u127 Z2850 127),Z6706,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4020 u72 72),(R (R Z7523 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1482,(R Z5157 u102 102),Z1482,Z1482⟩,⟨Z2244,Z5850,Z2244,Z2244⟩,⟨(R u127 Z3062 127),(R Z6996 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z721,(R Z4378 u90 90),(R Z7650 u92 92),Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5292,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6248 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),Z7119,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z1023,Z4628,Z7765,Z1023⟩,⟨Z1912,Z5471,Z1912,Z1912⟩,⟨Z2686,(R Z6454 u92 92),Z2686,Z2686⟩,⟨Z3491,(R (R Z7232 u82 82) u92 92),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R Z7243 u82 82) u108 108),(R u1 Z4 1)⟩,⟨Z1051,Z4652,(R Z7787 u108 108),Z1051⟩,⟨(R Z1922 u102 102),(R Z5521 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2692,(R Z6472 u92 92),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u65 Z239 65)⟩,⟨Z1289,(R Z4860 u72 72),Z1289,Z1289⟩,⟨Z2130,(R Z5720 u102 102),Z2130,Z2130⟩,⟨(R u40 Z2871 40),Z6895,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4040 u72 72),(R (R Z7529 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1495,(R Z5163 u102 102),Z1495,Z1495⟩,⟨(R u48 Z2253 48),Z5910,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3086,(R Z7004 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z742 79),(R Z4396 u90 90),(R Z7661 u92 92),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5311,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6276 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),Z7129,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7262 u82 82),(R u65 Z28 65)⟩,⟨Z1082,(R Z4757 u72 72),(R Z7844 u108 108),Z1082⟩,⟨(R u40 Z1939 40),(R (R Z5552 u90 90) u102 102),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2732 113),Z6518,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3823,Z7442,(R (R Z297 u72 72) u102 102)⟩,⟨Z1305,(R Z4884 u72 72),Z1305,Z1305⟩,⟨Z2147,Z5761,Z2147,Z2147⟩,⟨(R u113 Z2946 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4152,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u15 Z621 15)⟩,⟨Z1512,Z5198,Z1512,Z1512⟩,⟨Z2344,(R Z6104 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R Z7040 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4464,(R Z7687 u92 92),(R u15 Z760 15)⟩,⟨Z1782,Z5341,Z1782,Z1782⟩,⟨(R u49 Z2547 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),(R Z7163 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7292 u82 82),(R u65 Z68 65)⟩,⟨(R Z1127 u82 82),(R (R Z4785 u72 72) u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2029,Z5598,Z2029,Z2029⟩,⟨Z2776,Z6588,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R (R Z7491 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R Z1388 u92 92),Z5083,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2179,(R Z5794 u102 102),Z2179,Z2179⟩,⟨Z2989,(R (R Z6953 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z679,Z4234,Z7578,Z679⟩,⟨Z1541,(R Z5234 u90 90),Z1541,Z1541⟩,⟨Z2368,(R Z6176 u82 82),Z2368,Z2368⟩,⟨Z3198,Z7073,Z3198,Z3198⟩⟩,⟨⟨Z875,(R Z4520 u102 102),Z7710,Z875⟩,⟨Z1815,(R Z5373 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,(R Z7193 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3668,(R Z7333 u92 92),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1235,(R (R Z4819 u72 72) u90 90),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5655,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u63 Z2814 63),(R Z6674 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z465,(R (R Z3994 u72 72) u90 90),(R (R (R Z7511 u24 24) u88 88) u92 92),Z465⟩,⟨Z1447,Z5138,Z1447,Z1447⟩,⟨(R Z2210 u47 47),Z5817,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3018,(R Z6980 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z710,Z4290,(R Z7635 u92 92),Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5274,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2467 48),(R (R Z6216 u82 82) u108 108),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3219,Z7099,Z3219,Z3219⟩⟩,⟨⟨Z966,(R Z4593 u102 102),Z7744,Z966⟩,⟨(R u68 Z1860 68),Z5397,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z6426,Z2670,Z2670⟩,⟨Z3451,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z7247 u82 82),(R u1 Z12 1)⟩,⟨Z1058,Z4672,(R Z7809 u108 108),Z1058⟩,⟨(R u40 Z1927 40),(R Z5531 u90 90),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2696,(R Z6480 u92 92),Z2696,Z2696⟩⟩,⟨⟨Z262,Z3773,(R (R Z7410 u24 24) u88 88),Z262⟩,⟨Z1293,(R Z4867 u72 72),Z1293,Z1293⟩,⟨Z2135,Z5729,Z2135,Z2135⟩,⟨(R Z2907 u88 88),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4122,(R (R Z7537 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,Z5173,Z1500,Z1500⟩,⟨(R Z2266 u12 12),(R Z6036 u82 82),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3093,(R Z7011 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z746 79),(R Z4412 u90 90),(R Z7665 u92 92),(R u79 Z746 79)⟩,⟨Z1733,Z5320,Z1733,Z1733⟩,⟨(R u113 Z2534 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),Z7135,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R (R Z7267 u82 82) u108 108),(R u65 Z34 65)⟩,⟨Z1086,(R Z4761 u72 72),Z1086,Z1086⟩,⟨Z1943,(R (R Z5557 u90 90) u102 102),Z1943,Z1943⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,Z7451,(R u15 Z308 15)⟩,⟨Z1310,(R Z4891 u72 72),Z1310,Z1310⟩,⟨Z2151,Z5769,Z2151,Z2151⟩,⟨(R u113 Z2955 113),Z6936,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4164,(R (R Z7564 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1516,Z5202,Z1516,Z1516⟩,⟨(R u48 Z2349 48),(R Z6124 u92 92),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3152 127),(R Z7044 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4476,(R Z7692 u108 108),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1787,Z5350,Z1787,Z1787⟩,⟨(R u49 Z2551 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7168,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3635,(R (R (R Z7308 u24 24) u88 88) u92 92),(R Z113 u4 4)⟩,⟨Z1142,(R Z4789 u72 72),Z1142,Z1142⟩,⟨(R u40 Z2036 40),(R Z5608 u102 102),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2788,Z6600,Z2788,Z2788⟩⟩,⟨⟨Z429,Z3882,(R (R Z7497 u24 24) u88 88),Z429⟩,⟨Z1393,(R (R Z5106 u90 90) u102 102),Z1393,Z1393⟩,⟨(R Z2183 u108 108),(R Z5799 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2994,(R (R Z6957 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z691,Z4250,Z7591,Z691⟩,⟨(R Z1548 u90 90),Z5240,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2384,(R Z6184 u82 82),Z2384,Z2384⟩,⟨Z3202,(R (R Z7084 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z889,Z4550,(R Z7725 u108 108),Z889⟩,⟨Z1820,Z5377,Z1820,Z1820⟩,⟨(R u113 Z2624 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z7199 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z194,Z3701,(R Z7341 u92 92),Z194⟩,⟨Z1248,(R Z4827 u72 72),Z1248,Z1248⟩,⟨Z2096,Z5662,Z2096,Z2096⟩,⟨(R u127 Z2834 127),(R Z6682 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4006 u72 72),(R (R Z7516 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1469,Z5142,Z1469,Z1469⟩,⟨Z2235,Z5825,Z2235,Z2235⟩,⟨(R u127 Z3045 127),(R Z6987 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z714,Z4310,(R Z7641 u92 92),Z714⟩,⟨Z1629,(R Z5279 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2510 49),(R Z6228 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3223,(R Z7107 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z972,(R Z4602 u102 102),Z7757,Z972⟩,⟨Z1874,Z5406,Z1874,Z1874⟩,⟨Z2678,Z6436,Z2678,Z2678⟩,⟨Z3460,(R Z7218 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R (R Z7252 u82 82) u108 108),(R u65 Z20 65)⟩,⟨Z1069,Z4692,(R Z7833 u108 108),Z1069⟩,⟨Z1931,(R Z5541 u90 90),Z1931,Z1931⟩,⟨Z2700,(R Z6490 u92 92),Z2700,Z2700⟩⟩,⟨⟨Z271,Z3795,(R Z7425 u92 92),Z271⟩,⟨Z1297,(R (R Z4871 u72 72) u102 102),Z1297,Z1297⟩,⟨Z2139,Z5737,Z2139,Z2139⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6908 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z555 79),Z4132,(R (R Z7545 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1504,Z5178,Z1504,Z1504⟩,⟨Z2304,Z6064,Z2304,Z2304⟩,⟨Z3108,Z7025,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z750 79),Z4426,(R Z7677 u92 92),(R u79 Z750 79)⟩,⟨Z1737,(R Z5330 u90 90),Z1737,Z1737⟩,⟨(R u113 Z2538 113),(R Z6302 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),Z7141,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z7281 u82 82),(R u1 Z42 1)⟩,⟨Z1096,(R (R Z4770 u72 72) u90 90),Z1096,Z1096⟩,⟨Z1989,(R Z5563 u90 90),Z1989,Z1989⟩,⟨Z2753,Z6556,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z341 79),Z3860,Z7477,(R u79 Z341 79)⟩,⟨Z1355,(R Z5064 u102 102),Z1355,Z1355⟩,⟨Z2155,Z5777,Z2155,Z2155⟩,⟨Z2965,Z6942,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),Z4184,(R Z7568 u92 92),(R u79 Z648 79)⟩,⟨Z1520,(R Z5222 u90 90),Z1520,Z1520⟩,⟨Z2355,Z6140,Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R Z7049 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4488,Z7696,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1798,Z5362,Z1798,Z1798⟩,⟨(R u113 Z2572 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3291 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1168,(R Z4796 u72 72),Z1168,Z1168⟩,⟨(R u40 Z2040 40),(R Z5618 u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2797,Z6624,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),(R Z3918 u90 90),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u65 Z441 65)⟩,⟨Z1399,(R Z5114 u90 90),Z1399,Z1399⟩,⟨Z2187,(R Z5804 u102 102),Z2187,Z2187⟩,⟨Z3005,Z6965,Z3005,Z3005⟩⟩,⟨⟨Z702,Z4262,Z7599,Z702⟩,⟨(R Z1552 u90 90),(R Z5259 u102 102),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R Z2397 u112 112),(R Z6192 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3210,(R (R (R Z7090 u24 24) u88 88) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z948,Z4564,Z7730,Z948⟩,⟨Z1826,(R Z5382 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2635 113),(R Z6404 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3729,Z7359,(R u65 Z221 65)⟩,⟨Z1274,(R Z4849 u72 72),Z1274,Z1274⟩,⟨Z2110,Z5692,Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z6696,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4014 u72 72) u102 102),(R (R Z7520 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1479,Z5150,Z1479,Z1479⟩,⟨(R Z2240 u108 108),Z5844,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),Z6992,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z718,(R Z4372 u90 90),(R Z7646 u92 92),Z718⟩,⟨(R Z1656 u88 88),(R Z5284 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2518 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3227,(R (R Z7113 u92 92) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),(R Z4616 u102 102),(R Z7762 u108 108),(R (R Z995 u4 4) u24 24)⟩,⟨Z1894,(R Z5424 u90 90),Z1894,Z1894⟩,⟨Z2682,Z6448,Z2682,Z2682⟩,⟨Z3467,(R (R Z7227 u82 82) u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R Z7257 u82 82),(R u65 Z24 65)⟩,⟨Z1074,Z4732,Z7837,Z1074⟩,⟨(R u40 Z1935 40),(R Z5545 u90 90),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2717 49),Z6500,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z290,Z3813,(R Z7430 u92 92),Z290⟩,⟨Z1301,(R Z4876 u72 72),Z1301,Z1301⟩,⟨Z2143,(R Z5756 u102 102),Z2143,Z2143⟩,⟨(R u49 Z2929 49),(R Z6913 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4140,(R (R Z7556 u24 24) u88 88),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1508,(R Z5194 u90 90),Z1508,Z1508⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7029 u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4436 u102 102),(R Z7683 u92 92),(R u79 Z754 79)⟩,⟨(R Z1761 u102 102),(R Z5335 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2543 49),Z6328,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),(R Z7158 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3614,(R (R Z7285 u82 82) u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1122,(R Z4776 u72 72),Z1122,Z1122⟩,⟨(R Z2024 u104 104),(R Z5571 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2769,Z6568,Z2769,Z2769⟩⟩,⟨⟨(R Z349 u72 72),Z3868,(R Z7482 u108 108),(R Z349 u72 72)⟩,⟨Z1366,Z5077,Z1366,Z1366⟩,⟨Z2169,(R Z5789 u102 102),Z2169,Z2169⟩,⟨Z2983,(R (R Z6948 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z659 79),Z4210,(R (R Z7573 u92 92) u108 108),(R u79 Z659 79)⟩,⟨Z1534,(R (R Z5226 u90 90) u102 102),Z1534,Z1534⟩,⟨(R u48 Z2361 48),Z6164,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3177,(R (R Z7054 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4510,Z7704,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,Z5367,Z1809,Z1809⟩,⟨(R u49 Z2597 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R (R Z7319 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),(R (R Z4815 u72 72) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u40 Z2046 40),Z5640,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2803 u102 102),Z6668,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3984 u72 72),(R (R (R (R Z7507 u24 24) u88 88) u92 92) u108 108),(R u65 Z450 65)⟩,⟨Z1407,Z5131,Z1407,Z1407⟩,⟨Z2192,(R Z5809 u102 102),Z2192,Z2192⟩,⟨(R Z3014 u90 90),(R Z6973 u92 92),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z706,Z4276,Z7611,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5267,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,(R (R Z7094 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z960,Z4584,Z7739,Z960⟩,⟨(R u40 Z1835 40),(R Z5387 u102 102),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2665,Z6412,Z2665,Z2665⟩,⟨Z3415,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3746,(R (R Z7398 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z4856 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2116,Z5715,Z2116,Z2116⟩,⟨(R u127 Z2852 127),Z6712,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4024 u72 72),(R (R Z7525 u24 24) u88 88),(R u76 Z498 76)⟩,⟨Z1483,(R Z5158 u102 102),Z1483,Z1483⟩,⟨Z2245,Z5851,Z2245,Z2245⟩,⟨(R u127 Z3063 127),Z6997,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z722,(R Z4384 u90 90),(R Z7651 u92 92),Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5296,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6252,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),Z7122,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z1025,Z4638,Z7768,Z1025⟩,⟨Z1913,(R Z5478 u102 102),Z1913,Z1913⟩,⟨Z2687,(R Z6456 u92 92),Z2687,Z2687⟩,⟨Z3493,(R (R Z7234 u82 82) u92 92),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,(R Z7244 u82 82),(R u1 Z5 1)⟩,⟨Z1052,Z4656,Z7806,Z1052⟩,⟨Z1923,(R Z5522 u90 90),Z1923,Z1923⟩,⟨Z2693,(R (R Z6474 u92 92) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z244,Z3765,(R (R Z7407 u24 24) u88 88),Z244⟩,⟨Z1290,(R Z4861 u72 72),Z1290,Z1290⟩,⟨Z2131,(R Z5722 u102 102),Z2131,Z2131⟩,⟨Z2886,(R Z6896 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z531 15),(R Z4044 u72 72),(R (R Z7530 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1496,(R Z5164 u102 102),Z1496,Z1496⟩,⟨(R u48 Z2254 48),Z5914,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3087,Z7007,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z743 79),(R Z4400 u90 90),(R (R Z7662 u92 92) u108 108),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5313 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z6280,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),Z7131,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7263 u82 82),(R u65 Z29 65)⟩,⟨Z1083,(R Z4758 u72 72),(R Z7845 u108 108),Z1083⟩,⟨(R u40 Z1940 40),(R (R Z5553 u90 90) u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2733 113),Z6520,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3830,Z7444,(R Z298 u102 102)⟩,⟨Z1306,(R Z4886 u72 72),Z1306,Z1306⟩,⟨Z2148,Z5763,Z2148,Z2148⟩,⟨(R u113 Z2947 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4154 u102 102),(R (R Z7561 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1513,(R Z5199 u102 102),Z1513,Z1513⟩,⟨Z2345,(R (R Z6114 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4466,Z7688,(R u15 Z761 15)⟩,⟨Z1783,(R Z5343 u102 102),Z1783,Z1783⟩,⟨(R u49 Z2548 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7164 u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R (R Z7293 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4786 u72 72),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5599 u102 102),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2778,Z6594,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z421 1),Z3879,(R (R Z7492 u24 24) u88 88),(R u1 Z421 1)⟩,⟨(R Z1389 u92 92),Z5087,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2180,(R Z5795 u102 102),Z2180,Z2180⟩,⟨Z2990,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z688,Z4242,Z7584,Z688⟩,⟨Z1542,Z5236,Z1542,Z1542⟩,⟨Z2373,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2373,Z2373⟩,⟨Z3199,Z7076,Z3199,Z3199⟩⟩,⟨⟨Z886,Z4524,(R Z7718 u108 108),Z886⟩,⟨Z1817,Z5374,Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R Z7196 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3670,(R Z7335 u92 92),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1236,(R (R Z4823 u72 72) u90 90),Z1236,Z1236⟩,⟨Z2083,Z5656,Z2083,Z2083⟩,⟨(R u63 Z2815 63),(R Z6676 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z478,(R (R Z3996 u72 72) u90 90),(R (R Z7512 u24 24) u88 88),Z478⟩,⟨Z1452,(R Z5139 u102 102),Z1452,Z1452⟩,⟨Z2229,Z5818,Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z6981 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z711,Z4294,(R (R Z7638 u92 92) u108 108),Z711⟩,⟨Z1606,Z5275,Z1606,Z1606⟩,⟨(R u48 (R u40 Z2471 40) 48),(R Z6218 u82 82),(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3220,Z7101,Z3220,Z3220⟩⟩,⟨⟨Z967,(R Z4594 u102 102),Z7746,Z967⟩,⟨(R (R Z1865 u104 104) u108 108),Z5398,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2671,Z6428,Z2671,Z2671⟩,⟨Z3452,(R (R Z7215 u82 82) u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R Z7248 u82 82),(R u1 Z15 1)⟩,⟨Z1063,Z4676,(R Z7810 u108 108),Z1063⟩,⟨(R u40 Z1928 40),(R Z5532 u90 90),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2697,(R Z6482 u92 92),Z2697,Z2697⟩⟩,⟨⟨Z263,Z3774,(R Z7411 u92 92),Z263⟩,⟨Z1294,(R (R Z4868 u72 72) u102 102),Z1294,Z1294⟩,⟨Z2136,Z5730,Z2136,Z2136⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6905 u82 82) u92 92),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4124,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1501,Z5175,Z1501,Z1501⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3094,Z7012,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z747 79),(R Z4418 u90 90),(R (R Z7673 u92 92) u108 108),(R u79 Z747 79)⟩,⟨Z1734,(R Z5327 u90 90),Z1734,Z1734⟩,⟨(R u113 Z2535 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),Z7136,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R Z7270 u82 82),Z35⟩,⟨Z1093,(R Z4765 u72 72),Z1093,Z1093⟩,⟨Z1944,(R (R Z5558 u90 90) u102 102),Z1944,Z1944⟩,⟨(R u113 Z2744 113),Z6545,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3849,Z7459,(R u15 Z309 15)⟩,⟨Z1311,(R Z4901 u72 72),Z1311,Z1311⟩,⟨Z2152,Z5772,Z2152,Z2152⟩,⟨(R u113 Z2956 113),Z6937,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4168,(R (R Z7565 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1517,Z5205,Z1517,Z1517⟩,⟨(R u48 Z2350 48),Z6128,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3153 127),(R Z7045 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4478 u102 102),Z7693,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1788,Z5352,Z1788,Z1788⟩,⟨(R u113 Z2568 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),Z7169,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R (R Z7309 u24 24) u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1153 u24 24),(R (R Z4790 u72 72) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2037 40),Z5610,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2790,Z6608,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R (R Z7499 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1395,(R Z5107 u90 90),Z1395,Z1395⟩,⟨(R Z2184 u108 108),(R Z5800 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,(R (R Z6958 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z693,Z4252,(R Z7592 u108 108),Z693⟩,⟨(R Z1549 u90 90),Z5245,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2393,(R (R Z6186 u82 82) u92 92),Z2393,Z2393⟩,⟨Z3203,(R (R Z7085 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z917,(R Z4554 u102 102),(R Z7726 u108 108),Z917⟩,⟨Z1821,Z5379,Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3347,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3703,Z7343,(R u1 Z200 1)⟩,⟨Z1259,(R (R Z4829 u72 72) u102 102),Z1259,Z1259⟩,⟨Z2104,(R Z5663 u102 102),Z2104,Z2104⟩,⟨(R u127 Z2837 127),(R Z6684 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4008 u72 72),(R (R (R Z7517 u24 24) u88 88) u108 108),(R Z483 u12 12)⟩,⟨Z1470,Z5143,Z1470,Z1470⟩,⟨(R Z2236 u108 108),Z5826,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),Z6988,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z715,(R Z4316 u90 90),(R Z7642 u92 92),Z715⟩,⟨(R Z1630 u24 24),(R Z5280 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2511 49),(R Z6230 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,(R Z7109 u92 92),Z3224,Z3224⟩⟩,⟨⟨Z974,(R Z4604 u102 102),Z7758,Z974⟩,⟨Z1879,Z5411,Z1879,Z1879⟩,⟨Z2679,Z6438,Z2679,Z2679⟩,⟨Z3462,(R Z7221 u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7254 u82 82),(R u65 Z21 65)⟩,⟨Z1070,Z4700,(R Z7834 u108 108),Z1070⟩,⟨Z1932,(R (R Z5542 u90 90) u102 102),Z1932,Z1932⟩,⟨(R u49 Z2706 49),(R Z6492 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z272,Z3797,(R Z7426 u92 92),Z272⟩,⟨Z1298,(R (R Z4873 u72 72) u102 102),Z1298,Z1298⟩,⟨Z2140,(R Z5753 u102 102),Z2140,Z2140⟩,⟨Z2912,(R Z6909 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),(R Z4134 u90 90),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u79 Z556 79)⟩,⟨Z1505,Z5185,Z1505,Z1505⟩,⟨(R Z2318 u47 47),Z6068,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3118 u108 108),Z7026,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z751 79),Z4430,(R (R Z7678 u92 92) u108 108),(R u79 Z751 79)⟩,⟨Z1753,(R (R Z5331 u90 90) u102 102),Z1753,Z1753⟩,⟨(R u113 Z2540 113),Z6312,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3258 127),Z7146,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R Z7282 u82 82),(R u1 Z43 1)⟩,⟨Z1110,(R Z4771 u72 72),Z1110,Z1110⟩,⟨Z1990,(R Z5566 u90 90),Z1990,Z1990⟩,⟨Z2755,Z6558,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z343 79),Z3861,Z7478,(R u79 Z343 79)⟩,⟨Z1356,Z5072,Z1356,Z1356⟩,⟨Z2156,Z5781,Z2156,Z2156⟩,⟨Z2977,Z6943,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z656 79),Z4186,(R Z7569 u92 92),(R u79 Z656 79)⟩,⟨Z1528,(R Z5223 u90 90),Z1528,Z1528⟩,⟨Z2358,Z6148,Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z7050 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4492,Z7697,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,Z5363,Z1799,Z1799⟩,⟨(R u113 Z2573 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3292 127),(R Z7177 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R (R Z7316 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1171,(R (R Z4804 u72 72) u102 102),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5622 u102 102),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R Z2800 u102 102),Z6628,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3978 u72 72),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u65 Z446 65)⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨(R Z2188 u108 108),(R Z5805 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3008,Z6970,Z3008,Z3008⟩⟩,⟨⟨Z703,Z4266,Z7601,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5261,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6194 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3211,(R (R Z7091 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z949,Z4568,Z7731,Z949⟩,⟨(R u40 Z1829 40),(R Z5383 u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2636 113),Z6406,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3733,Z7385,(R u65 Z225 65)⟩,⟨Z1277,(R (R Z4850 u72 72) u102 102),Z1277,Z1277⟩,⟨Z2112,Z5707,Z2112,Z2112⟩,⟨(R u127 Z2847 127),Z6698,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4016 u72 72) u102 102),(R (R Z7521 u24 24) u88 88),(R u76 Z489 76)⟩,⟨Z1480,Z5152,Z1480,Z1480⟩,⟨Z2241,Z5845,Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z6993,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z719,(R Z4374 u90 90),(R (R Z7647 u92 92) u108 108),Z719⟩,⟨(R (R Z1657 u88 88) u92 92),Z5286,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2520 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3228,(R Z7114 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4618 u102 102),Z7763,(R u68 Z1006 68)⟩,⟨Z1896,(R Z5464 u102 102),Z1896,Z1896⟩,⟨Z2684,(R Z6450 u92 92),Z2684,Z2684⟩,⟨Z3488,(R (R Z7228 u82 82) u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7259 u82 82),(R u65 Z25 65)⟩,⟨Z1075,(R Z4752 u72 72),Z7839,Z1075⟩,⟨(R u40 Z1936 40),(R Z5548 u90 90),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2719 49),Z6504,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3814,(R Z7432 u92 92),(R Z294 u72 72)⟩,⟨Z1302,(R Z4877 u72 72),Z1302,Z1302⟩,⟨Z2144,(R Z5758 u102 102),Z2144,Z2144⟩,⟨(R u49 Z2932 49),(R Z6914 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4142,(R (R (R Z7557 u24 24) u88 88) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1509,Z5195,Z1509,Z1509⟩,⟨Z2330,Z6096,Z2330,Z2330⟩,⟨(R (R Z3122 u92 92) u108 108),Z7032,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z755 79),Z4448,(R Z7684 u92 92),(R u79 Z755 79)⟩,⟨Z1762,(R Z5337 u90 90),Z1762,Z1762⟩,⟨(R u49 Z2544 49),(R Z6332 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3262 127),Z7159,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3615,(R (R Z7286 u82 82) u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4778 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2025 u104 104),(R Z5572 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2773,Z6572,Z2773,Z2773⟩⟩,⟨⟨(R u40 Z368 40),Z3873,Z7486,(R u40 Z368 40)⟩,⟨Z1381,Z5078,Z1381,Z1381⟩,⟨Z2170,(R Z5790 u102 102),Z2170,Z2170⟩,⟨Z2984,(R (R Z6949 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z660 79),(R Z4218 u102 102),(R Z7575 u92 92),(R u79 Z660 79)⟩,⟨Z1535,(R Z5228 u90 90),Z1535,Z1535⟩,⟨(R u48 Z2362 48),Z6168,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3184,Z7058,Z3184,Z3184⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4512,Z7706,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,Z5368,Z1812,Z1812⟩,⟨(R u49 Z2598 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R Z7320 u92 92),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),(R (R Z4816 u72 72) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5645,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R Z2804 u102 102),Z6669,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3986 u72 72),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u65 Z452 65)⟩,⟨Z1409,Z5132,Z1409,Z1409⟩,⟨Z2193,(R Z5810 u102 102),Z2193,Z2193⟩,⟨(R Z3015 u90 90),(R Z6974 u92 92),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z707,(R Z4278 u102 102),Z7619,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5268 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,Z7096,Z3216,Z3216⟩⟩,⟨⟨Z961,Z4588,Z7740,Z961⟩,⟨Z1847,(R Z5388 u102 102),Z1847,Z1847⟩,⟨Z2666,Z6414,Z2666,Z2666⟩,⟨Z3417,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3756,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R Z4857 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2121,Z5716,Z2121,Z2121⟩,⟨Z2855,(R (R Z6887 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z500 76),(R Z4028 u72 72),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u76 Z500 76)⟩,⟨Z1490,(R Z5159 u102 102),Z1490,Z1490⟩,⟨(R u48 Z2247 48),Z5852,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3068,Z6999,Z3068,Z3068⟩⟩,⟨⟨Z723,(R (R Z4386 u90 90) u102 102),(R Z7652 u92 92),Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5300,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z6256,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3240 63),(R Z7123 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z1046,Z4640,Z7774,Z1046⟩,⟨(R Z1918 u102 102),(R Z5510 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2688,(R Z6458 u92 92),Z2688,Z2688⟩,⟨Z3495,(R (R Z7236 u82 82) u92 92),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7245 u82 82),(R u1 Z7 1)⟩,⟨Z1053,Z4664,Z7807,Z1053⟩,⟨(R u40 Z1925 40),(R (R Z5523 u90 90) u102 102),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2694,(R (R Z6476 u92 92) u108 108),Z2694,Z2694⟩⟩,⟨⟨Z247,Z3767,(R (R Z7408 u24 24) u88 88),Z247⟩,⟨Z1291,(R Z4863 u72 72),Z1291,Z1291⟩,⟨Z2133,(R Z5723 u102 102),Z2133,Z2133⟩,⟨Z2896,Z6898,Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4046 u72 72),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1497,Z5169,Z1497,Z1497⟩,⟨Z2256,Z6032,Z2256,Z2256⟩,⟨Z3091,Z7008,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z744 79),(R Z4404 u90 90),(R Z7663 u92 92),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5315,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z6288,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),(R Z7132 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7264 u82 82),(R u65 Z30 65)⟩,⟨Z1084,(R (R Z4759 u72 72) u102 102),(R Z7848 u108 108),Z1084⟩,⟨Z1941,(R (R Z5554 u90 90) u102 102),Z1941,Z1941⟩,⟨(R u113 Z2738 113),Z6532,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3842,Z7445,(R (R Z299 u72 72) u102 102)⟩,⟨Z1307,(R Z4887 u72 72),Z1307,Z1307⟩,⟨Z2149,Z5766,Z2149,Z2149⟩,⟨(R u113 Z2952 113),(R Z6934 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4156 u102 102),(R (R Z7562 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1514,Z5200,Z1514,Z1514⟩,⟨Z2347,(R (R Z6116 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R Z7042 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4468,Z7689,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1784,Z5344,Z1784,Z1784⟩,⟨(R u49 Z2549 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),(R Z7165 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z7296,Z88⟩,⟨Z1129,(R Z4787 u72 72),Z1129,Z1129⟩,⟨(R u40 Z2034 40),Z5601,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2781,Z6596,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z424 1),Z3880,(R (R Z7495 u24 24) u88 88),(R u1 Z424 1)⟩,⟨(R Z1390 u92 92),(R Z5103 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2181,(R Z5796 u102 102),Z2181,Z2181⟩,⟨Z2991,(R (R Z6955 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z689,Z4244,Z7587,Z689⟩,⟨Z1546,Z5237,Z1546,Z1546⟩,⟨Z2380,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2380,Z2380⟩,⟨Z3200,(R (R Z7082 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z887,Z4542,(R Z7723 u108 108),Z887⟩,⟨Z1818,Z5375,Z1818,Z1818⟩,⟨(R u113 Z2622 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,(R (R Z7197 u82 82) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3697,(R Z7337 u92 92),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1239,(R (R Z4824 u72 72) u90 90),Z1239,Z1239⟩,⟨Z2084,Z5657,Z2084,Z2084⟩,⟨(R u63 Z2823 63),(R Z6677 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z3998 u72 72),(R (R Z7513 u24 24) u88 88),(R Z480 u12 12)⟩,⟨Z1464,Z5140,Z1464,Z1464⟩,⟨Z2230,Z5820,Z2230,Z2230⟩,⟨(R u63 Z3025 63),Z6983,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z712,Z4302,(R Z7639 u92 92),Z712⟩,⟨(R Z1627 u24 24),(R Z5277 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6220 u82 82),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3221,(R Z7102 u108 108),Z3221,Z3221⟩⟩,⟨⟨Z969,(R Z4596 u102 102),(R Z7754 u108 108),Z969⟩,⟨Z1871,Z5401,Z1871,Z1871⟩,⟨Z2672,(R Z6432 u108 108),Z2672,Z2672⟩,⟨Z3456,(R Z7216 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7249 u82 82),(R u1 Z18 1)⟩,⟨Z1064,Z4684,(R Z7811 u108 108),Z1064⟩,⟨Z1929,(R (R Z5533 u90 90) u102 102),Z1929,Z1929⟩,⟨Z2698,(R Z6486 u92 92),Z2698,Z2698⟩⟩,⟨⟨Z267,Z3793,(R Z7423 u92 92),Z267⟩,⟨Z1295,(R (R Z4869 u72 72) u102 102),Z1295,Z1295⟩,⟨Z2137,Z5731,Z2137,Z2137⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6906 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z550 79),Z4126,(R (R Z7542 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1502,Z5176,Z1502,Z1502⟩,⟨Z2300,(R (R Z6046 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3096,Z7014,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z748 79),(R Z4420 u90 90),(R Z7674 u92 92),(R u79 Z748 79)⟩,⟨Z1735,(R Z5328 u90 90),Z1735,Z1735⟩,⟨(R u113 Z2536 113),Z6298,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),Z7137,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R (R Z7278 u82 82) u108 108),(R u1 Z40 1)⟩,⟨Z1094,(R Z4767 u72 72),Z1094,Z1094⟩,⟨Z1977,(R Z5559 u90 90),Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z6548,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3854,Z7460,(R u15 Z317 15)⟩,⟨Z1341,(R Z5059 u90 90),Z1341,Z1341⟩,⟨Z2153,Z5773,Z2153,Z2153⟩,⟨(R u113 Z2958 113),Z6940,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4172,(R (R Z7566 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1518,Z5206,Z1518,Z1518⟩,⟨(R u48 Z2351 48),Z6132,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3154 127),(R Z7047 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4480 u102 102),Z7694,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1789,Z5356,Z1789,Z1789⟩,⟨(R u113 Z2569 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7173 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3639,(R (R Z7310 u24 24) u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1154 u24 24),(R Z4791 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5611,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2792,(R Z6612 u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R (R Z7500 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1396,(R Z5108 u90 90),Z1396,Z1396⟩,⟨(R Z2185 u108 108),(R Z5801 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3002,(R Z6959 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z694,(R Z4258 u90 90),Z7596,Z694⟩,⟨Z1550,Z5247,Z1550,Z1550⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6188 u82 82) u92 92),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3208,(R (R Z7086 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z922,(R Z4556 u102 102),Z7728,Z922⟩,⟨(R u40 Z1823 40),Z5380,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2633 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3704,(R Z7348 u108 108),(R u1 Z201 1)⟩,⟨Z1260,(R Z4836 u72 72),Z1260,Z1260⟩,⟨Z2107,Z5671,Z2107,Z2107⟩,⟨(R u127 Z2840 127),(R Z6686 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z484,(R Z4010 u72 72),(R (R Z7518 u24 24) u88 88),Z484⟩,⟨Z1471,Z5147,Z1471,Z1471⟩,⟨(R Z2237 u108 108),Z5835,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),Z6989,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z716,(R Z4334 u102 102),(R Z7643 u92 92),Z716⟩,⟨(R Z1631 u24 24),(R Z5282 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2514 49),(R Z6232 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3225,(R Z7110 u92 92),Z3225,Z3225⟩⟩,⟨⟨Z979,(R Z4610 u102 102),(R Z7759 u108 108),Z979⟩,⟨Z1885,Z5415,Z1885,Z1885⟩,⟨Z2680,Z6444,Z2680,Z2680⟩,⟨Z3464,(R (R Z7222 u82 82) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R Z7255 u82 82),(R u65 Z22 65)⟩,⟨Z1071,Z4704,(R Z7835 u108 108),Z1071⟩,⟨Z1933,(R Z5543 u90 90),Z1933,Z1933⟩,⟨(R u49 Z2707 49),Z6496,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z273,Z3800,(R Z7428 u92 92),Z273⟩,⟨Z1299,(R (R Z4874 u72 72) u102 102),Z1299,Z1299⟩,⟨Z2141,(R Z5754 u102 102),Z2141,Z2141⟩,⟨(R u49 Z2920 49),(R Z6911 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4136 u90 90),(R (R Z7553 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1506,Z5186,Z1506,Z1506⟩,⟨(R Z2319 u47 47),Z6080,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3119 u92 92),(R Z7027 u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z752 79),Z4432,(R (R Z7680 u92 92) u108 108),(R u79 Z752 79)⟩,⟨(R Z1759 u102 102),(R Z5332 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2541,Z6316,Z2541,Z2541⟩,⟨(R u127 Z3259 127),Z7148,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R (R Z7283 u82 82) u108 108),(R u1 Z44 1)⟩,⟨Z1111,(R Z4774 u72 72),Z1111,Z1111⟩,⟨Z2015,(R Z5567 u90 90),Z2015,Z2015⟩,⟨Z2767,Z6564,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R Z7479 u108 108),(R u79 Z344 79)⟩,⟨Z1363,(R Z5074 u90 90),Z1363,Z1363⟩,⟨Z2167,Z5787,Z2167,Z2167⟩,⟨Z2978,(R (R Z6946 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z657 79),Z4188,(R Z7570 u92 92),(R u79 Z657 79)⟩,⟨Z1529,(R Z5224 u90 90),Z1529,Z1529⟩,⟨(R u48 Z2359 48),(R Z6152 u108 108),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3165 127),(R Z7051 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4496,Z7699,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,(R Z5364 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2575 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3294 127),(R (R Z7183 u82 82) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R (R Z7317 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1174,(R Z4810 u72 72),Z1174,Z1174⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5623 u102 102),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2801,(R Z6656 u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z447 65),(R Z3980 u72 72),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u65 Z447 65)⟩,⟨Z1403,Z5127,Z1403,Z1403⟩,⟨Z2189,(R Z5806 u102 102),Z2189,Z2189⟩,⟨Z3012,(R Z6971 u92 92),Z3012,Z3012⟩⟩,⟨⟨Z704,Z4270,Z7604,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5262,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6196 u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3212,(R (R Z7092 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z951,Z4572,Z7733,Z951⟩,⟨(R u40 Z1830 40),(R Z5384 u102 102),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2645,Z6408,Z2645,Z2645⟩,⟨Z3403,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3735,(R Z7389 u108 108),(R u65 Z226 65)⟩,⟨Z1280,(R Z4851 u72 72),Z1280,Z1280⟩,⟨Z2113,(R Z5708 u102 102),Z2113,Z2113⟩,⟨(R u127 Z2849 127),Z6700,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z492,(R Z4018 u72 72),(R (R Z7522 u24 24) u88 88),Z492⟩,⟨Z1481,Z5156,Z1481,Z1481⟩,⟨(R u48 Z2243 48),Z5846,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3061 127),Z6995,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z720,(R Z4376 u90 90),(R Z7648 u92 92),Z720⟩,⟨Z1659,Z5289,Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6244,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3229,(R Z7116 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4620 u102 102),Z7764,(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z1897,Z5467,Z1897,Z1897⟩,⟨Z2685,(R Z6452 u92 92),Z2685,Z2685⟩,⟨Z3489,(R (R Z7230 u82 82) u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R (R Z7260 u82 82) u108 108),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z4754 u72 72) u90 90),Z7842,Z1076⟩,⟨(R u40 Z1937 40),(R Z5550 u90 90),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2727 113),Z6512,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3816,(R Z7433 u92 92),(R (R Z295 u72 72) u102 102)⟩,⟨Z1303,(R Z4880 u72 72),Z1303,Z1303⟩,⟨Z2145,(R Z5759 u102 102),Z2145,Z2145⟩,⟨(R u113 Z2940 113),(R Z6915 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z618,Z4144,(R (R (R Z7558 u24 24) u88 88) u108 108),Z618⟩,⟨Z1510,Z5196,Z1510,Z1510⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨(R (R Z3123 u92 92) u108 108),Z7034,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z757 79),Z4450,(R Z7685 u92 92),(R u79 Z757 79)⟩,⟨(R Z1763 u102 102),(R Z5339 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2545 49),Z6336,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),Z7161,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3616,(R Z7289 u82 82),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4781 u72 72),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2027 u104 104),(R Z5580 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2774,Z6580,Z2774,Z2774⟩⟩,⟨⟨Z406,Z3874,(R (R (R Z7489 u24 24) u88 88) u92 92),Z406⟩,⟨Z1382,(R Z5079 u102 102),Z1382,Z1382⟩,⟨Z2171,(R Z5791 u102 102),Z2171,Z2171⟩,⟨Z2986,(R (R Z6950 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z669,(R Z4220 u102 102),(R Z7576 u92 92),Z669⟩,⟨Z1536,(R Z5229 u90 90),Z1536,Z1536⟩,⟨(R u48 Z2363 48),(R Z6172 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3194,Z7065,Z3194,Z3194⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4516,(R Z7707 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,Z5371,Z1813,Z1813⟩,⟨(R u49 Z2606 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3317,(R Z7191 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3665,Z7321,(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1180 u88 88),(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5653,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R Z2805 u102 102),Z6670,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z455,(R Z3990 u72 72),(R (R (R Z7509 u24 24) u88 88) u92 92),Z455⟩,⟨Z1412,Z5136,Z1412,Z1412⟩,⟨Z2197,(R Z5814 u102 102),Z2197,Z2197⟩,⟨(R Z3016 u90 90),(R Z6976 u92 92),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z708,(R Z4280 u102 102),Z7622,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5269,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6212 u82 82),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3217,Z7097,Z3217,Z3217⟩⟩,⟨⟨Z964,(R Z4590 u102 102),Z7742,Z964⟩,⟨(R u68 Z1848 68),(R Z5389 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6416,Z2667,Z2667⟩,⟨Z3418,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3759,(R (R Z7400 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z4858 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2122,(R Z5717 u102 102),Z2122,Z2122⟩,⟨Z2859,(R Z6889 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R Z510 u90 90),(R Z4032 u72 72),(R (R Z7527 u24 24) u88 88),(R Z510 u90 90)⟩,⟨Z1491,(R Z5160 u102 102),Z1491,Z1491⟩,⟨(R u48 Z2248 48),Z5855,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3071,Z7001,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4388 u90 90) u102 102),(R Z7658 u92 92),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5301,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z6264,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7127,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z1048,Z4644,Z7775,Z1048⟩,⟨(R Z1919 u102 102),(R Z5511 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2690,(R Z6460 u92 92),Z2690,Z2690⟩,⟨Z3496,(R (R Z7237 u82 82) u92 92),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30345 ok30345)
