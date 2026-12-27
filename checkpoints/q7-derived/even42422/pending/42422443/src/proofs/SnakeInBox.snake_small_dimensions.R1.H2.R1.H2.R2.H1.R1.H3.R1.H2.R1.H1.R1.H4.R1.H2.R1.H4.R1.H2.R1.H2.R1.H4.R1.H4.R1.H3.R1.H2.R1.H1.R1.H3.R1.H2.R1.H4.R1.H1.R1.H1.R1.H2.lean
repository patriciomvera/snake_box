import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s35093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 8117504218126684389388) (lf 57349)) (node (lf 15100813469) (lf 819750800632234030) (lf 8560181070686570725444) (lf 15100813469)) (node (lf 61028331806795) (lf 136349911810076) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789388457) (lf 9150666041026793046100) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79791760605869319544422404) (lf 3440975) (lf 8707754996888236507156) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 14362894422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 783720897994670124) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722695729) (lf 111057050353712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 3219847) (lf 936856480001851428) (lf 14161191059)) (node (lf 3422855189) (lf 9297861658262689251352) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675210) (lf 9150422825756193669166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 8707529810309797806088) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957988797898440714) (lf 954870333855924252) (lf 1098976173398310960) (lf 85232590957988797898440714)) (node (lf 565315) (lf 9298086838244058185752) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 14362001480) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 9003001974662858768392) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3309863) (lf 945837291111481364) (lf 1204363)) (node (lf 30239724216359) (lf 107214598111286) (lf 7748569368537659473990) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 9298239962830412316700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726091) (lf 882780300131205128) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3408215) (lf 8707854076080038838292) (lf 10403029131)) (node (lf 59926403964965) (lf 1080977171206242382) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416725) (lf 9150404810258172526636) (lf 16443416725) (lf 16443416725)) (node (lf 1085498367919587536) (lf 945863680263340100) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108525670547) (lf 107214597963811) (lf 1062963868517138468) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 7600833261072361553944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492374438441861204) (lf 8265123225404600696878) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710125199416) (lf 747672308155727880) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10478164982626875768844) (lf 878296496611885096) (lf 1098986069003108400) (lf 10478164982626875768844)) (node (lf 116561454579844) (lf 6420241642551826022428) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047258181) (lf 1117015860944044104) (lf 7047258181) (lf 7047258181)) (node (lf 1153058960071049438) (lf 765688905285795852) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 81367618945044) (lf 4630814725)) (node (lf 26940786663461) (lf 12483584058) (lf 9003002014245277368400) (lf 26940786663461)) (node (lf 16107839694) (lf 8855220874082240544808) (lf 16107839694) (lf 16107839694)) (node (lf 13429788191944845590572) (lf 945832893937762316) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 94567463469188) (lf 3514795) (lf 936842186350477348) (lf 94567463469188)) (node (lf 96218744414351) (lf 1135024766928781398) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868629) (lf 136350985551916) (lf 16711868629) (lf 16711868629)) (node (lf 16309182643) (lf 990907373118521426) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 10939990040) (lf 1098969576328527910) (lf 10268893331)) (node (lf 3825541145) (lf 819738699897421848) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520860) (lf 131953610063926) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 801715504221143048) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345229) (lf 1080956280485314600) (lf 1098999263142838320) (lf 14832345229)) (node (lf 1035941177349128326) (lf 7822203199355556839452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 136353669906516) (lf 7047274567) (lf 7047274567)) (node (lf 2105569) (lf 7231889365801174908940) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 9002812830075578630164) (lf 13355786375)) (node (lf 31339370061833) (lf 1335368) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092925651) (lf 1116985074618269736) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211023) (lf 6375735332) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435924489) (lf 3375473) (lf 882803388063301668) (lf 5435924489)) (node (lf 7583703081) (lf 1135039058432458864) (lf 7583703081) (lf 7583703081)) (node (lf 51133398278219) (lf 9298167914032467279916) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104933028053) (lf 7748263089678137262088) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330428900450345598984) (lf 878294296783290396) (lf 1062942977796014122) (lf 10330428900450345598984)) (node (lf 1532077) (lf 981868287690866712) (lf 1532077) (lf 1532077)) (node (lf 106390194929471084095471648) (lf 113262180548666) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067180253) (lf 8707745983091911983112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 927836092177694764) (lf 945863679390810168) (lf 1319055)) (node (lf 50033081278475) (lf 9297978754052024352796) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129454243913) (lf 138555109113976) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326221) (lf 882782497342423052) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 8560235083095773691916) (lf 155655)) (node (lf 1335331) (lf 107214061240366) (lf 8560226106682844512324) (lf 1335331)) (node (lf 114912858300615) (lf 8265069172313467502620) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052579048063144) (lf 9150666042126304673878) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83572078723204) (lf 3178833) (lf 8117477200926966628372) (lf 83572078723204)) (node (lf 129204361732267) (lf 15033720928) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045589) (lf 7895990184446622285868) (lf 64327672045589) (lf 64327672045589)) (node (lf 111225898279995991999184976) (lf 129749620613168) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 936857579513495588) (lf 7748434236364146507923)) (node (lf 7852204069) (lf 6862945483724127797272) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956382669815962) (lf 113261375242286) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577880247) (lf 74770012209160) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 981891931620196380) (lf 114354578456624) (lf 14698111123)) (node (lf 1614019) (lf 9298140881439586730008) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 16643981384) (lf 1990887) (lf 1990887)) (node (lf 1007679) (lf 6272559594774731063308) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1597587) (lf 3309867) (lf 1098959680723779604) (lf 1597587)) (node (lf 96218610196615) (lf 954870335600754742) (lf 8117513257211776352326) (lf 96218610196615)) (node (lf 5436465225) (lf 6862963506918730334248) (lf 5436465225) (lf 5436465225)) (node (lf 16846250187) (lf 990866691188293640) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3391835) (lf 9003074038853966594068) (lf 13624270987)) (node (lf 59926672416781) (lf 1135020368882270286) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761367) (lf 11543314476) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 1098986069003329604) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 878287699444989976) (lf 1062964968028782628) (lf 117108525670533)) (node (lf 135801968418983) (lf 8264916047727113371672) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890978005) (lf 9150666020136072118318) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018101) (lf 765686707202113544) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361549) (lf 878304193193394216) (lf 936859778536783920) (lf 10537361549)) (node (lf 1630279) (lf 94568469331996) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1135043453861691464) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 882782497342259212) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 936830091722620948) (lf 10000375941)) (node (lf 31339370061863) (lf 954865386523361338) (lf 8560280157574954451026) (lf 31339370061863)) (node (lf 1728595) (lf 100066832859176) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 81370236092436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3342691) (lf 1098971775351734308) (lf 1171471)) (node (lf 130853629149350) (lf 1080983764853276739) (lf 130853629149350) (lf 130853629149350)) (node (lf 16711868569) (lf 9150512896649229615148) (lf 16711868569) (lf 16711868569)) (node (lf 8389566579) (lf 1062970465587028060) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159251) (lf 963859940656201752) (lf 8560226090190170095654) (lf 12282159251)) (node (lf 1531963) (lf 8855256894083166552088) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 8855364996966898057270) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 909801896486043656) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 1134999476013858856) (lf 936846584397103154) (lf 270351)) (node (lf 57729259987013) (lf 8855220867485170778140) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 131955757547606) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 8707628891700623392780) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 945837291111645204) (lf 13355901063)) (node (lf 89464347826474012186542088) (lf 117660831105096) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 133605361377491) (lf 123156577386536) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194343) (lf 115455096930340) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661311385608) (lf 3482023) (lf 1044932977064558628) (lf 10035389081661311385608)) (node (lf 3959840787) (lf 6346382606463792283672) (lf 3959840787) (lf 3959840787)) (node (lf 67626072629275) (lf 6863008546213539004462) (lf 67626072629275) (lf 67626072629275)) (node (lf 1135043461982863588) (lf 9002641686692668473352) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893321) (lf 878297595318222876) (lf 8707755008982864412714) (lf 10268893321)) (node (lf 16980074669) (lf 1134990677303164952) (lf 16980074669) (lf 16980074669)) (node (lf 15101304993) (lf 138550948364346) (lf 15101304993) (lf 15101304993)) (node (lf 17249050869) (lf 8707754990291166740488) (lf 17249050869) (lf 17249050869))) (node (node (lf 1826971) (lf 963864889196724268) (lf 945864778902454328) (lf 1826971)) (node (lf 12175328519691862294538) (lf 9297996768450533867548) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129453998121) (lf 8265105228598277226574) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457297) (lf 1098955282677432332) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 8707908114877520871436) (lf 1138821)) (node (lf 1368227) (lf 963877534318641198) (lf 8560235113882099269700) (lf 1368227)) (node (lf 114912858267791) (lf 8043744272225569259548) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664621449384) (lf 9150666047623862812768) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 92369178402948) (lf 3293521) (lf 8117504222524730900500) (lf 92369178402948)) (node (lf 8633859947400709554314) (lf 16644595832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443416787) (lf 819749695013699628) (lf 16443416787) (lf 16443416787)) (node (lf 132507192107217) (lf 1044932977064927282) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190542357) (lf 3383707) (lf 945866977925742628) (lf 46731190542357)) (node (lf 1387172460663029796) (lf 8855193843688383250456) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 53332555816989) (lf 131953073193006) (lf 53332555816989) (lf 53332555816989)) (node (lf 9150697582724241866934) (lf 891787497707962376) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 1008913529384468508) (lf 129749620293680) (lf 1286173)) (node (lf 1613893) (lf 9150666008041444212760) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1008922871206674504) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 7305577262904345001996) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 765693303735009300) (lf 1409359877)) (node (lf 100617059360903) (lf 1008913531129298998) (lf 9003056051943247773766) (lf 100617059360903)) (node (lf 62128917192777) (lf 7822194198753371848744) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 1098953083654496264) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3277149) (lf 990883183660941348) (lf 1155085)) (node (lf 130303739125901) (lf 1008922877850550356) (lf 130303739125901) (lf 130303739125901)) (node (lf 16577650899) (lf 1080958476085690412) (lf 16577650899) (lf 16577650899)) (node (lf 16577896691) (lf 1044943972181205062) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 878296495538143256) (lf 1098999263142838308) (lf 954846693886673028)) (node (lf 135252212498582) (lf 6715398552731947221016) (lf 135252212498582) (lf 135252212498582)) (node (lf 121510733455517) (lf 8855274924974350483510) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615707) (lf 882780298319101960) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805813397) (lf 13087604776) (lf 1044949469739221040) (lf 10805813397)) (node (lf 98531217821735768226848834) (lf 8264916049926136627228) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906709733) (lf 123159127523406) (lf 15906709733) (lf 15906709733)) (node (lf 17249050873) (lf 945832893064970252) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1098959680723877908) (lf 1105927)) (node (lf 57728185999399) (lf 1008908582051905594) (lf 9003056064037875679324) (lf 57728185999399)) (node (lf 63227757748243) (lf 9150404808059149271080) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104127590573) (lf 891794096455729172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 3309929) (lf 108856349163556) (lf 11745222795)) (node (lf 3288719405) (lf 1135026965952036954) (lf 3288719405) (lf 3288719405)) (node (lf 16711950489) (lf 9150539918246993887276) (lf 16711950489) (lf 16711950489)) (node (lf 8121131093) (lf 630578717038575624) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429905047) (lf 1008913529116033048) (lf 93462246850602) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 102264782405656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843423) (lf 9298167919530025418806) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 1044909887320424456) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778267) (lf 819749701120606252) (lf 9002920932959310135346) (lf 778267)) (node (lf 57729259986953) (lf 100066027552796) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 131956025983066) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 882782497342357516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1677795335) (lf 3162443) (lf 7305793440084505690132) (lf 1677795335)) (node (lf 127554691580040) (lf 131954482479176) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929188018558074372242) (lf 8265069178910537269288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943791) (lf 134148203995172) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090458612367368) (lf 3309941) (lf 108856349229092) (lf 10035389090458612367368)) (node (lf 837769598262853778) (lf 702645109585575960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139091) (lf 8043600166933097791534) (lf 138003542139091) (lf 138003542139091)) (node (lf 1135043461982748884) (lf 6567707497755597504520) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10805780617) (lf 878304192388087836) (lf 8707908131370195288106) (lf 10805780617)) (node (lf 2072733) (lf 119856968712216) (lf 2072733) (lf 2072733)) (node (lf 843877) (lf 8855401027962940342330) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 8117504215927661133832) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214830105) (lf 1008900885470511148) (lf 990906273405468728) (lf 2214830105)) (node (lf 129206509461643) (lf 1116978477548503068) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807456308923179341512744) (lf 9150593980134220103758) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375385) (lf 8560172032700990390284) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 882786895388770324) (lf 1138823)) (node (lf 3020201989) (lf 1080971124630487086) (lf 8707908145663846449220) (lf 3020201989)) (node (lf 8781650092566125297862) (lf 8855446047466539712540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255266891) (lf 630578720997998600) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885902347) (lf 3227987) (lf 8117513229723985657876) (lf 2885902347)) (node (lf 26941055131685) (lf 963883583041880142) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443482325) (lf 7896026213243641315372) (lf 16443482325) (lf 16443482325)) (node (lf 141303419347153) (lf 127550328922168) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5704491029) (lf 3539327) (lf 1098989367538040868) (lf 5704491029)) (node (lf 31339772796967) (lf 6715389545532692463640) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 8265069182209072152622) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950943288) (lf 990866690986508296) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10477894764999764770828) (lf 1116999920441557020) (lf 945863679390810160) (lf 10477894764999764770828)) (node (lf 97926681115941660810297348) (lf 6715371533333206204444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1080981565829988424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 8117234002149041668108) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 8560054943508725055508) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 1116999922186387510) (lf 8707908148962381332554) (lf 8486285992611741450374)) (node (lf 12396716473473078771784) (lf 9150359772062875484200) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13429788193594314408036) (lf 76972189679628) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997285959254020) (lf 3408225) (lf 801734195516096548) (lf 9887652997285959254020)) (node (lf 26941189349415) (lf 1008923975214694486) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650839) (lf 116559775957036) (lf 16577650839) (lf 16577650839)) (node (lf 16577880275) (lf 990902975072010314) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 837759151089598488) (lf 801731996492890150) (lf 3691192343)) (node (lf 8120639543) (lf 8855220865286147522584) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218653) (lf 1116992771199664182) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599027) (lf 990866690986606600) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832378013) (lf 963877533915988008) (lf 1044950569250865200) (lf 14832378013)) (node (lf 127008023109831) (lf 6715398554930970476572) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 117661971955796) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 1098955282677268492) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 7674647256766074994708) (lf 4765048839)) (node (lf 57727649128485) (lf 1116999922454822970) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438002440724053245970) (lf 8855274917277769089064) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135039063399415980) (lf 990873288258060308) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13892968591) (lf 3244397) (lf 120952453464100) (lf 13892968591)) (node (lf 7583703087) (lf 1117015865977405536) (lf 7583703087) (lf 7583703087)) (node (lf 136353804877976) (lf 9150566939844758159404) (lf 136353804877976) (lf 136353804877976)) (node (lf 139104933028083) (lf 630578718380752904) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84626873552489231146975240) (lf 1134990677302861848) (lf 1062942977795948586) (lf 84626873552489231146975240)) (node (lf 16845856939) (lf 8855274908481676066840) (lf 16845856939) (lf 16845856939)) (node (lf 1843297) (lf 12482838586) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227553884) (lf 7674728314962298044424) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 778255) (lf 94568939323436) (lf 9003056040948131495986) (lf 778255)) (node (lf 57729796874249) (lf 8043600157037493141532) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 136354475212896) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 1062926485121531916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751668233) (lf 3293515) (lf 8117450179329202356244) (lf 2751668233)) (node (lf 1400875) (lf 13826023502) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 8855446054063609479208) (lf 51132995625029) (lf 51132995625029)) (node (lf 8855513644349823500462) (lf 1044928579018416170) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3449251) (lf 127550328602660) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 8043483061248158040088) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 9297978763947629002798) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986896983) (lf 7453151213295266594824) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959660571) (lf 13087506460) (lf 936846584397054000) (lf 3959660571)) (node (lf 516143) (lf 138548666662936) (lf 516143) (lf 516143)) (node (lf 942187) (lf 9150666026733141884986) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 8117513223126915891208) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830169) (lf 1116987276527599660) (lf 1044956066809086008) (lf 6509830169)) (node (lf 1053962173196812426) (lf 117658213859356) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803303) (lf 8855419056655101018196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490073) (lf 8560181039900245147660) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 8560226075896518934540) (lf 90117)) (node (lf 1319065) (lf 878301994572759086) (lf 8707755023276515573828) (lf 1319065)) (node (lf 61028197556295) (lf 138548935098396) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899561) (lf 9298239993616737894484) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92919001325703) (lf 3457359) (lf 9002902902068126203924) (lf 92919001325703)) (node (lf 90068884532266470469812234) (lf 14630469667) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 95669054717996) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926084186161) (lf 115455096930352) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12013756563) (lf 3375485) (lf 1044942872669356068) (lf 12013756563)) (node (lf 7852154917) (lf 6346436649659320827928) (lf 7852154917) (lf 7852154917)) (node (lf 8191345281055680184474) (lf 9297996778346138517550) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130775) (lf 9002677715489687502856) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 963859940924637212) (lf 107756703383600) (lf 10537361555)) (node (lf 581699) (lf 8265105198911463276568) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 14630469704) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 8707908112678497615880) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3326247) (lf 990873288056274964) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 12215148598) (lf 8560226107782356140102) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 9298275991627431346204) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 891787499385962504) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3424599) (lf 9003001981259928535060) (lf 11476770955)) (node (lf 59926403964941) (lf 1080977173353726030) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 102266124582956) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837136) (lf 990899676537126980) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 86321931657349) (lf 102265520676922) (lf 1098992666072973348) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 7822194189957278826520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839366271999406669852) (lf 8855446057362144362542) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905775554793) (lf 747672308692598792) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86322065875085) (lf 819747502097350696) (lf 936857579513495600) (lf 86322065875085)) (node (lf 125357547602052) (lf 6715389547731715719196) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258149) (lf 1135030259721961544) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 76969035464716) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 882786895388868628) (lf 9463472261)) (node (lf 31338833174565) (lf 13087752250) (lf 8707908152260916215888) (lf 31338833174565)) (node (lf 131956429430990) (lf 9150368779262130241576) (lf 131956429430990) (lf 131956429430990)) (node (lf 13429788193594314358828) (lf 990868890211549196) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 94568470126730) (lf 3539297) (lf 945849385739436068) (lf 94568470126730)) (node (lf 131403384971431) (lf 1008926174237950042) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150809) (lf 138550008840236) (lf 14430150809) (lf 14430150809)) (node (lf 9224480056519836713138) (lf 1044950569250971730) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 13087473688) (lf 9002812839971183280166) (lf 10268893319)) (node (lf 8120639529) (lf 100065759117336) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 136351656640566) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846315707) (lf 9002812823478508863496) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117288054694580748428) (lf 1080971124227833896) (lf 1062977062656868400) (lf 8117288054694580748428)) (node (lf 1035945575395639430) (lf 7895990175650529263644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 138552693194836) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 7305676342096147333132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 891794094777892884) (lf 11208351879)) (node (lf 57728186064937) (lf 1597512) (lf 57728186064937) (lf 57728186064937)) (node (lf 118211795902611) (lf 1134999473396187176) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584210991) (lf 107758515421220) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219405) (lf 3408241) (lf 891810587452260388) (lf 5436219405)) (node (lf 11216124826914795126824) (lf 1135039060579942512) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 67626206978123) (lf 9150666019036560490540) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641205973) (lf 8117197971152999383048) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330428900450345582600) (lf 774708756574732316) (lf 7674728333653995716650) (lf 10330428900450345582600)) (node (lf 1532061) (lf 1008889885857742872) (lf 1532061) (lf 1532061)) (node (lf 12987084341976450596896) (lf 123157785346106) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980599021) (lf 9002893888271801679880) (lf 16980599021) (lf 16980599021))) (node (node (lf 1826977) (lf 927848737165393964) (lf 1044942872669356088) (lf 1826977)) (node (lf 12175328519692063694914) (lf 837755297430192156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66527500755017) (lf 8043735292514105196622) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375377) (lf 936825693676175372) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 9002956940865608237068) (lf 155659)) (node (lf 303139) (lf 11678277678) (lf 8707800059272789360708) (lf 303139)) (node (lf 131405666967755) (lf 9150512887853136592924) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080992019110461608) (lf 8855446081551400173658) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92368171745412) (lf 3211601) (lf 8707773011286746021908) (lf 92368171745412)) (node (lf 102816082649227) (lf 15033983072) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 8264925065921484406828) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991998988336) (lf 134148203995184) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1220629) (lf 3506557) (lf 1044943972181000228) (lf 1220629)) (node (lf 7852204053) (lf 756688305114120216) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 116559910174766) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 801715503818375176) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1008892084880695324) (lf 115454224302128) (lf 14698111115)) (node (lf 1630403) (lf 8855446045267516456984) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 16912449608) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 666609713886167052) (lf 974959) (lf 974959)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 7231871355800711905300) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 963877534855512118) (lf 9002956972751445442630) (lf 127005338443943)) (node (lf 62128917192783) (lf 774711499716657192) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846250155) (lf 1044909887320743944) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3440987) (lf 91262686642212) (lf 11476885643)) (node (lf 59926403915789) (lf 963886881576763476) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672278) (lf 927836086473392172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852679251) (lf 909835982755938374) (lf 7852679251) (lf 7852679251))) (node (node (lf 702645114753925252) (lf 756694357796782104) (lf 1098993765584617508) (lf 702645114753925252)) (node (lf 100617260679318) (lf 8855211858086892765208) (lf 100617260679318) (lf 100617260679318)) (node (lf 139103322218715) (lf 9298239972726016966702) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114409) (lf 8707628889501600137224) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506572230797) (lf 92369916067880) (lf 1098989367538040880) (lf 121506572230797)) (node (lf 47834058006599) (lf 7600833263271384809500) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 116562057658446) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 891789696731217932) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 945837291111579668) (lf 13221601413)) (node (lf 26940786663433) (lf 963872585778118714) (lf 9003002015344788996178) (lf 26940786663433)) (node (lf 50033618231379) (lf 7822239234749645635624) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104396091621) (lf 81370236190740) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 385039) (lf 3178857) (lf 97859890708516) (lf 385039)) (node (lf 130853629149326) (lf 1080983770423492698) (lf 130853629149326) (lf 130853629149326)) (node (lf 16711950549) (lf 9298086849239174463532) (lf 16711950549) (lf 16711950549)) (node (lf 68727597867093) (lf 1098999263142838335) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 8707800042780114944038) (lf 14429642899)) (node (lf 11584834533905444192282) (lf 9150404799263056248856) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778331) (lf 8265105215404137693238) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 936823494652919816) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 1135014319756378152) (lf 1098976173398360114) (lf 778273)) (node (lf 40136939708425) (lf 9150368772665060474908) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 136353804124246) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 9002776796880513089548) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 990873288056438804) (lf 13356032135)) (node (lf 128104447402121) (lf 119859854393416) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953375891) (lf 131952670539816) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194319) (lf 120952655151140) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389090457404407816) (lf 3506545) (lf 1062947375842476068) (lf 10035389090457404407816)) (node (lf 7718002739) (lf 6420169582758764707864) (lf 7718002739) (lf 7718002739)) (node (lf 104576584825608357357961242) (lf 7600878309163263246382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135043461982863572) (lf 666607514057605128) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 88520954912905) (lf 819744752848519196) (lf 9002902914162754109482) (lf 88520954912905)) (node (lf 16980074653) (lf 113259898847256) (lf 16980074653) (lf 16980074653)) (node (lf 17248821457) (lf 8265069188806141919290) (lf 17248821457) (lf 17248821457)) (node (lf 141304224653533) (lf 9002902895471056437256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237135) (lf 963877534184423468) (lf 1044943972181000248) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 10469572636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500509225) (lf 8265123242996786741326) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490065) (lf 7305793435686459179020) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 9003074034455920082956) (lf 1204357)) (node (lf 1400995) (lf 981891932828155950) (lf 9002956971651933814852) (lf 1400995)) (node (lf 131405532717255) (lf 8265105201110486532124) (lf 131405532717255) (lf 131405532717255)) (node (lf 1925227) (lf 9298240000213807661152) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3342673) (lf 8560226080294565445652) (lf 1138699)) (node (lf 8633913990596238000266) (lf 16912769148) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916693) (lf 100067101294636) (lf 14295916693) (lf 14295916693)) (node (lf 132507192074449) (lf 107758515421240) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677893637) (lf 3408255) (lf 990902974870536228) (lf 1677893637)) (node (lf 1387172460663029780) (lf 9150341748868272947224) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 68725718605909) (lf 136351119769646) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039929) (lf 909801896485879816) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 1080953531236483100) (lf 134148203675696) (lf 15944730714125)) (node (lf 11953940565910847266882) (lf 9298239960631389061144) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925283) (lf 1080980466318344264) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 7453151215494289850380) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 7231889370199221420052) (lf 2483101701)) (node (lf 127005875364007) (lf 1080963977066709046) (lf 9002947967751213940810) (lf 127005875364007)) (node (lf 6510223433) (lf 7895981175048344272936) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930667) (lf 666609717040283660) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946263563) (lf 3293533) (lf 1044926379994693668) (lf 1946263563)) (node (lf 15906218125) (lf 1080980469741125716) (lf 15906218125) (lf 15906218125)) (node (lf 14430134423) (lf 1116987273641525292) (lf 14430134423) (lf 14430134423)) (node (lf 16846332147) (lf 1062958370959122502) (lf 16846332147) (lf 16846332147))) (node (node (lf 954848892909928580) (lf 878297595049787416) (lf 1062977062656868388) (lf 954848892909928580)) (node (lf 1107986125593821334) (lf 6862972505321892069400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766813) (lf 981884780365283382) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 891787497708060680) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 927833893154439208) (lf 1062963868517138480) (lf 121506840682645)) (node (lf 98530627489893313900199942) (lf 8855211860285916020764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 131955220676686) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 990868890009763852) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 801722101290909716) (lf 2617319431)) (node (lf 57727112241161) (lf 1008913531397734458) (lf 9003074078436385194076) (lf 57727112241161)) (node (lf 63228026183699) (lf 9297978760649094119464) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135039063399416036) (lf 909808494965243924) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706443) (lf 3342697) (lf 111055640854564) (lf 13892706443)) (node (lf 62125695688749) (lf 1080987066810892384) (lf 62125695688749) (lf 62125695688749)) (node (lf 136354475983060) (lf 8265105209906579554348) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389566565) (lf 6272523563778688778248) (lf 8389566565) (lf 8389566565))) (node (node (lf 7896026202252887867526) (lf 1080953530968047640) (lf 882798990016774186) (lf 7896026202252887867526)) (node (lf 12550824107) (lf 7600896311467144855576) (lf 12550824107) (lf 12550824107)) (node (lf 1827035) (lf 9150666024534118629430) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 1062924286098341896) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 878301994438541356) (lf 9002947954557074407474) (lf 188431)) (node (lf 57729796874309) (lf 7600878299267658596380) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 136354072559706) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 936825693676109836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751537159) (lf 3195211) (lf 7453367392674450538516) (lf 2751537159)) (node (lf 127554691580040) (lf 136352529055816) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206032956583854226) (lf 8855364989270316662824) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911055) (lf 93464864096298) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 3252619) (lf 111055640920100) (lf 1812111379)) (node (lf 1089973376620322978) (lf 85772107743256) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 8264961095818015064110) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023543) (lf 666607515399782408) (lf 2023543) (lf 2023543))) (node (node (lf 720660063086346376) (lf 89620667236380) (lf 9003074050948594499626) (lf 720660063086346376)) (node (lf 138550948757660) (lf 123155503644696) (lf 138550948757660) (lf 138550948757660)) (node (lf 876645) (lf 8855446063959214129210) (lf 876645) (lf 876645)) (node (lf 16980549869) (lf 8560226073697495678984) (lf 16980549869) (lf 16980549869))) (node (node (lf 270365) (lf 1008913530458210348) (lf 1044949469739221048) (lf 270365)) (node (lf 1053962173398212802) (lf 1134992876326420508) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751456828358694338600) (lf 9298167932724164952142) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408153) (lf 8707745985290935238668) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 891794094777729044) (lf 1204359)) (node (lf 6778363941) (lf 1116999921649516590) (lf 9003056050843736145988) (lf 6778363941)) (node (lf 8191291231262545068174) (lf 9150593952646429409308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 666607518017028104) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033385995) (lf 3277139) (lf 8560235087493820203028) (lf 5033385995)) (node (lf 26941055131661) (lf 981897981551394894) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832803989) (lf 8043600165833586163756) (lf 14832803989) (lf 14832803989)) (node (lf 141303419314385) (lf 134148203995192) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 83418980732527781374738436) (lf 89620667195420) (lf 945870276460675108) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 6862963498122637312024) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767837) (lf 9298086850338686091310) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259515448) (lf 1044909887320260616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478164982626875818004) (lf 1134996726765027356) (lf 990899676335603760) (lf 10478164982626875818004)) (node (lf 11953940565910645915652) (lf 756690504137375772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 1008926169741606984) (lf 1876069) (lf 1876069)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 8707628896098669903892) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 1135007172595253302) (lf 8560235120479169036368) (lf 8486322021408760414342)) (node (lf 132506252353743) (lf 9297933724652820332584) (lf 132506252353743) (lf 132506252353743)) (node (lf 110016824881924623630630956) (lf 882782499154460684) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293049483) (lf 3440993) (lf 93462246801444) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 1008923977362178134) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 119858310889516) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 1044946171204460618) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 878304192119652376) (lf 91263223595046) (lf 5838675991)) (node (lf 31339772715033) (lf 9150368770466037219352) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232520916) (lf 1135007169977581622) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599019) (lf 1044909887320358920) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312397) (lf 981891932425502760) (lf 1098993765584617520) (lf 10537312397)) (node (lf 118211393151111) (lf 6862972507520915324956) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 119860995244116) (lf 16443547845) (lf 16443547845)) (node (lf 2105593) (lf 8707610877302113878028) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 7748434233061047418900) (lf 9597689991)) (node (lf 31338833158153) (lf 1135009371618508858) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020455122562727954) (lf 11274879016) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135037413930598572) (lf 1044916484390510612) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288457229) (lf 3260781) (lf 127550328537124) (lf 3288457229)) (node (lf 3288703017) (lf 1135030262339436640) (lf 3288703017) (lf 3288703017)) (node (lf 136354475983000) (lf 9298140892434703007788) (lf 136354475983000) (lf 136354475983000)) (node (lf 136905641320661) (lf 7231754255613330292744) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330320810210796666888) (lf 1134990677303123992) (lf 1098971775351783466) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 9150422813661565763608) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695248) (lf 1008908577555415098) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 14020102025498824900700) (lf 7748515291257270468616) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 86441664369572614215221262) (lf 107213927022636) (lf 9003074055346641010738) (lf 86441664369572614215221262)) (node (lf 12101532530700077023240) (lf 8264961085922410414108) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15503777959) (lf 138553498501216) (lf 15503777959) (lf 15503777959)) (node (lf 3326217) (lf 1098955282677366796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899151881) (lf 3342667) (lf 8707745989688981749780) (lf 4899151881)) (node (lf 32438747504683) (lf 14227767331) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045651) (lf 9150666016837537234984) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974385) (lf 1062942977796333610) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3506553) (lf 129749620293668) (lf 10134659219)) (node (lf 3825623077) (lf 8264843990133075312664) (lf 3825623077) (lf 3825623077)) (node (lf 120410684874907) (lf 102266258800686) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986896951) (lf 7674512142180183867400) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 990889780730806320) (lf 6107144219)) (node (lf 2105505) (lf 8043708241229526974488) (lf 2105505) (lf 2105505)) (node (lf 106994141370981130044981282) (lf 9298239979323086733370) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 8560235080896750436360) (lf 1056891) (lf 1056891))) (node (node (lf 794657) (lf 1116999921515298860) (lf 1099005860212703288) (lf 794657)) (node (lf 8634058124478159274122) (lf 119857237147676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404841) (lf 8855446078252865290324) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244315) (lf 8707754992490189996044) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 8707800028486463782924) (lf 548869)) (node (lf 15100813465) (lf 837765199141748782) (lf 9002902928456405270596) (lf 15100813465)) (node (lf 100949364644900102929465358) (lf 7896134290838605381660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803241) (lf 8265123247394833252438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92919001325701) (lf 3490127) (lf 7674755343157132083220) (lf 92919001325701)) (node (lf 102816082665643) (lf 14631067738) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045637) (lf 7600842279266732589100) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129722499121) (lf 120952655151152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161240211) (lf 3391869) (lf 1062957271447273508) (lf 14161240211)) (node (lf 7852154901) (lf 6420223625954293252120) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029675162) (lf 11677532206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130743) (lf 747672307484622856) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 963877533110681628) (lf 108856349229104) (lf 10537361547)) (node (lf 614467) (lf 8855401009271242670104) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 15033172040) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 9003074032256896827400) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3424553) (lf 1044916484390027284) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 13087719478) (lf 8707800060372300988486) (lf 88859811120682653817520134)) (node (lf 53331750412361) (lf 6420241649148895789096) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 909801897895477256) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3473751) (lf 8707908119275567382548) (lf 13624254603)) (node (lf 26941055082509) (lf 1117005970372755534) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470204565) (lf 8264979109117012951084) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731804368) (lf 1044942872669577284) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117108525703317) (lf 123156241842243) (lf 990907372917112868) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 7895981166252251250712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788973043740) (lf 9150593962542034059310) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712130805) (lf 8560036922513145774088) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361557) (lf 878301994170105896) (lf 1044943972181000240) (lf 10537361557)) (node (lf 1026937276495052932) (lf 6862963500321660567580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 1117024657037197384) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 801717702841630732) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 891794094777827348) (lf 10000343173)) (node (lf 22542605918217) (lf 927843788759089210) (lf 9003056057440805912656) (lf 22542605918217)) (node (lf 131956429430990) (lf 6863008542915004121128) (lf 131956429430990) (lf 131956429430990)) (node (lf 139104396091627) (lf 1044912086343999500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907278172292) (lf 3162467) (lf 1044928579017981988) (lf 774704907278172292)) (node (lf 131403384971407) (lf 1008926176385433690) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950551) (lf 8265069181109560524844) (lf 16711950551) (lf 16711950551)) (node (lf 2007157) (lf 1062964968028889170) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 927848735823216664) (lf 936839987327336486) (lf 12282175639)) (node (lf 8120639513) (lf 8043600154838469885976) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232471708) (lf 138550679928886) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16846250203) (lf 882780298319167496) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 1116985077504344104) (lf 1099005860212703280) (lf 270363)) (node (lf 8486466157489704943750) (lf 8043564128240474112028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798663) (lf 119861129461846) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 7674611223571009454092) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 909808493555810324) (lf 13355835527)) (node (lf 57727649128457) (lf 113262784528456) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361361107) (lf 113260972589096) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 108858027065380) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219401) (lf 3441009) (lf 909824986230177828) (lf 5436219401)) (node (lf 1466419) (lf 1135043458626453624) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 9298239971626505338924) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664461525) (lf 8559919828922833928200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84122774184073) (lf 878296495806578716) (lf 8707746001783609655338) (lf 84122774184073)) (node (lf 2072763) (lf 1080947480969412632) (lf 2072763) (lf 2072763)) (node (lf 15101305041) (lf 131953878499386) (lf 15101305041) (lf 15101305041)) (node (lf 16980599005) (lf 7674737322161552801800) (lf 16980599005) (lf 16980599005))) (node (node (lf 1269911) (lf 954857689941966892) (lf 1098986069003108408) (lf 1269911)) (node (lf 12175256455500754599946) (lf 102265050841116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500738633) (lf 8265096221399022469198) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408145) (lf 1044912086343680012) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 8707854071681992327180) (lf 77978150488493595035746308)) (node (lf 319523) (lf 13087653934) (lf 9002947964452679057476) (lf 319523)) (node (lf 114912858300559) (lf 9298086840443081441308) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117020816129425576) (lf 9150593986731289870426) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 756688309476966532) (lf 3244369) (lf 9002920916466635718676) (lf 756688309476966532)) (node (lf 6862972516324592599178) (lf 16107462768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832804051) (lf 8855220876281263800364) (lf 14832804051) (lf 14832804051)) (node (lf 111225898279995991730552880) (lf 97862910672946) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1946329107) (lf 3539325) (lf 1062958370958917668) (lf 1946329107)) (node (lf 7852040213) (lf 92369177608216) (lf 7852040213) (lf 7852040213)) (node (lf 53332555817045) (lf 119858445107246) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781943) (lf 74770549080072) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 1008895937198424092) (lf 120952453529648) (lf 14698373275)) (node (lf 1663171) (lf 9150593950447406153752) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 963883575726948424) (lf 1892515) (lf 1892515)) (node (lf 974943) (lf 6567707499954620760076) (lf 974943) (lf 974943)))) (node (node (node (lf 1089541) (lf 3359023) (lf 8707610881700160389140) (lf 1089541)) (node (lf 100616656707719) (lf 981891933365026870) (lf 9003002008747719229510) (lf 100616656707719)) (node (lf 6510223439) (lf 94569274638376) (lf 6510223439) (lf 6510223439)) (node (lf 15772246187) (lf 1062924286098661384) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3490139) (lf 801731996492808228) (lf 13624369291)) (node (lf 11611234445) (lf 981901277938794580) (lf 11611234445) (lf 11611234445)) (node (lf 12618104422856248573974) (lf 981879282807144492) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986896947) (lf 945864779774967878) (lf 7986896947) (lf 7986896947))) (node (node (lf 7822122132367603810436) (lf 878294296514854936) (lf 1044956066809085988) (lf 7822122132367603810436)) (node (lf 135252212596902) (lf 9150359763266782461976) (lf 135252212596902) (lf 135252212596902)) (node (lf 123709890977949) (lf 9298276001523035996206) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018089) (lf 801715503818473480) (lf 17249018089) (lf 17249018089))) (node (node (lf 14832345243) (lf 107213658587176) (lf 945870276460675120) (lf 14832345243)) (node (lf 43435608825863) (lf 7822194192156302082076) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564517) (lf 117661569302606) (lf 7852564517) (lf 7852564517)) (node (lf 8658034785) (lf 909804095509135372) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 990873288056373268) (lf 13221666949)) (node (lf 57727649128487) (lf 963877535123947578) (lf 9003056058540317540434) (lf 57727649128487)) (node (lf 50033483997203) (lf 8264961092519480180776) (lf 50033483997203) (lf 50033483997203)) (node (lf 132507057823917) (lf 81370236256276) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 647183) (lf 3211625) (lf 3758489636) (lf 647183)) (node (lf 130853629116558) (lf 1117012567442522202) (lf 130853629116558) (lf 130853629116558)) (node (lf 15101239449) (lf 8265096202707324796972) (lf 15101239449) (lf 15101239449)) (node (lf 8389599349) (lf 1062977062656868447) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282159239) (lf 981891931351760920) (lf 8707908129171172032550) (lf 12282159239)) (node (lf 11585104751532957909034) (lf 9297978751853001097240) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778327) (lf 8265123229802647207990) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 945830694041878536) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 783720904101576748) (lf 9002893911361545863218) (lf 221207)) (node (lf 57729796874311) (lf 9297942725255005323292) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 138552827412566) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 801717702841729036) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 1044916484390191124) (lf 7305658333200028598407)) (node (lf 11342758024) (lf 123156241842248) (lf 11342758024) (lf 11342758024)) (node (lf 133605092909203) (lf 136350717116456) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194287) (lf 127550328922148) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389090458612383756) (lf 3539313) (lf 1098976173398310948) (lf 10035389090458612383756)) (node (lf 133603213631667) (lf 6715317487938654404632) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 7822239238048180518958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1117027414004498644) (lf 6124985639985762959368) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10805780629) (lf 878301993364799516) (lf 8560226092389193351210) (lf 10805780629)) (node (lf 1417373) (lf 116558433779736) (lf 1417373) (lf 1417373)) (node (lf 15101206689) (lf 8855392020763685584954) (lf 15101206689) (lf 15101206689)) (node (lf 17249050861) (lf 9002920909869565952008) (lf 17249050861) (lf 17249050861))) (node (node (lf 999887088542466190) (lf 981879287706239020) (lf 1098987168514752568) (lf 999887088542466190)) (node (lf 129207314800843) (lf 1008892084880998428) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205487820872) (lf 9298140911126400680014) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522833) (lf 7674728317161321299980) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 765693303332306964) (lf 1335429)) (node (lf 1466531) (lf 1008901984982138926) (lf 8707854102468317904964) (lf 1466531)) (node (lf 113813078204559) (lf 8855419025868775440412) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315742795) (lf 9298276029010826690656) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3162451) (lf 8707800032884510294036) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 16913031292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 7600878308063751618604) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419347177) (lf 108858027065400) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704458261) (lf 3441023) (lf 1044946171204288548) (lf 5704458261)) (node (lf 1387172460662915092) (lf 9297915701458217795608) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 51133398294557) (lf 138550143057966) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 936823494652755976) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237069837) (lf 1080971123422527516) (lf 891820483057057840) (lf 51129237069837)) (node (lf 11953868501719538221060) (lf 9298275989428408090648) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990851) (lf 1117009263874179144) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 7674512144379207122956) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 7453250299084138692628) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 1080971125167358006) (lf 9002956974950468698186) (lf 6715398561535624495238)) (node (lf 7583965257) (lf 8264916056523206393896) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930661) (lf 1004384090159480844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1946263557) (lf 3318163) (lf 1062940778772611108) (lf 1946263557)) (node (lf 129753983303820) (lf 1080980471888609364) (lf 129753983303820) (lf 129753983303820)) (node (lf 16577650887) (lf 1135001672419442732) (lf 16577650887) (lf 16577650887)) (node (lf 16443662547) (lf 1098987168514957382) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848893111279748) (lf 819744752580083736) (lf 1099005860212703268) (lf 954848893111279748)) (node (lf 3825655849) (lf 95667712540696) (lf 3825655849) (lf 3825655849)) (node (lf 139103322218709) (lf 1008906378532159542) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255332443) (lf 936823494652854280) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805813389) (lf 927848736896958504) (lf 1098992666072973360) (lf 10805813389)) (node (lf 98531217785703672605851654) (lf 9150359765465805717532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 136353267253326) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 1044912086343516172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 7231925398996240449556) (lf 4764803079)) (node (lf 31339370061861) (lf 1080966176089964602) (lf 9003074085033454960744) (lf 31339370061861)) (node (lf 102158438020456222141603906) (lf 837761894499958824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298240007368016167084) (lf 1004413777510744084) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222791) (lf 3178861) (lf 114354578391076) (lf 11745222791)) (node (lf 3288719401) (lf 1080987068958376032) (lf 3288719401) (lf 3288719401)) (node (lf 123159665344664) (lf 9150548925446248644652) (lf 123159665344664) (lf 123159665344664)) (node (lf 8389566549) (lf 630578717843881992) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 936842186350526506) (lf 1253401)) (node (lf 16845856947) (lf 8043618169236979400728) (lf 16845856947) (lf 16845856947)) (node (lf 1827031) (lf 9298239977124063477814) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227619436) (lf 1098953083654176776) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 516119) (lf 837764099630121004) (lf 9002956961756329164850) (lf 516119)) (node (lf 44535120437257) (lf 7822239228152575868956) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 138553095848026) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 990868890009862156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899020807) (lf 3244363) (lf 7674728321559367811092) (lf 4899020807)) (node (lf 127554691580040) (lf 138551552344136) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056095482002) (lf 8265123222106065813544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040911023) (lf 882798991828877354) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3375481) (lf 114354578456612) (lf 5570207763)) (node (lf 1089971177395601554) (lf 7600761203478323494936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 8855256906177794457646) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147479) (lf 7231790284410349322248) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 107212853280796) (lf 97860293378096) (lf 1269787)) (node (lf 516155) (lf 131951596797976) (lf 516155) (lf 516155)) (node (lf 876647) (lf 9150593969139103825978) (lf 876647) (lf 876647)) (node (lf 16980549853) (lf 8707800026287440527368) (lf 16980549853) (lf 16980549853))) (node (node (lf 6509830173) (lf 1080958479508570156) (lf 1062963868517138488) (lf 6509830173)) (node (lf 981897982089117834) (lf 113260167282716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751488355205487591464) (lf 9150666037728258162766) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424537) (lf 9002893890470824935436) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 909808493555646484) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1135014320159031342) (lf 9003074065242245660740) (lf 88255274378863047984037892)) (node (lf 8781650092566125297806) (lf 9298167905236374257692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960235) (lf 74773166325768) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3342675) (lf 8707809040083765051412) (lf 5033517067)) (node (lf 59926672416811) (lf 1008919577168183374) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443416773) (lf 8264961094718503436332) (lf 16443416773) (lf 16443416773)) (node (lf 9445818464107210014928) (lf 891820484734795844) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86321931657363) (lf 92369916026920) (lf 990906273405468708) (lf 86321931657363)) (node (lf 65424633159703) (lf 774702703623634968) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 8265096203806836424750) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872496543863466164280) (lf 1062924286098178056) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478164982626875817996) (lf 1135014318951071772) (lf 1044942872669356080) (lf 10478164982626875817996)) (node (lf 125908377182341) (lf 92369446043676) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 1117012562409111624) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 8707529812508821061644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 9002776801278559600660) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1135014320695902262) (lf 8707809073069113884752) (lf 8486322024707295297670)) (node (lf 131956429430990) (lf 783718698971414568) (lf 131956429430990) (lf 131956429430990)) (node (lf 13429734148749317144620) (lf 891789698409218060) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 774704907278172292) (lf 3473761) (lf 882798990016725028) (lf 774704907278172292)) (node (lf 91277957943850287122137102) (lf 1080981571400237142) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 123156845821996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315731) (lf 1062960569982378058) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 89620398800920) (lf 936839987327270950) (lf 3691175955)) (node (lf 66524279136297) (lf 9297942723055982067736) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008927827197329564) (lf 113261912113206) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980599003) (lf 1062924286098276360) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 1008898686447255592) (lf 1044956066809086000) (lf 121506572181645)) (node (lf 1035945575865442498) (lf 95667980976156) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1099008067021611204) (lf 123159530176596) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17248952545) (lf 765688905688498188) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 8560090972305744085012) (lf 10134560903)) (node (lf 57728185999397) (lf 1135014320964337722) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222074355730) (lf 1008898681950765096) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135039063399366828) (lf 1062930883168428052) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3288457225) (lf 3342701) (lf 129749620228132) (lf 3288457225)) (node (lf 62125695672361) (lf 1135030264486920288) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354475966616) (lf 8855446056262632734764) (lf 136354475966616) (lf 136354475966616)) (node (lf 139104664576213) (lf 7305541231908302716936) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330428900450345598996) (lf 1135014318682636312) (lf 9002812842170206535722) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 9297996766251510611992) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600452128) (lf 1080966172667084858) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 139105067245805) (lf 8117450172732132589576) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 11544059948) (lf 891820483057057848) (lf 1319067)) (node (lf 1663051) (lf 8855256896282189807644) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 136355548954736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 8707664920497642422284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4899282953) (lf 3359055) (lf 9002893894868871446548) (lf 4899282953)) (node (lf 32438747488267) (lf 14228414548) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995624981) (lf 9298239969427482083368) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129856946281) (lf 107758515421232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3539321) (lf 134148203675684) (lf 10403094675)) (node (lf 3825623061) (lf 8855139800492854706200) (lf 3825623061) (lf 3825623061)) (node (lf 138003407855771) (lf 8264979110216524578862) (lf 138003407855771) (lf 138003407855771)) (node (lf 7986667575) (lf 7748299118475156291592) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959644179) (lf 927848736091652124) (lf 1044932977064558640) (lf 3959644179)) (node (lf 2097312) (lf 8265069170114444247064) (lf 2097312) (lf 2097312)) (node (lf 1892581) (lf 13825065032) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 9002956938666584981512) (lf 1056887) (lf 1056887))) (node (node (lf 10805813401) (lf 1135001675037114412) (lf 1099008059235991608) (lf 10805813401)) (node (lf 1695823) (lf 123155772080156) (lf 1695823) (lf 1695823)) (node (lf 136904835915945) (lf 9150593983432754987092) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375389) (lf 8560199054298754662412) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 9002947933666353479692) (lf 90119)) (node (lf 1843361) (lf 878304193596047406) (lf 9002920942854914785348) (lf 1843361)) (node (lf 100949364644900102929432590) (lf 8043708243428550230044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621465828) (lf 9298167937122211463254) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 756688309476966532) (lf 3539279) (lf 7748542319452104507412) (lf 756688309476966532)) (node (lf 96218878664843) (lf 14631329882) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995510293) (lf 7822203208151649861676) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129454063665) (lf 127550328922160) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161436819) (lf 3416479) (lf 1098986069003108388) (lf 14161436819)) (node (lf 3825508373) (lf 6715371531134182948888) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 1080959575597318190) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880279) (lf 765686706262540296) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 981874339434151964) (lf 111055640920112) (lf 14698127515)) (node (lf 680003) (lf 8265123213309972791320) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 16107044936) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 666609713080860684) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335443) (lf 3162411) (lf 1062930883167944724) (lf 1335443)) (node (lf 100617059377319) (lf 927848737836482614) (lf 9002947965552190685254) (lf 100617059377319)) (node (lf 62127843434569) (lf 6715389554328785485864) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943787) (lf 945830694914506760) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3359067) (lf 9003056024455457079316) (lf 11476787339)) (node (lf 59926672416805) (lf 1135020366734786638) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002017000365523092) (lf 9150422824656682041388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011597586640) (lf 1062957271447494724) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 117108257235077) (lf 734172511369134104) (lf 1044950569250865188) (lf 117108257235077)) (node (lf 100617327796375) (lf 8043555118842196099096) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441811996) (lf 9298167915131978907694) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712130793) (lf 8707610875103090622472) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230805) (lf 837761900606865448) (lf 1098987168514752560) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 774704902646890524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 1135039055815114824) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 76969572335628) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 909808493555744788) (lf 13221568645)) (node (lf 57727112241189) (lf 927848738104918074) (lf 9003074071839315427408) (lf 57727112241189)) (node (lf 16107962577) (lf 819747495990444072) (lf 16107962577) (lf 16107962577)) (node (lf 132507057873069) (lf 1062926485121916940) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 94568470126724) (lf 3309923) (lf 1062942977795899428) (lf 94568470126724)) (node (lf 96218677297294) (lf 1080983764853276707) (lf 96218677297294) (lf 96218677297294)) (node (lf 15101255833) (lf 8855364991469339918380) (lf 15101255833) (lf 15101255833)) (node (lf 8121131123) (lf 1044956066809110620) (lf 8121131123) (lf 8121131123))) (node (node (lf 14429659287) (lf 954870333587488792) (lf 1044926379994841126) (lf 14429659287)) (node (lf 66524279021593) (lf 8264961083723387158552) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 8265069186607118663734) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 891787497708126216) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 1116999921246863400) (lf 1099008059235991600) (lf 270359)) (node (lf 44535120453701) (lf 8264925057125391384604) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 123159664394326) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 8560054939110678544396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 936830091722686484) (lf 11208417415)) (node (lf 57728185999369) (lf 116561319460936) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410819158163) (lf 116559507521576) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194347) (lf 111057050353700) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035244966473235529736) (lf 3457393) (lf 936846584397053988) (lf 10035244966473235529736)) (node (lf 3959873587) (lf 6198808653873847435288) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 9298276000423524368428) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298276040563618513108) (lf 8707493781512778776584) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268893333) (lf 783715955829489692) (lf 7674737340853250474026) (lf 10268893333)) (node (lf 12550774941) (lf 1116976278525247512) (lf 12550774941) (lf 12550774941)) (node (lf 17248821469) (lf 136351925076026) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 8560181037701221892104) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269903) (lf 954870334929666092) (lf 936857579513495608) (lf 1269903)) (node (lf 12175328513094792527882) (lf 8855274910680699322396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642313) (lf 8043744299713359953998) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 1062926485121597452) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 9003001976861882023948) (lf 1106053)) (node (lf 352291) (lf 954870335063883822) (lf 8117513256112264724548) (lf 352291)) (node (lf 131405666967751) (lf 8855392004271011168284) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117024664621465768) (lf 9150666044325327929434) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 92369178402950) (lf 3260753) (lf 7748569341049868779540) (lf 92369178402950)) (node (lf 8633913991695816810658) (lf 16107724912) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14295916741) (lf 9150368781461153497132) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107241) (lf 882803389875388466) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946361877) (lf 3359103) (lf 1098987168514752548) (lf 1946361877)) (node (lf 1387139474911428628) (lf 8264898033328603856920) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 68725987057755) (lf 123156980039726) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577650871) (lf 882780298319003656) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 1008892084880957468) (lf 127550328602672) (lf 8043618171440365453450)) (node (lf 1728707) (lf 9298167903037351002136) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1117005965339246664) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 7231790286609372577804) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 872488965) (lf 3408175) (lf 9002758786880050085908) (lf 872488965)) (node (lf 127005875314855) (lf 1008906383028650038) (lf 8707908146763358076998) (lf 127005875314855)) (node (lf 7583965263) (lf 7600833269868454576168) (lf 7583965263) (lf 7583965263)) (node (lf 9224444023324234301610) (lf 1098953083654234120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3244381) (lf 91263223513124) (lf 13624500363)) (node (lf 15906218155) (lf 1008922875703066708) (lf 15906218155) (lf 15906218155)) (node (lf 14430134471) (lf 1008900880974020652) (lf 14430134471) (lf 14430134471)) (node (lf 7718199347) (lf 990900776048754758) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848893111279762) (lf 774708756306296856) (lf 1062970465587003428) (lf 954848893111279762)) (node (lf 135252212596886) (lf 9297933715856727310360) (lf 135252212596886) (lf 135252212596886)) (node (lf 139103053766869) (lf 102266795671606) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284712) (lf 74770549178376) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223348365) (lf 11275624488) (lf 990906273405468720) (lf 88521223348365)) (node (lf 47833655336967) (lf 8043555121041219354652) (lf 47833655336967) (lf 47833655336967)) (node (lf 6778560549) (lf 119860592590926) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 936825693676011532) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 882786900221427845) (lf 3473723) (lf 1062930883168043028) (lf 882786900221427845)) (node (lf 31338833174537) (lf 981891933633462330) (lf 9003074072938827055186) (lf 31338833174537)) (node (lf 63228026216531) (lf 8855256902879259574312) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104396091565) (lf 882786897200971796) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301985295) (lf 3228009) (lf 107756703318052) (lf 5301985295)) (node (lf 26941189365801) (lf 1135026963804553306) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711852185) (lf 8855392013067104190508) (lf 16711852185) (lf 16711852185)) (node (lf 8121131109) (lf 5460866824533992112136) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 1008895936929988632) (lf 9003074048749571244070) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 837753098406936600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 8855446061760190873654) (lf 778319) (lf 778319)) (node (lf 68727732019293) (lf 990866690986672136) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 221199) (lf 878297596391964716) (lf 9002902918560800620594) (lf 221199)) (node (lf 44535120453641) (lf 819740898920677404) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 123159932829786) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 76969572433932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3457353) (lf 1098959680723943444) (lf 1122313)) (node (lf 15570641062) (lf 123158389325896) (lf 15570641062) (lf 15570641062)) (node (lf 8929206034056162730178) (lf 138549740404776) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 129749620613156) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090458612383752) (lf 3277173) (lf 107756703383588) (lf 10035389090458612383752)) (node (lf 133602945163411) (lf 6862891440528599253016) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 7896026214343152943150) (lf 121510733439179) (lf 121510733439179)) (node (lf 1135041812513980628) (lf 6272559592575707807752) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10268876937) (lf 837759151358033948) (lf 8707800044979138199594) (lf 10268876937)) (node (lf 2072749) (lf 117657945423896) (lf 2072749) (lf 2072749)) (node (lf 9445746397716005126304) (lf 8265105217603160948794) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050845) (lf 7748569334452799012872) (lf 17249050845) (lf 17249050845))) (node (node (lf 1318945) (lf 981891932693938220) (lf 1098989367538040888) (lf 1318945)) (node (lf 120410416439435) (lf 1080949679992668188) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487820840) (lf 8855446074954330406990) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326229) (lf 7748515293456293724172) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 81367081975828) (lf 1597573)) (node (lf 3020234789) (lf 1008913530592428078) (lf 9003002007648207601732) (lf 3020234789)) (node (lf 131405532717199) (lf 9298140883638609985564) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742763) (lf 9298276037806919712880) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3195219) (lf 9002947938064399990804) (lf 5033271307)) (node (lf 1417261) (lf 954876383787122766) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 7822239236948668891180) (lf 14832804037) (lf 14832804037)) (node (lf 132507057856721) (lf 115455096930360) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1946329093) (lf 3506559) (lf 1062960569982205988) (lf 1946329093)) (node (lf 1499191) (lf 6420241640352802766872) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 8043708253324154880046) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515496) (lf 945830694041714696) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51129237020685) (lf 1116982328255512604) (lf 936856480001851440) (lf 51129237020685)) (node (lf 11953940559313576148996) (lf 6346436651858344083484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990819) (lf 1135023662652096584) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 7748299120674179547148) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 8117333085738890510356) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 1116992774085738550) (lf 9003002010946742485066) (lf 8486322024707362447522)) (node (lf 7584096337) (lf 8855211866882985787432) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930605) (lf 76972189581324) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3020136461) (lf 3375457) (lf 93461709930532) (lf 3020136461)) (node (lf 1433647) (lf 981902379597906006) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 113261241024556) (lf 14430036119) (lf 14430036119)) (node (lf 16443662515) (lf 945866978798223434) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 878301993096364056) (lf 1099008059235991588) (lf 1237015)) (node (lf 3825655833) (lf 8264925054926368129048) (lf 3825655833) (lf 3825655833)) (node (lf 123709890928797) (lf 1080963973643829302) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255135803) (lf 945830694041813000) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 954870334661230632) (lf 990907372917112880) (lf 121506840682637)) (node (lf 98531217821732469624815622) (lf 9297933718055750565916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 138552290541646) (lf 16443613413) (lf 16443613413)) (node (lf 2105597) (lf 1062926485121433612) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 7305712375291212873748) (lf 2617434119)) (node (lf 26940786647049) (lf 1116994973108994106) (lf 26940786647049) (lf 26940786647049)) (node (lf 102157552558725185994768402) (lf 102265856147496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1080994218402152620) (lf 945837291984273428) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892706439) (lf 3195245) (lf 115454224236580) (lf 13892706439)) (node (lf 62125695688745) (lf 1117015863829921888) (lf 62125695688745) (lf 62125695688745)) (node (lf 1117015867253227672) (lf 8265123224305089069100) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 112434676557187077582389332) (lf 6567671468958578475016) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 31337759285257) (lf 1116999920173121560) (lf 990885382684278826) (lf 31337759285257)) (node (lf 12550758555) (lf 8264979098121896673304) (lf 12550758555) (lf 12550758555)) (node (lf 1827023) (lf 9298276005921082507318) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619420) (lf 7305793433487435923464) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 778263) (lf 878304193461829676) (lf 9003001997752602951730) (lf 778263)) (node (lf 57729259970569) (lf 7896026204447548293148) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 131956428636256) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 1044912086343614476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1677795333) (lf 3260747) (lf 7748515297854340235284) (lf 1677795333)) (node (lf 15570641032) (lf 13825761358) (lf 15570641032) (lf 15570641032)) (node (lf 1744981) (lf 8855419032465845207080) (lf 1744981) (lf 1744981)) (node (lf 16040714415) (lf 909820589593149482) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570224147) (lf 3424633) (lf 120952453529636) (lf 5570224147)) (node (lf 1089973376418857106) (lf 7895909108658213191704) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139035) (lf 9150404811357684154414) (lf 138003542139035) (lf 138003542139035)) (node (lf 8121147447) (lf 7305577260705321746440) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 10940022812) (lf 882803388063301680) (lf 1946378259)) (node (lf 516151) (lf 136349643374616) (lf 516151) (lf 516151)) (node (lf 942183) (lf 9298167921729048674362) (lf 942183) (lf 942183)) (node (lf 16980484317) (lf 9002947931467330224136) (lf 16980484317) (lf 16980484317))) (node (node (lf 270361) (lf 1080971124496269356) (lf 1098992666072973368) (lf 270361)) (node (lf 1053955576127045770) (lf 116558702215196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205353373736) (lf 8265123246295321624660) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473689) (lf 7674737324360576057356) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 936830091722522644) (lf 1597575)) (node (lf 1368103) (lf 878304194132918326) (lf 9002920943954426413126) (lf 1368103)) (node (lf 8781650092566125265038) (lf 9150666010240467468316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846266603) (lf 122604673761288) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3359063) (lf 9002956945263654748180) (lf 9597722763)) (node (lf 24741897609229) (lf 1008919579315667022) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295802005) (lf 8855256905078282829868) (lf 14295802005) (lf 14295802005)) (node (lf 1153054011731837160) (lf 909834883244310596) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235091) (lf 94568939282476) (lf 1044949469739221028) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 94568200896536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 9298113871936450363438) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872528070710259417144) (lf 1098953083654012936) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10478164980977407000588) (lf 774711505823563816) (lf 1062957271447273520) (lf 10478164980977407000588)) (node (lf 125358554259650) (lf 8855193845887406506012) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852597349) (lf 1080987063388209224) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 9002677717688710758412) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 801722100888240148) (lf 4630683653)) (node (lf 1384489) (lf 107214866546746) (lf 9002956978249003581520) (lf 1384489)) (node (lf 15034097870) (lf 95668786282536) (lf 15034097870) (lf 15034097870)) (node (lf 13429788193594314407980) (lf 909804096918732812) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 85771370446980) (lf 3490145) (lf 891806189405683748) (lf 85771370446980)) (node (lf 91277957943849737030778894) (lf 1117010368419266646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101255893) (lf 131952938975276) (lf 15101255893) (lf 15101255893)) (node (lf 16846315699) (lf 1098992666072973375) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 107212584845336) (lf 1044926379994775590) (lf 5838921751)) (node (lf 66524279136281) (lf 6863008534118911098904) (lf 66524279136281) (lf 66524279136281)) (node (lf 9298167940976811344028) (lf 123157516910646) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598971) (lf 1098953083654111240) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345237) (lf 1008913530189774888) (lf 1062970465587003440) (lf 14832345237)) (node (lf 963883583311200390) (lf 7600842270470639566876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 131955623329876) (lf 1892455) (lf 1892455)) (node (lf 2105585) (lf 765688906225369100) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 8707664924895688933396) (lf 11208302727)) (node (lf 57727112224777) (lf 589859) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953392339) (lf 1080956277062434856) (lf 120410953392339) (lf 120410953392339)) (node (lf 1957999) (lf 1098959680724262932) (lf 1957999) (lf 1957999))) (node (node (lf 3288440841) (lf 3285391) (lf 134148203610148) (lf 3288440841)) (node (lf 7583703085) (lf 1117024659922944112) (lf 7583703085) (lf 7583703085)) (node (lf 1794139) (lf 9150593961442522431532) (lf 1794139) (lf 1794139)) (node (lf 139104933028069) (lf 7674476113383164837896) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428896601853558792) (lf 756694358065217564) (lf 936842186350592042) (lf 10330428896601853558792)) (node (lf 1126002723126591642) (lf 10201137176) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976450695200) (lf 1116994970222919738) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599029) (lf 8560172030501967134728) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319063) (lf 13087637548) (lf 936856480001851448) (lf 1319063)) (node (lf 58829979639883) (lf 9150404801462079504412) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 138554572243056) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 9002812825677532119052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 7453376399873705295892) (lf 40134926082057)) (node (lf 58827831894059) (lf 14228676692) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 6715398563727063498796) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722695761) (lf 108858027065392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3187075) (lf 891820483057057828) (lf 12013707411)) (node (lf 7852204083) (lf 9150287705672744402968) (lf 7852204083) (lf 7852204083)) (node (lf 138003407790235) (lf 8855274920576303972398) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130803) (lf 8117233999950018412552) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 954852741669879836) (lf 1062947375842476080) (lf 6107389979)) (node (lf 1597507) (lf 8855364980474223640600) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 14227767368) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 8560280116893024223240) (lf 1056879) (lf 1056879))) (node (node (lf 1319069) (lf 1135014320024813612) (lf 7674737355146901635140) (lf 1319069)) (node (lf 44535523139655) (lf 131951865233436) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803301) (lf 9298167936022699835476) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 9002920912068589207564) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p35093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84c14942f1842a0bc217ac21505e911d61c78474846b084411a43c387160f0a25ec555097949ce068927285f3085417c42f3842a0bca17bc21505ed0a561098294878b0e2c1e243c187160f021dec38b07790efe1c583be87ef0e341fb43f9871a0fe2239c38f08e514262a985088a0b154c28245038aa6140a283c5530a0d15be2a8856ea66b084c99a538b80964a12252c04d09494e262d986e8a70f05749c2c8bb0feb23e43fa527583e602dc93a81cf03314e0e11a823b0baa0b2a9c0c66d05954dfe25086eaa6fb16cc304937b8b121ba2412c8f91049210e47c8842a6f3018c0f653778cda1a7a9bac0791e5d4dce2ec85d10e5d4dc6322864b0b314dbe06a80d100550e661c08398a6db162c00f8238a6d71c149b4c145065d11c61c78470a6cf05e40cd520f8906483a450c7ad0a9a4d7c22588a71152244448388b71142157c0e384aaa6cb16c430653638f5a146c9a9936183ea230c0cd880790ae201a9afc17f0e6e112c27545638a92158a1d2c04707494d762e8860ca6b719a43338598a6b3051419553578e2e4d5645d88f791f223da9a9c54903ea146c2af53518ba218229a7d0a3242e120492544718d8211c29a6d1a120a212048dd4471820e11c29a5c9c700f2255a9a4c38d0c5a16629a3c1dd03ca05ca415c85510554d160808472a687005c00f8086a683017c11d533f8bb217543d0533d83fa05ca99dc38f020211c2973c7b325cd4ce61c784708fb322d43ec5337808a05bc046529b8716173c1e048c9a34e46ac1ff91b4905b481490383ff24191f5610885d1046d1ab694d882c8b8f032c15e431b8b8e1ab418d857b044a1f5446453358c5a02bc14953338f4a1b343ab533185924cbe33a86710b310e561c08394a65b083c04a8282a6572fac05b8ca8a6531f041be5327866e0ce45bb528f854602549475325a64a3cbc0708fcea64b038c0728ed8a6471acc35b835ea51f0e1430d928f263d4c8601d931ca63f083c04e8282a63b169c1cd4861916a218298dc5b70ee61ba298cc775262f126437547ef90c621543f753158b0e16243a552798bb649e2989c11903354c462d885d122794c3e331837905b2032c15d48e3920a241c471530d8cc618dc345525b8a921ebc21b8560817702ec92d806300554c2e1c085a7072d4c267ac86851e614c1e867868522014c1689e87b10f414c0e04e8280a43b4c0c2d685a924394c0e88285a5220d0c8e1bb8322a60300d41cb42ef80560524177832ea5ff02941fa52fd8aaa053c015818303d94bee488882ca5f322e497bc9070ffd44f639d87390b3132ee2888cba818f435489e82451e69030e0618011018d08e61088238a5eb02941fb5279842249e2979c7bb06f94bc62d986e10c110b5e33182d70d1910762ab80d908394bbe05283f8a5db1d042328504917f230445f52eb8e6e05fc1a752e98e8e4b9e33387a0a5cb154c3a487a0874701341d152e3840e0df2970c6b10b321c0437652cd8af64b3432052df8b9201641db47d7902a24043eb52dd8cda1a8a96dc15501014b6639f87a0a5af1ecc3bc52d591b2205a969c89f12221fc2968c25f24cd4b3e2c1857d07814b3646a88ff11894b2e30a863ca593207c46a52c790ba236647988d8a58b06d405e52c38e1e0544197487190e223fc42c52c18cf6110295fc87111fe204a10ec03b041e0a7c2d7821ca57b05ac0b281eca57716ac01f848b07354ae634a868f0f414ade35f874905ed4ad60fa81db0abe202448888b6a56702e443888ff0fb94ac60b0871f255f1fe446088faa55b128409752ab8cd61a8a954c1e103be0b343ce8330a54f19b416652a586ee04e437b83250e3e20fc48888f4826b1cf4282412f826a004c09752a1a5420a9c1528ee6a5433b441548f1c8123028c05e408f8122003c04746a78c0e190e393872d0f4118fe1c692a08ae7190c2b9863e8d431a843ca86a6a547185432052a18c5a02bc1fb529f8aea17c207dc0fd01f607b220ec67708394a4e2ab86770841496e0d181af017607b407d8211017e00ac0d181af24b5001600280032525208e2ab841c8fab1f54411486b916a21aa94ec78f0d1a243c94dc91111c1219647f88708f8b1f1443244a587121292413c8ff104d4a6643388729137051c0f647cf8f9e226a94bc005000223362e083b48f931f2446648678f92219a94ac389093e0e82949c61507cd4a4643a88f311314a3e1f387d310514a36320928b90e223fc46a44a58b761292942c3890b6a0e8a252c4a5074921e601a8033005e00b494292831f511f4e3e98878a513127c943c38907494a167d485b51f69207e47f881ea5070e241d152818202124c09947e9917a197647487e8829f052c0a7802a8cb319742bf8658829305340a4802aa4ff050c0a0802aa4fb1cf40c38504a4f71a8c2d886a4a4f301ac11d527781fe0bd293ac0b701cd49ce3ca86f1850e0b2a375c6f10b021baa8accfc91f7a0aac8ac4fc9854e0a9414c8fc8a4e33e8c86e82a3216d49be89b90df05523ee2936c2ab054e3f6a935c59f0e2a1b5a934c211003e162c11e526784160872931ca8708962a02930d26124c6499621b8d84a4c710c42138db0a4c3375c2198d86a4bf1e5c92ec06324b7019c0f643a780960e9a92cc0490265495e92b9259005e00cc7c35259a4ae3bac01c8ecea4af00c401b803d1da1) (ReplayFast.packedGroup 6 0x12405e47ff8a3a1ffaa2fc37510921f441a7813705ca0cbaa2ec17b09d5516e0f38506a8b3101c20285c1283e0fa2a2bc227059a07ac198545584420cd489d53af81b24eba0bbc10d02ed514e19b9406a8a31f2442d544f80de087c2ef8274a82b0804a0a544d808a4d7c015544ba6be021aa24d39b2725511e02383a0a88b193c35154438afe163c3765441914622ea9d8d3b1080922a645488b8a87f033407653d98f6a4f62a1ec66b282150ee44f9439916e158aa1bc183030a00aaa1ac21f04e950ce09c816090171974405543191c21a2a9d1c5e900fa4e8aa17d3ff01dd50b62b1938502c5508e33180cb116e22f497d865d11ce4c3ca1180eca8571f8446e54298e0e1e82a13c66508091aee35d87a0a84b199415d542385461a2aa10c7c91029507e3e9880ca83b00ec05c541b80c202229d8d3b101d9506628e87a90ac10b5e45e88e70cba22dc97d82e10196198c16b85c704a603baa0bc1790e660d42a0ac7bd0add504e311828e9f8b0a947e2489b8aaa226aa08c7bf0d4921be43788bca81f048c08e802aa81b228c256540b8f824c32a04c07b01dd501e0fd807b280b158c9c28160a73b1ebc9ce925aa7ef02dc9fb540380960e82a00c2c7059a19c414953ff8fea1f9a9fed2f7117215729efc55527bd4fee40e8862a7f31fa42b153f785be032c13d80ed261e4fd697d87e2a7e707ac0b953f18e9214220bbc17703354fbe3268598a7db0eac37e93eb827e12b29e5c66127954fa67d78fc505323f4a9f3c049017d24363ac8807900e24329f2c2ab1f894f8e0a28330a7c34e742b053df8e1e1e829eec5d104714f6e2dc839ea7b3080429c856ea7af061c28353d58bb60f0a9e9d2d50c814eee9dd868aa7731ccc480866304f6238497d884927720aea9e8c8eb0d194f3e0c687490a0d4f36088819aa797033420253c98cba03ba9e3c5b30c194f160bc819ca787029406253c18cc20eac20353bf83364ef697b87f2a7774ecc2b153b9839e0d429dbd35f01154ed60bd8731089613aa9d9c8bf11d523b647680eea76321f43f153af8cee0b2a9d6c4bf07854eae33282bca753173c30653a78c620ad29d2c5b5073d4e8e07788ed0d19200e32e8802a7431f3c42f539fa7264e763ac939b91de22e29ccd25b272f1fa407753958fa222da9c1c1ff06f94d7e02d805d03d94c76006880ca62316c4304530d84060df2981c1db11894c06076868b11db1fb447652e78cd6107a971c66b0d394b1606680eea56b1ea428e9392a54b11fc82149199dd6120c78f49178c6e02dc7ec491591ce1a2a489c85311852446424834e921f041c36082f68177012405d49078a924ad2482c2112705228637a88a08637083418d455f8f5a157a480c7a7261923fe19f92a491f3152c9af473b8e764b9a2e3c3790b8d23ce108931091d30e0498e48cd87024c02460c61b260522d63df86a2915b1ef497143838706233242bc04325890aee1bc82ba8507083c1414281841e0a021f5c38507d515862a4856087630e0c1d843b787060eda192c3770649089610682248447083411142bd86f20af21f3c38507cd0c861bb8320863f0ddc18f434d86ea0d3215fc379057d0e5e1c0839687270e041c9439b87020e6a22cc38708b10ece1c183b2876b0e0c1da4455870e115222ec38708b9115e1c3845689db152c27644058a9e1012404c8571011214e42b8852908f215c42347ed90ae1fb20edc8c103b520164608804910b23044424855918222b23f5c8c10fd51fe646087f8903b215440e47e190aa1f823edc8550fb5003645a800c916722d44594891916a22423efc8b50fbd239e47488e6910723a4441486f91d221ba418c8e9106120ee47c883a914723e445148ef920e2412454c9071151212e483884a9073241c41c480f9222203a3e8c9110fa1229e48888a6913f244444f487d922221f2424c911109120fe488883e91bf237c47748b191be22c20c0c8f3030122be47988ae911b23cc446487591e621d241ac8f31069222e480888a8af723fc2bd47c391fe1f0a44ac8ff11291e3e48c878e918f244c3c748c5922e1e3a408c9150f1d203e487878e8af723142bd480d918e15ea0edc80f03b5202e40681da901320440ed47fb9016076a3e8c80903b506063fd8180801b1f4400647cd8f9a00323e5c7cb00191f1e3e3800c8f871f0c00647ff83ea15242b088b9120e1ffc0bc819b120a1ccc3ab88b712222124182834e89470134251928686970dd41a5434f86ea0d3a1a8c37506a113ae2a584ea8957153425544ad8a9a12b2203c54f080d0f961c283e487d30e141f443e3870a0f8a22dc38708b54e4e2a4855e8ab715242ad455d8a9215721d2c389074904d62a98134a653081c994534184224d021d3c389074d4d261099348a68b0e3c9a2525b83f6496a98fc61b263d4bfe1c692fea5df0e3497752bb87024aea9c8c061259d4ade10a92b6a5d70dd497552f5871a4bd296fc38325bd0e8e1c483a2a5db154c976538f80964a0a944c5b5251149f6299927ca52b013494a44218aae1082146c21305190a461098290851f084c147538d871a0e9a280c5530a010e861c483a0873f0e241cf43fb871a0fea1fac38d07e90fce1c683f2a4ef085493b441b8aae106a20cc5570831107e2ab841e88df0e3c237423b842208ea11bc211046d08f6108823c8527)) (q (ReplayFast.packedGroup 6 0xaac12f9267060e204c4328895060245ac003805523da0f041e183fd0952116422b857909be0fe41f391eea2d722543e2802d0026004400783870f86025404b95b705ee35fc1e8916b078612a422b84df07f247ba8b5c35322d556de008800f23a20fe41fb84df07fa115c25483c3239e56d61e88382ab6341b4ad895b3a26a0c1c8fd55b1861a0c2c87c506da14e4094184906ca9af1c3ca6b55af8afe15f420483c12b5b00641fb528d812e185494683e6ab5700e40198edaab534e841cd55a78482499aad2c4ef2689568e01080c0ab4303e4357845aab3f554c462559d8b6e1bbaacdc6210cb556662e79540ab2f207c11155958c2e18f2ac9c01901815536021954cab23004c01080beaae716c4ab9558f82de023aac6c2ab24cd562e27083e8ab130f642e080550be210bc1da5587a5aa18f2ac2c5c10cfe0f342f855838d0e17c2abfd57f10254a661ff800525324a5aa15c5c10be14a8e05c942b2545560602f956caaff21941f3557d90521f7ca95557b85b218f2abcc6a30c0d55de2c78294aaeb1cac30355738d2e181aab8c5870cb555be2c38652aadb0114ab5c16f011155a609d94cf2acf4abc0ae46ad85b252a435685c6aacb16dc3b886e6aac7015404053178ee24c5aab0c58f0dd1557e1fb83fd07694ec62b284468cfb17041e880551026206c40a87c50fb21f241c180810be207dc06686810cfa4ec2aaec62d015e0a52aadc6810be1556630d83e6aaaf161c1fb55558c264bd23ebc7d724cd554e2a780cf03b51f1e43387c6a5830ff496055518bb601ac11e554f8c424bbaaa6c0892a97006405f5549895e0f0aaa3c09710361f7c05c5545881218fa1d8c5c10761550e27792eeaa8312bca9fc061078554f604e861b07d154ee04b80b8aa7316ec1cf55378d6a1b9aa9ac6210ca554ce2da9518a5130134944553191b218eaa97c59d0d0218f2a96c6b705e554ae04a80b8aa5315942a2552788ee0e7aa92c5b30dd9548e051828caa430f442e08055076d4cee257933aaa3f12bca8ec5cf0785546e2dd849d074954660239282aa2f1fa4a7954a98cc652a2a8ac3750e66203aa89c04107264fee9fd9266aa2342f41e490be88db16241e0846caa1f084c10882c888db11b425e550d8f7e4c32a85c7b90c0a1a7a35dc6bf0d750c8637b82e706720c82a84c7330eb1541e83391f7061a43d2a82c565087d1bc6015936f0de1540e16582cd051208ac2cc55018dea1c5aa7fc663086a0b643465427819e509aa7ec7930f3a1a7aa49c6f5027612b2452c50f0e621ea40fa94832831220e0fd80cd2926158a3bfc0cd114a227c44188b7080e1dfca7954fb831a1d2428254858f525212a7cc1f900f610cca1654f782f21ccc1a75471840e51c2a7ac7a90a1e15820c9c1f3116e22f43e8865d032603a2a1fc1fb085a50faa79c1fb0866158aa78c363280153be28e819ca9db04ec37a84aaa9d7212c46354e9a34a0f2c8ce51c3a3863e0c12b9132a9cf096c86d539ba7361d6aa72d4e529ce43e412b918ea9cf099412f90cca9cb3cbc7a882591e19211e2b194e5108e230aa65c33f2995539619f81390dee0c92a71d4e305560aa486d54e39fae0a9c7da54e1a9c23f3c1538fa6a9c30aac15490cca9bf3f9c15290faa9bb44cc8e182a52021536ea6c8cdb0a222edaa6cc50f0a3a2ebaa6bc151097953562878b00a9a71cc49f054d183f20582a67c6f50e35533609c813b1931532e09c94c4a993117c26d512f855244baa63cb790a3a2bcaa62c7ad280b07e4a024d8fa98a36942178d8ea98b10a421a8df4a86701eca1954c38cee036420f54c1814652fe3118290a97b10cc6c454bb9bb252e621b8ddca96f1adc376543185b602dc7d1482f8e6e20ba308c80f2861183e307857d0c2152d606681f3085a52b6a0c93f98fd203b23e6c0d504620b3208fc11f024e00aa175c2eb05d21f343e7845a9017202c076539583f64fe407747fb808602f206ec54902764e542b140db82f20dd40f980dd0332036c06f87fb0fea056206ec8010ffa1fd43e880dd02b1245e48b94ad1bb952ce2db86e8a8ff19dca3f54b180f60582a57c62b052552b6994874d1bb210dca56836d0cb2330431b8447236552b616f836d198152ae0cd81cd02b1527608781f10335245e6ee874d293a0d840618659122e0b7c66049179802245c66054a985b21a2aa53c2d9179552766ee93292939529608794a385ce519e3998179069e519c0cd54a186063cfaa4fcdd90a3a3002a4ecdd9086e359c3d387ff1801526e3d487fea9331e6495b832ea92f01140445495a6be0222a49c4052923220c45e548f85ce4baaa46c51903f252123c7c13f0f1d522e15280e8a91303fc178548785c20b7c61c5485a726520e9cd87568f1f15341ba86fd05ce0c8c423878ea7c31ea49f05481871e0e34281547f81b20b32417c27b261e20bc1a8547d83a603baa29c43328a551ee20e9335275d51e632e819501d151de00d812aa8eb1b5408c90a2a77b4ef40cc53018f4e07cc31b80b726015036a068880a8e706240f654718f8215baa37c7910f2a141ca36c1e7104551ae1be87930f2a515aa34c8070339519e4028850905f212c417490d82f21ccc486819ca7ff058c9ff80e8a73b1fd43fd49158c6e0b7c21b87a924b64e7445e87851229519602985c32639518e4038756a8c3) (q (ReplayFast.packedGroup 6 0x994aad491980b2088a357c6af1231407604b958a9f23212c1a74eeb853e3caa357c04d008e1aba71ace3506060c147754e359de20c3478546af8d5e3bac1858f0c8d5f0c343574a5f8af2116a48cc0471e3e01348f78f0290db1ddc3ed482b80120e7a3f0c73d0a011f6e31182af0cb51f4e31186568c771c2c2cc44538c420fda21ec62d07f10ebe2ce95850173508493340098096011c026802d0026004400785bb0b720e742da83af0012120c05c91ef123102e60078011002600b400480b9090647f205cc00f0022004c016800908fa120cad9863b226e44c4937857f0b3602e488c83f707fa10f413290de887b166c21e95af0aca443c2e083d12b921f1446584530be110f607091228173185405c87dd0fc2219446e95c7214218f41fe91230cf6159421e40b9812e038405c9123032254142b2854507fa1d34946463b801e0044009802d001218ec24180df238d18ee0078011002600b400484832b66097c2cd82ab24ce204c3e288650c7519f630a95c7258218f231dc48308fa15fc31d83f707fa572406f867d2b5e469a31dc67d0c761f1e06f91c08cfb037c07091b48c77037ca8291ab07fa571a004c00920d9113626e889d0f721e82004c82b0b0215fc2cd857d0012113433e863b2052423412f82ab07ee499c1fe88130f8a5724841840901c2425a31dc57f0b3615f431d901d07ee297c3e383fd08f6408c43687d30fb6235252fc265202d21b61fe88cb0fb71f14ae4901b0812038480f47d38b361f4c80f95af0aca406c1e880552b9256e443687130fb64b6c26e47d387b219fc2b986cb0bed18ee12f82ab24ce204c40b881511b21f243e9863b01c2421231dc47b21121f142b28a5f20fe0f041e18411096e18ec340904694f714ec0c385448c7742242248a7b1c6a18ec3a6853b0a8a39560c3850894f7422453d863b1c6b15d42f7871520c929ee72a874d0a76151427b81b903d9297eae483fd2a091f4e1fb825f0556499c40987c507fa57243e99044913b137438184d48fa7038420480df209119f6854902721161f4c1fb881307fa1f14ae490810812038484a444d889a42a4813889d0c3640ec2f0867c913b1f4c409886504161aac04b83870af6170484083c107fa0f9a3e9c25f0fa619f6181905e889b19f4814847b2046113443d88650fc2235430a80970f8e428432080b9203e1d340c895288f8f0aa480b444d8c2a025c1c395c707d20ff4225844d0782406c2e083d100aa0edc52f87c68cfb185404b825f0556499c409881b102e21943ef88d92b8e0fa407080b90c7a19041fe84df0a26064433d874d0882150c84840098afe166c2be83871f3a3e1c7cf820b04be1aac44e847b1026206c40b88151f321f143ec88d90f9200247c885c12b1215ec30a867c801329ec44a86ab04be38d41e083c3095212dc8318f9307f213d4204841509be07b47ca845d0ad20f6433f80090bee0204389815509b9418e1fe889510ca1aac30a90a11f2a418c26f83eb00161172850c6150cfe18f2831c5650a761d3431d84538cf6111a1d7c57f0b3615f401680130022003c1c395b1075e20ac2298f9d1f0e3e7c10586ab113a204c3e28865112a418c7c986150af617047c883c107860ff4254845900160f9a831c3f907ee137c1fe84552b9212a41e18f9094f70a9c7c5489d84be16042cd830324ce3e3415085e11f11114e2c0857f0b3615f422990a9204e2274adf9080913b097c35583c107860ff4254830320be1f4c53d88132116225444e83f894f7025c12f87d3102621946bf83d9212a0f9426f84e12b7a42823e9d267053e40ec2f0c35305ed114e2bf859b0afa0e1cadb84532052407c35595bf20360f041e195af07fa12a480e86152b8e35fc53d88770fa6237c3e7880d08aa178c26f84e10dae3704811874d098a14ea229d5b704be0aac93388130f8a418c84b8453211a0fdc20483fd2b92420a229c25f0556499c40b88d9102621941058387012e18548b585e108a60fa2831c25f0556499c40b88d91026082c1c386ab20c656d42f0c6150af618f42f08d7eab7b159429d853d06d60bdaadac0df208d418e355825f0556499c40988950f8a0fe41fb84df07fa116c22a800909520f0cada9062a1cb1d4429050638612418a822c0df2089227626f845490573bac78186af86123bca1d7c5810afe166c2be802d0026004400780f50d5e1aac872830d1e3a3b441d7889d10560c1478582f706920d4c9968f06875f0e1c22c845b0952137c1e183f91e223c4c2e080970c2a35fc53d83af26394396ade95c1061a1aac07a95c3060a15f4ae2889910ea4392ae4c5c107a201541da50e5ab6e439c2be8d7f07a2438c1e095af07fa4394ae3c0970c2a0f9aae2c45909520f0cadf90e2ab870c1487555c18afa0c3435580f50b020c2c17b95c1113a116425483c32b7e43c2ae0c349105643ec996835321754cb630b82a3265956fe1e88d7eab7b0c34addc30b1f4d1abe35791fcab7317041e885f2a3fb3ee41838fe88d5f1abc89b830723f91abe3578f1f23df0c1c7aa516b812e1f0c03a8d7e8d5f16042bf859b0afa004c007916b2b6e448c07a8d7f07a2443c1e083c308120ff42549119012e18541f388770f9e116435791ef21d956de1ec8d7ea3df0ff417b834906a64324070928f2246102488c516b81ea00b4008800f0416) (ReplayFast.packedGroup 6 0x4a3c86256a3a26644341e49104ad435a343ca932906fa5a3c1019307081e023cb3b969100f61a0478d50ad860a42b2b4fc1bb01855a6e170969aacb30124b2c52df85b201ec58b4cb5a2463c5436680df196a59a47d7486b904221ac96f5681ad022c72b4ed65f0cee1102b4dc2d918495a36b4d86852d195a6e899868722415a6624b9402ad2f103c03583c0ad2b0284062c1a901895a4e25f83bcad2344ccb3d8f1cad1f498422296852d1b1a0488f568b85b22c5ab44c2d918fd59260089648ad0f0ae458b5685a4c2111489050f1a1de3c3487a84450cee103c87883cb2cbd4c1e1708c2aa2133c5498383cb22115a0e1e590f0acfb30bcb3e8c2a90df21bc2b15681996623fc648567f86ae02aca00567d875630cab3dc3d1221959e63d695bcacef0b845815675837e04bab39c0a3058d59c6087966fa70e158ab36c36505ed59ae0ae81cd033159a61b880c2accf0d149868b2aaccb03ec095520387a20f5c9015663a3ea1c54923566186fa06d4061565f85b23202b2ec2d9191d596e80280df1ee959660dd812b004202f2b2bc1c1018556f6ade8562acab05441138330975b04545d654eba9d6158ab29c6f70e3d53ae45d86f729d55946030929aac9f4d542b146898f561bdc344871f11cb23dc472564d917a239c344564b81460302b24c0190111591e02180c0ac8b01841e0505fa0be0e5a9c8c40f272158fe2bf857d2c7d590e40788f50e35590616c85f0ac7f0b0c11c963d80320a42af1c2c3051d060e0c181088177084405d46f1aa1e1bc2a81d32f2a0550b60fc942c81bb07e406e542385be508a177c59505dd1b5e2d286d6a9c700fcaf1506d8f4a41b2822c59d2089534e28794d28eff10a43bf4883885a220a356c6630d595376a7194dca9df07d4a77548d8f525232a19c1f7286551d628f9474a80f10cca0353798b964de27afc4331ebd4fe60fd93f8abef1444afb558d80725632b1dc03b073542862ce90a0aaa70de4aa953c1884e4f029dac5152769157e2a4855e92030b4c48056398f5a23faaedc5af2bb502561518094ac5709acb1555ab8f7e0df2116c14d04594b4601992d0a8330104ad5533b89264cea990c1f528310e061c093209183083c46054c18562530293ec55324f958de07180e51da158d616a82d1133d58ce00a801726b557462d095d09ac3358c2168d60ac63539412a82631e353196632842d18d1025604a8617050158be27783f8ac5b01140b78130ac5716cc395935cac53172c2e687a0ac4314c4b1056278dee0c8ab12c0a3013e0b2ab11c5612922101ab10c45f2c3f061c28254e780fe0ceca68446d8b16160c303414b8036052c2364def886610a421a8deea6f318742d88598a413174c1e0520180ca07b28ffc433085236c27b3c433086a375a116c22d06613d7e21b8d869eb3098413394e69eaf3d5c7ac937907a248027accf571ece3d641e68f5e9eaf3d5c9bc91ff24013d5e7b38f56a3ff4de41ec91fea4034804904537987aa4de2922c3c907a64422918d23107920f1c9225231a4620f4c91342238b86088ab0ed61d06020c348e9561da12e0c0c82c561bac360c0c1809082ac37415c18691ceac3358648ec830d20b958661818301214d4de61eb83cb244548061ec83cf24013d9e7b38f7307923d927b3c3d3078e3d9a0a1d33f0476050c9bc56178d760bda4a5c2110716176c89e49499292252c2cc5615915e2262b09c0cb1a49584622585152131583e1738312a123424488e830d248158363378598ac1715bc0ee81e10a0e1e6c41153f985b2032c21b93f924b5582631b87a70d15581e066842f0cc2101ab02c0ad09ea0fe2b01c0a3052558063ca879b0ef151ce2a99472abff1eec98655fd8cc24f52afbc17b2bed57ee0fa819aabf307ec21694f4abef07d40ce55f58f5a533aa1dc7ad03f250eca7655f385620302af8c1bb01460ab4a3055ef85c203baaf6c6b70dd140761a9832e94bf138452f901cabd721ac40d55e982aa136aaf3c1bb28c1579602180a3017d578e240839aabc301240dd812aabbf163c2c0865aabbb028c148525983764962ac1c5a304b2560aaedc041072d57663e292de8daf1d4436b4e038da2380aaebc31310762132aeac0390b460a9412c9266876b0ffc1da5451a8a20e62ae9c8652b8d57461eb88ccab9f170c029825304454b462d192d0ab9b168c9335299879a4a62ae5c623052557269ce815a8be716841eb825f0be557163118654ab431384ad055c38d6e570607f82f6876b01642e483b4ab7f1f2c43a95c6ab7b4d5438f55b78c2a22643e7887510be0fa400188e88bc303fc2f052b3a5660fa2adac3710a7556ce30a84e107c5155e2aa8557223155c62be9570ab6316e49c7558b89c211e46dd55898b72561624b839e87f702bc31683faaab71adc17b411b806e03d41c3848102364c82a75c8f70e3d53564778754a91f01049fd839a95f32be4a478b870a3a2e22a47c5110a2e2e3a0f1c79703c60df2a12c0cf28491fbe9d9856082371fbc08d53d58f5e10dc92d93b3a7661a3296dc73729d6523a96cc6230cb20d9414952c1877e0ef4007857d250547f615c8222a2d718841f9511980c20efa845c7a90eb5421615980c2a1030844137507f80d64f52836c5490a321b2c2af9065a6aa1c6a57ccaf929aa2bea831c7b325b1417ea2885f0a08b)))) (q (q (ReplayFast.packedGroup 6 0x3b9c7f980e5200a110433b840f2cbe0f2c7fd4cb58f2a4c3411f859b04ee32d47fe958d1026209c40f94e30d021a14b24857f22ca19dc148916d05b202528b2c57f0afa19e4b2282b7244602548b682c3123245227fec6810d0a1e549869649047e15fc2cd90032d3a0ff433b840b05223ff47e3809d2de61854abf96f0996b1e5498682772c9208fc2bf859b196a404401c92671026209c43296cb01c6490c9c8969d07fa19dc2058291247245948b880471182022415c805f2299459604b955922c95b2eb2f80e30cee490cb4ed329088932d613b8795261a5a74aea881b10c25bacb798795261a32d4a71d329088d32d6343859b0afa5b2cb738061078602242578045247a538c65a56ebad3a575440d88611026207c01c86870f2a4c3413b823f2cbe0b6433b96eb008e0224028805f04465bbab75c4410b360e5cb65569d8d0e09dc3ca930d2d3a5bacb79c0470112017c137569d8d0e5a72b40c3cb2d0123fe3d588fead3b5a7480256f1a4ce56340208ff0addf11048a55597ab2e204ab76c01b01115bae80293912dd145968b89165079245a2b74d0111fe60f247fd56e7ad96490c1e49224adcb404477383d11ff55b8e58b94cb19155b8637b813900e148be64a8c990756581a90ccf8324320f2c91756df886a10bc6554fe780823f9ab65d20b0d0e4862a98d531102d5aee0fd85632d4f1fa4074563fa28a479c48cc5c912314fee1808f9c9fcf4fecaed4e359c6a3c0c1808f429f775a9c28341c5a57e0fa20cfc19f038a06820cac6cd0f4e200440288f712164ccc3ad87832d95058e01e926682b30c44b5f8fe7048205641538fc9054a58fc7dd415982c63f9c12b824104aa323433b85810f2a1e74663854f019a4ca41be8cdd03be080c0ff842d16562ecc08796d902b2339464f8365065e5704222906682b307cc1bb813902b21fc43fb87f5107e1f4432e88bb064a03a43be81950ac1058e1708fe682bf058c0e3815e9fcf32343ca96df186e0a9c7e482a52c7e0df47f392a904065aeab6fc2df18595b76aff84cd0dd55b6e08c9362adb307cc28e93212d9e22ec45c80df0fea4bdca5556d7839a066ab6ac2e506255b4e3ca9382ada3132c09756cf8a3a4c8497c81a0ad9b1104a3856cb8d021c62b60c2df18555a6e17082df172d3236620969b186e0b5464656838afa44542bf857d0cf2578e1e080d5058d4456b48806b0cee4822188c7950f3a0c4488a968306fa4c340ef96bf1f425b0480e826f0662180cb64501d8afe15f43ce805f0586578c80e823cad930b7cb5e56c789ba136c24684bcad8b0a7485d5683ad064452b61c263049242ca88ac3110afe15f43ca879d2d7e0df40ef911504da3e8416195e305220d4c00c832f047934a61688d28a22b4ca46208677088a4452b60d4e121f55afe3ca9660ad7b5af41a2833916915af66a9833717215aee627833716215ae6033823aad6f5adc7a8824d1e455ade132824b228d5aa613082491e093e867d096a89f4b3e1c1828fa4a21f125c1d050e3860a405280dd10f20360c1487156b585a234aab59c0a501814416b599104a92b011c04440c5ac92010c06296490f3e010c42b9494ad5f5abca6e83c92d465ace1548fa8ad632c2c0878b9aad5f3eac886c2a92219310616f8c40ad5b44841548faead570f447d5569180d608e2a88d511218959feb3f9691053a43141e890bead53431c14d8fb6ace70344b39567f9e3a419614e8f069f430aa414e8fa09c0738d478f4917a2420a7486041818d9a41942b141138d9a380a079c1e72cfe0b1a04dc9171c2d01c636687a5019a153c0fb871b11f623d43fc888503b65454407815d02c21014079809b0e62043c089807103021f2ab53c18d030e0dca620c2d105b6310259cc2d116715a9603484b70785341e1688d06ad433d5cb4bc2db18bd5a160fc9684a8a704e4a2956858dee04e43d69684ad1f0b4416d8c4118be19dc22283c11ead5a162b188bb21271fd442188f721251e3e399878ea127589c0ae83050e3532d68498cb4a1df0b9cb1350938d0e1a148524cb5a12a1a048494311996a5a14877806f0f2a1e74658932906fa4c3466e81df03fe2cac219968f19c61eb4a6594f3193e22ec1168331065e20ec044826b008e16f4b338310ad1f2ecc59587950f3a180c39785bb255a043c8129019203e0f249c8901aad0b43bcb41c795251f0df4101808e86230b943628310a1df15f43ca968304ee09b430185b519c632c4b338f0d21de4a3c1ea969721e95a0e3ca8c3726520df466e8203165601e416a8c8d0cee331c21684451e2958de3d286cd0e354c0e37b813926054456b1b8faf01be3c52879c7ad21e307e42b14cb58b361e5488a85b3196a4ca41be81e10406023c301826b2c92215c87891090cee0b1ca009261088a0d4c89182ff21cd43c687d90fd1f4e1a1487a844508160ff433b90f32cba1b349464cb5a22a16d42d9879526520df410196830c0609b487891090cee111465a5109acba0d14b454cb58cee08a493096852412442465a8cb2a1e343ec34290f0ad071e541be8203265259dcb4d8677260e4984222807b1e294a3e87796831e194456b4685810afe15f43ca879d2d4209dc137939100be4ca41be930d2d1e077c0ff964901120ff433b840b0ff60a4400980472cbe08f419782f706925a8c34091151f6a) (ReplayFast.packedGroup 6 0x5a0e1a682d12d055a1e05b8bbcad0703143368d04acef0d3416880c52c321804335866d0ab210fc35085b72cb659dc6895681821e5b3ab3bc66d2da60b44b2f8bbca7ff07dc05b810f27fd59d63d68562869b03143359675069932de2148cb6aceb599cb0ec42d196d0d3658f834d2c390c7e41f831eac3b599c062434d8f2a4e0cb0c961d17510c7e424831f05720d32b33c8ad1979587606286012cba597c661961d1981598e9c3855cacbf0d143d69100acbb043c0fb96cf01be5002b0ec6df2cb55866b0c82db2c3959360a88332ac3b0314b0c866d05a230fab0cc0c5185a19b416a8c82a803043c990851d117622e43fa92f702b60734afd53fda7fa57ea645c2d51915422ea24908aa77b0b5458b539b98720b54647536185aa2e8280ec7ad0d9a4c1a0acc795261903163ca930d018a05645ba4bb385be59da344cd8f20360f44701415985be1e545d9930d018a05642db85b12cb62cb458e86310cbe0b6421a8b17203a2c6419c8688a60f14749cd9320a5b71ddca384bb385be03143ca930d2ced2e7e5d98b9ea2c70b6c63e4c0f821e04546074d55a0520a947cf4bad821e2eb2698ccdf067e32723aac7ad03f25a142b18d311aaa1d5445c4bdd8f5a5a148808bdc8eab23bc36687330ea944060fc856311724bdc087966f285a073406f8198a1d30ddc96d5025a6c2158280ec22704dd400e864829b1f712ece16d8bb29fdb0b6c66e4fbfa5f24e4a76fce350d0e363eb0c90251b1e44d271ad61d2246407c18290e69c0738d470140c5a65203123adc7550f061c6a0c9c2db18f503160c9815502b216c42db86310b021e5476f965b0eb63efc13b826f06fa03140ef901d2d9233927dfc58102b216c476f81550f2a1e74116827706fa02240ef8013065e59b432c4ce599ca3e9c14c8fbe99cb0a9414d90ba993f0b445e4475b82aa1e543ce8cb119ba338c0fc807b08661eb4a6582770ac6327c1be88b9045a077c0ff88ef01120cbc5d980132cda339428e86cd0eb53b7e0c9815502b216e42d8857d191a023c33b844524c2490c61b8c5f2d1e5a848a5807b001e006406a9683222a0a94a7880911dbd3f7614d8fa8832705640c98c8d0cee3fb47ee86588d13179c3444fed83260b74646867702aa023c0ac85b90b6215f422292611eae452c92183a92d0644541e082c5001e0064a78969b012207c47f682a5186a30bc3d785632922581a7f6cedf20060f5c7f642dda60e0b74b604d8f860a0c3487448ff8d9a33820c9c15502b216e42d885b70afa500403780c511fe5934b2d963f0cee5914994963f0cee363c22293bd2c7e19dc3ca826f06fa0b0c0ff91010326458c1529002832707dc66f8ca119922ed42a487af0ac60ddc09c80cd1176064c3fa815aacb71e543ce872eac9b1e543ce826f0e5e089cb1fc2df2cb923fea0081590b6218c499488fe9fbb1ddcb6648ff80de3f7447f957f0cee498416f8caf2996324247fcfdd0cbe23fcb0dc21f04dd3f763ca865f04de0df411381ef29923f74abfc2df2cbd3f762188fdca9930b7c16c8c8aa83321ac48c540d8da24d3aa00c15927f716c413b53bd85be32ca47fc8ff05be327421a81f71fb94e763d4851927254e46a068406a203440488f52d3a5a605828b3c3c92105458e880829922ce0f248b15245a4624832880d2452201490e92182652613096478a52af8272589a921d11f04ae3dca91cc7ad108d489609c810f2415211e0fc8846a4471ebc2b15025ac32409280dd61b2035482e0f893bd02b945b681e829920514596295850691ff179c47f50ff87ae0f4487f514b9e2a44041eb911e9fbb179c7ee4ffd80820e6a1adc35b03d93fde37b833f0e3d3f763d7964d0ac5331e9ce815c8d07532426e43119f0a0c3478042e38f5a0584957871a82b30c440ac96bf0afe1e5417186770d060a9c7e482a5051e0a44986836306a600440108fdd02564fea65ad1f5060e4252341c683197d0b8e18896bf05c60a9c1528cb50882401265ad32924c10b8e22082e28bdf054419842e386220564b5f86830bde180c67185b31962331c214857f0afa19e415b823f0b361e548b682e32cce3f8a2f7c4410bdd20d67698fc307a23f1a2f7c31102b25afc2f786831962331c2148cb50afa5914658857f0cf20adc11f859b1fee0b8eac68817106a0b8a7fbc7950f3a3fdc8018fe307923fb42dd872f200e1c546714cb584ee05622f7c6831962331c214823f0882166c2be9243200a596caea9645102a48943e485c1079217bc90585bb2cc51a0e16f8795261a08fc3ce8cb50b66180c7fe86850d0601bc135932906fa077c198914b0cee5974b4482d92dc5452e3ca837d03c24ca4b24857f0b3615f433c9645088a0adc163940106a6452cac68813103e58fc18482fb23a5452e80383091fc51a0e8a584410b3608fc65a85b52832499c40d88611ffa1a0c8a5c67705b2320a77dc49b2ce91a0e34186850b6a16cc3ca930d0afe15f433c914b01be4c247bb88e9257611dc2428efb2cea3dc28a5c6030b6a177c3ca930d1dbe3fb4136821f044e08a4b4092091fed3ff665a86030b661e549868ffd04d6538c3ce879506fa077c19896490afe459491186772cba0a44b4480e323ea452c8b7833f2d0d488eb6f916da48e0c248fa5165a00a5b7c33b84352cbd3ff6a718cb50b6a3ff4071965a9ffb)) (q (ReplayFast.packedGroup 6 0x7fc65f86690cd6199c1a281df0f5a03143cd865f0f3a3eec5db960d06ca2eac5d2842d110659d4b4283dd116e2e8c424832f05ca10ac9758509175d2ede5db8ccb085a44027ddc7ad0f36197c3a694c9175610b444196f907ba142c7dd94d8ac7f5bec641561f939e0b544d049cdac6a2732b06d61d220155fe2169684990f147cb714c319862321a9ded3bd160553263d294c8a99b08f4136432185ce22ec45b884310920c8415c834aa99307d4917546b82f24c4a3bcc6dd0ef141b60fc906ca89f147496f543b809204aaa1cc61d0ca95066108821506594ff631395dca70b4d5438e52df83e24e4c45d88b90fea4bdcb6b815ca45f1474884c6cd1a635bdc9c94cd9aa2a1ccc666c9030ead32b61e094d69937147ca334c97a412535a64ac5cb0c0d2e8630e86568343109c3ca930d2d16068464b813b192a4bcc0f784e9299255fc3d784310ac622ec3fa81ff1742043c96f815a8343325426081a0992b4ca464a4c9785b2322264ac4272c7e1eac3ca930d2d16532421b837d03fe2e848849100975b0cfcb42477f8ce658320d0c4270f2a4c34b45877f175a4bcc27481ef03fe53243d78ba10a3604449a988bb11721fd497b95fb0342073406f815a99230bb41974ba185b22e825d6d3290f2a2e9e98684dc8eff0b64643477d819a0eac3bf8407095a21f43be9438964b1e94365871a884f109c3368cbe9147146c088855d0e434e140ad44e9840e4bca273c4652c3d109e99484268957045436893fe88c304e40fc83372ce110ae10a838f0d821662213c7210ce219d433b80c50f2a197c3ce930d270e10ac2558b29198a32747b9854f084e0ddc09c84e725e607bc0ef81ff00f60334a0c8bb12dbe12f42308469199a335c088817b2b91139e5948c9d19be34c42f387ab2ca623ec3fc9432895710ac39093870f2a4c3433b84ab163e4bcc0f787af0862158c45b887d09ce53343d79407066e48ba273d2f303de1ebc218856311761fd40ff84c1175a139c03d815a89cf073409c8c9517464ff464b44ab8f2a4c3426d866d0cea031430387210f2a19c433b879d08934c341be908103be506425e838f09ba11842cc442b8cee10ac2248caf0f2a4c343d78b1d0e424e1c648833725e607fc8808ba6889332bc65686770e4210ac9c38795261a197c2a487af09ce33545968cc9194204ec0fc83770dfa158c45d88b71146203c25584490a921e6c32f80cd11061f441ee84e902ea142466c44e78f5e32b433b872108564e1c3ca930d09ce15243cd865f16422c645928377027e1bdc0fd80cd0ac6220c45d88b707ba228c40787d1095613a40ba84491933142459344e78f5e32b433b872108564e1c3ca81f90ac622ec47b837d03ba07fca2781f90ac622e497b879b0cbe325464c8ba32876220c22483dd0a12326c27084e7021e066a9c3d46b044e4aa2656c6770e4210ac3ca930d0ce219d4062879d2caa4e1c97981ef03be07fca0c8caf0f5e32b2a0cd645078208a41364cad8a9212f41c7856313b232ac58e8c91174e22dc2cc83770272033423487d102f632b29c3ccb30cee4e1c215ccaf085632aa9c3ccaf270e1e7439096550f2a4c3433b8b1d0f5607e42b188bb116e23dc43e9419289f0cfc423c8472996513cb295419ac0e32529c3ccaf09520adc390823f28321eac3ce96550f2a4c3458e884719214c2649789310b31490e4fc89fb0b31442e4f089e30b313dce4f889f30b31279e4f289e70b310236021808c9ecb07e4088938726a537be88583cb22051c860ac8720986f118426e4721a6521c8433696ff00f6023c06286750c1619dc6f784451ee64c2461b96fd09820ef47b292432cf930de2f385eb186d4c26390866d2dfe01ec04786771bde111406286750c163dcc26e93090cda031433a87210c1619dc6f7807b088a3dccb818671186e1a047ba86550db2596a591cbad1646046457447218cda5c1238ec7210efa1c72b84c50103160fdab83c7750dd55c1616e8cb0ae0719b4062970305c227d44fb932eae07267c4d0932eae0319c40628656adff2ecc59556fda90e338ab18d63104c25392b6fd39119a5245eb6f8916818b056406241c78dee594c17395bd11ea071c41f962698870b6c1688c429917322c61a56f98f5a1b34b7c56fb85aa30b2b7cd6f70ab54d869b08b96adef22ec45c88f711de1c6c3c1933298630b5461853fd884a07d428d93fcadeb029c1484d979b521b446cb56f3821e2ed4b428ba297c3308cb428be0ade314240f284bcaddf349c696968519f15bae97b95faadcf033c9c8c13f27215b8e3ab880703355126a249508adbf0a64153916e8eb71b343ad42cf961a0b3c59a539187561bf49c856cd891a1422191c84306455a3e26d968f09b95b2e09c96c18f525012b5fcf1904b23dfab50d1f323ce0f248ef5231891e12f2902d23124360f34902569d985e1094615568f88be535ab44c2991e555a1e02f8088ad0707e483686cb0f0652329ebc53327ad59de3d694f89f930a3c7d0cfc91f41586608793ffaace1c6a684c353051d0d36335843e818b0d3416880c50cd619b49ff88ad1a1e10b468453ff869a0b44062866d166a0d341689619018a59dc9ff88ad0c0219ac336843f1a4a1a842db965aa7ff59dc1a6968305a203143368795068a4e0c03d9687241622b45e3520ba7fe043c0e781d32415) (q (ReplayFast.packedGroup 6 0xbb699482ec94031cc428b817b1651259e36687ad1a610c3e1be81ff06e50bb618782ec920f14440bd8906885748bc6ef430f85a20562176c1931a1e0bb41b88193177a0d145b2819318fe0bb42158159018a0d945da87ad0f36043c96f850b0a222854685896726b628141878a0096cb064c63f82ed085607e4b5e8cf5021e04e40ae87f1107e0d94b1382e719fd139e2739014942b0e3c1c685011425259e33586670f36343497684652e11139e14e9026885734441a286690cd6199c06287950f3a0df40ee81df065e10ac3d6810f25be142c28881351a2e10b4b2f42ed868a31fc0c980c50f36197c5b282ed19022e943358967142a285c6938bc71a3233cc9ad87a506c6153c37b84e719fa43a469049678cd6259c3358bc9190a0b8e09c86f703f21b34b4280e505c53216335879b1402280c675935b085a139cb7c850f19e12f265dc957f177d2e966918bc91a5633d42a481f90f5a0d8c1bb86f719fe1ccc5d2881099030bb46408c84991314747df94ee9903343c33594c912cf346c21696ee85db1e541768c81270603143ca879d12d2259c9ad837d03be32441b942ed990a06440ac80c50f2a1e741be941903be0dcc197835305da58cc9ad8025017a3392642cd23299234aa5b2c1930f2a2d94642837d03fe2f34b418bc6990b4e0c5e04c81a7062f225b2c1930322320408886eb025e064c0ac86d116ca45b4a608d54990307c468e8d1f0f5a48ba5dac7ad176930de313828e97bb04ec37a834509552e16ab3871e83272e140c9866d18fe4ca45c54b85970a31fc3368ddc97675abc15296e8861f05e4173810f027207c40ae92250fe60a9441c830e970b5b4c99481930cda31fc60c867702b20d146cf926100f602dc90547558f4a1d525bfc2a7054a3e725b2c12f0dd640a415390a88eab07c408886cb164119c60608fa0889325741b88928832719dc336855924c2064c0628c950ce219d40ac87950cbe1e743aa8b6516fe0b6c0668b11270e2d249c8844917091d5633b866d0ab2064c0628c950ce219d43ca879d1766112426d41938eaa19b463f8559297219dc3368df51b4a031464a86710cea05643ca865f0f3a064c9c380cd1aa64e442248e08973f30dc25e47558cee19b40ac8c7f173e4e1c0fc855924c259d445e865d2d925a146a48d3700f603345ee80e906e20d8c1548754973f19b40fc86770ab249842229675117a197463f8159173e023cb4b815900f60334a458f1498ff0b7c0ac4c7385864aa2619d4e129bd11863d7846098630a9c14c903a976f531cb7c8b00976b3d940e68bb489cf14c42734bb582224d8a3bdc33f0ef52e9609c86f721252e7e16d8c72965707841be49e78a16129a451c2df13851df6b4d8b9e884f521c0c941a185be458a0acc1592bfe05640d088a3084e03143be49cd8f3a08b49618151241210ac25e477d8c0a19a433586670cbe4bcc274965b03de279c36d84c126123dcc8858b2b174a273409d877c93cf420497981ff03be0774b2d84e909aa2edc4f38bb51ee52ede3ce86d90d6a0dcc25e93232c7a0f025dad30916561664612896491470564aff88a2974b442c2128b2b93b627642cc49eb8ee61bba4e6c9eb13d24d6a451c42711464ca464548a38342109c9de866b02b2197c2ac89cd174a04e44518c31176e13045958bb50dfa539c19d87f1107e227c19293ed04423212451c427174a04e40fc8795176e01ec21988a327064d825dbcbb71901273621393bd03f206844e686690cd6199c0ac80c50f2a1e74979814d03be07fc21582ed0d6e0cc49b083730e5e5a44087868f29ae5804595850b0276587461683412cc530be2e5860a984b146c08881f700f610cc2ae88a311720734b754bb785aa30aa5dacc35184a30bcb4e96e6975f1dc432d4baba40a49125d2cc7f05aa309a5d1c21104d92cbe23486c2864307ec216856282b30564190431f8272583c173831f106d0c869948320939b109cb0f89cc965730cc16a8c889653066c403c80726652c9e90484bc964304e437b93fe939b109c06289cd26b506860d08cbe963714bc9764b17871e0e2ca6b89ea829b0cbc196814d04712ba63d4810f289d23fe09d8cc6908f0904817477b83f259d49aa88468643068421380c50f2a1e74190939b191e338c4fc89fb165a337c06586670cd619a49ad81fb199210b41be81df03fe2ed43bd8ca1165a0cdc47f477b99920de4116832f05ca10ac1768ca702f232b466a813b01ba554c3bd8851069d23fe5968ca10272337c0d08ce30cd6332421685492de62ed406d8ca706ca5b646734321884e0c8459488ff191527ce09c86f72b3d23fe3ca837d03fe2ec40ef81a119ba19ac662854f03ee0d1408789f3193a04e437b88fe93e7068466e866b198a153c06289f113e64d6c33486670f3a08b4197842b05da329406d813b195a334a47fc0db194a0d9467088ff0f4a4ffa423c7ad108d0c863ca837d03be07740f787ad034203143cd865f0f3a2e8c595892f1262199c335866926b62c8421688830ac60c841ee88b70672212458c832f05ca10ac176850916364bac593432183422cac3358b21085a109c58b80cb0cd2199c3ca837d03fe2ba40ef81dd03de1eb42a480c50f36197c3ce88830ac63eec1ee88b7165e0d9458d817906422c64197945f08561cdc64c4ba383421e541be81ef03ba) (ReplayFast.packedGroup 6 0x137204dc1930f361e543ce809b06fa4ca41b0836f03de07740ef832f05ca243c21587d717161eb44038d1b01c62bf45ac87ff172510ae21587550f1e0b646108be718321b3439994850a16143c2828c148f1f2f1c5e6834512ce142c287850517891d56a538c1e88571d543c7810f085635cc70994671402142c2828d208f1f0b641a2810f0f1e349c67e86cd2bae53da3c7c3450f5610dc88047559a4a043c3aa8d79109a385a3aac2d90f5e10dc68087ff1a59065628f93cc8137064c32f836106de026c0ca8b4906ee1bdc19c875515fa2d645c982e70e661e9460d475586720b6457541958eaa35040fb87ab05b22ee46748cf9021e0d140bc86cd2ad233bc6898cf3097e33b428f819526251d5632f8377067e1bdc3c7875518422f9c3d282e70e664abc4208843109620440e8834e8eab0cfc0fb810f064635ec3d2875505c61b346b68d732ad212fc6b84323821e04e419f83228f1f04e437b833f03ee197c3d582d917962f3425582e30f1e2f0425f8bc697970b6419f8a0502720cfc681810f06470b9c0bc80db255e1e1c7c8884081371f5c04d93231aa5026e19182d90135213680a9466864704e419b8d01179634b4173810f29ee036c426878d0645306ea7b884d1096210c46381d72c4d302e06680cb1a312eee02180be966701ec2b28efe921b18c44864aeb95d62cf45998bbb16612fbe47a963697bf07c4a524bb78c3a194a5cfc6f72c6d2e460fd967488570d143d6842a970719442cc42ef8f2a4c341774b5b84ee09bc041823c95ff064c1b68aff0f521ffc1b08b5a85df0bbc4e6c27704de010cb43483b885a36d2400d6a70ac10c7e29884dc85df02c40c987950cbe177c2e5836d261a4ca41be836106de07bc0ef831f0c0219ac177883b1002253c5ab8b8f0f4a34ac5c18b9f19d65914136483bac262e3460d8d751b4237c4087817900f610a40cc880301d10bbe18f879503260dbc1b09329261a0db417787ad100220ec19c8da515da2d045a68b3f08661ffa41dc795261a4ca41be831f05de20040f7819306de0d841b68c81107610cc5db483b8f5a15242ef879d190248bca799205167a2d7445b8783019605e4a2f8ce29003064c3ca930d06da172c400924485df1e541be81ef03260dbc1b09329261a0db45c894bd05de0cdc4008d391aae2f7c03d940090030c7c99489cd2bd10bbe18f866b297a4ca43ca930d03260dbc1b0836d17221a4c300837d03de0ab48af82ef17e201ec6d28c0a85df02c4087968120ce34b417782b922890c7e3ca837d03be07bc0c9836f06c24ca4986836d01621e745f78b8b1a4a0d1466f8d231ae630647098179021e1b343998199063e20046a7883b2daa0cba66fc2d91a1d2fbe3ca837d03de064c1b78361261a0db40588cdf100e0d145f748078f5a346c57e8b59172605e428e8733100e53ba68dc2d9086e2bac59987ff16792fbe2ef91691a3635545f74d1b8f5a0b6421b9223220222ec9548bcc99bf1e541be81df03de064c1b7836126524c341b680b10f3a1f5c68d833726c20cbc17293631af2385c60f901519bd4d8e16c843717965a046965361ad7a4c8e16c8cf69a37346c3d782d9086e44045e552dfab2250ea954c8f70d9a1c728f2cf5507964792922d0e92a9a53326d2c9cd09b5345e0218088939b172c30086670cd62732671c4db0b9618043358ce304da592402196450112007c00e8da499c719ac1088ceb1a2e338a912c7a92c4548160fd9204a42f14dca0a520b917e0c82902c7ad086656f25e1c1dd0add2eee37b963702f21ccc173891111e91e3e5dc8bbb179a1e3c5e14d2b8a9a34aa8b8c1f1021e59aa8b6c2e729ed349669282d91c2145a63d6807b0866501c0e996ba97232bfc5c68b5b172a52f4a4d4b4996920b6459847d797220b6459d40818fae02025c5cb3705b22e2a3cfc015004602fa177c2110f3a012409580210052006c9ad82ef0f3d458e1be81df0661442e3439638a1d3003caa55093ab220bda3bcc79b0f2a1de280ace111c2e147460f4d219c160b6469044259516109453c4fbf8f361e74b784fbb879250aa7b2c6010c9a1a82704c3c9203537d65ed8d5116ca35326d2c14f173d35565748da69a931474a244d3785ce147466f4d318b6e194a5b2c1f116c934ae37a86cd2a2a23d4a80486f82a2136a1edc86f07b519e62c685930cf1347ea4f8de09a3b040409643c58ba60f12233c4670a11346e7088b91183e2ba470b44678a0e119c2a24d1780ce1e7a689c3452991344631382949a1b16cc64a4d0b8ba60ef267fc36f032533c61b786e899d701ac9044ce389b62e7e3ce84bd173e0e3c9ad4cdf821e519a640cb6719022da266ec213056933662d88c94884b10945314c8f8dca58023cfc79b0f3e1e546474cd58c4a0fda669d21724a20f249164ccb8a82129a664c0a1013e07b2656d4f101850b7616e9696994f01941e04a1585a22852652d6891e3932763138290993359fc14c82a722e245a41e88f2a992302ac0f64c8fa67e08f2645c1f52d9d064e3ca930d0325321637a8cd8990353245784c7f8c4a4bd2611c1010255302e6058c2317e22f7c60d8139084a5b025e4c6670cb52ed6010812c974b0d144b34b65821e2802176c33f0ea9064e0ac82d103262cd40c982ed02b22ca61688d12942b0b6c61e4a05821e07c43d286cd1641))))) (q (q (q (ReplayFast.packedGroup 6 0x7e43904be7a4e22e4c8ac829f1fb12f16023910e972b2e545e29005053e44825f0cabd1596112c55a4bdb80c248225ecc5b92a312f5e2e984132c892f5602f8b4c915f1484457885c97a7576442c4bcd89063fba59fd24d0902429a593cb3f2051201e593880726992f2e5e59051090a410a5e5c489090e46825e3c88b11ae15ca5e2cb9522dd2f063d59568977f175411b4bb99e5e463c129913a972b2e5415093e4972b3ebc15190c0972749c41509158971f309c61a8b03299630e25c6cf3d04be43725abcb57229a44cc1228f8296af2d5c78e82471e4d2d5e12f8b5697173b641eb8fe09713463c8c183d71e5d2e06242839a96fb3b741e48ee496d70274aac4b5d80b24c725acd1252046120c8984b57a16a094c8994b5584b63c825a4cb5316923c6c78282511e192d265a4825d04863c925a4cb491ea12d4e5a98267049e096c8594b5396a642bc12990f896a7097c1229146969b175411c4b49848e3c8a5a3cb471dea3bf423f8f02968f2d1c24584811ef92d1e7b184831eb52cfe240912a967b012424a8d1c966f3cec12e8f08964f4d34241848b23312c8643883e69227244c8cb8b211e61244e4898b21078e3cca489c9131e692c861e783d523292c068d982a122a92bfe2e585b10c152bee57d8f3523620f5c8cb4afb95f60f4c1ec8f3095f73cec1ea919c95ef2bdc79d8f3307923cc257bd4e907a20f5c8ca4af589ba134c0a384bc95df2a242188a8c95db2bb4133824f22912bb68f9825322892bae8ef8f4b07ae47ca4c7cee71dd63c724c5c2ab27a5256e7d483cb1f5525662d3921c92270f2c8d14907a30646141e58f2e918f5ab41539005054a5ab2441d0d505563f4a440cfa102b11ffe44087ff233a0f1c8d24881a32e468c1e491b090ff137491884da909b5a841e983cd23b9212e19f8b209083488c2f393b2907b179c346483ba13211fc83c483782f61444afd48118b5e3f9a406cfd70e2a3f6a403d2a520951ffe1e683d323291e3e1e58ff88eb71ebc9dd46cfa642244ca0b44678312119a363c08504ed186621186a0880f1bdc19c81818f5a0602202c7ad2c9e57d21d6c4cd0265026e3ca930d01350bbeb1381cd069d04f636585192909026e0c9836d19fe04f4456809a85c7022413842bf85ce076c42894f6845b3f8c06f8f4a827b026c3358193027a08b45c68afb16fa2cdc60581f30a9e0de41b08b8f15f61e6c3ca865f0f3a2d5c0bc8733057e2d1c1be945f03ba077c481832f2666243c285850515f10afe39987a50dee0b9c463884b29ed08b609e8dd9068a2ff40c9809b045a108c7b280e3027a0b8c177866b1bb21e940fb810f0d9a55a41b08dc7057e3fa4af692c2857f35841918d3e845b026c09e866b05c637643ca81930cbe1e7415f8c09178e263c4c58379075a2f6c116837d06c2077c197890f00e22c9c6094071868a1bd409d8070875b0d143358c091316263c32f96e0857f04f46ec8345013604f4171866b181637643d281f70f2a064c32f879d057e043c3669569075a0df41b081df065e0b944878313107a20dc4428849080e53dc1d494d71add0eb604d813d05c619ac6058dd90f4a064c0fb82bf021e1b34ab48a051bea352c1d6878f110221fc3fa92f722e2037c0af43ad88be137215fc7a503ee1e543cd810f0d9a55a45008de91bd628146a3837d25860d840ee82e5121e0afc6b542e3832619ac70a8c1d1be60d142a782e3021e0d146a8813901b60d846bb42e39be6153c60e8795021e1e74116837d06c2077c6bb832f01b6243c09d8c971c0d0afea33850b0a0904f604d866b03260afc09e82e3075a10b45b543ad8f521e54335879b0cbe1e741d68af50d9a0c84441840511720f7419c88ef06fa2bb41b081dd03be2bbc1978733121e1d5c2848af8880b1b3406687a90cbe0c8445d88b711ee21f4afa9637080e2bdc37b83a915da535c42092c2875b1ea43ca879b0cbe1e7499088b710fa1b343ff88a5075a033420283dd29920ce41be836103ba077c5aa8b3f065e243c28443ad86c22d4a171c09b0cd620ec57f413d8f2a064c04d866b0cf61e6c32f879d16022e5459e8b8115d61eb41bc80cb0642220c09e88b707ba0ce442482e2827b1eb44ac895b0f2a08fc3cd865f0f3a0c8444188b707ba212409e82e3969a0df41b081dd03be2d7419782e5121e4bac2848b88827b1eb419088b710fa101c45d88f71106152437b9653101e1c6c2e086190d8e1b3c2bd880d119650ac1d683d12d7602d4059800d28b204f448342bf813619ac0fc88110f5a213415f842d068a48bc5fa42bf8f5a07e43ca8193013619ac177879b0cbe1e74b3a88bb116e22e447b92fb10fa23bc68983450d9a0b8ca6782bf019a220c20383dd07521d6c1be836103ba077c4b3832f0a16143c487850729ae30423adc1f92cea22dc43e87ad117623dc1a286cd299e2f5c4b396830a1e2f544038bd8857f1b34a67865f0f3a2efc5e98c05019617bc10f82bf0eb609e49d3484d90221eb40fc87950326026c335879b0cbe1e745759675109a22dc606884911060d141ee8be106fa0d840ee81df17d20cbc172890f25d6142460b4aeb885a36da426d65f102121061b0890e9023026c3358de110765974600480788be1e3a3ebc90f29ad1e3e32f8407080a0ea41ee8fbe8eab0164112409b83260db404d442b8936) (ReplayFast.packedGroup 6 0xecc75a8e9321ca3ab47558eaf246239b224ac49526893946922806100a208742a7854d090a122c23f925d10b21f141d98e651ca23ab292ed5db261639ac7248e69007605bc59e8e36a48b55b47365231892a5692736c21d0a9e15247368e492576216c44584390d0a3982872c54b0a924392736c21d05061a14291c30d1c9508762cd8e6d008239c4aed885910c6219440e87c50a4616c47629231043a39ee1868e5c843b16142c1854f0a96151c02281010056024c1f28ebd014a02b405780a91c8e39ec95e821d047e021a918c54f0a9a014403083b31d65148e73695db10b21f142a7854d061a396c291805100c20ecc75845238b3601047388ec302020114aed885f1162216443285850b06153c2a585470a9248c40158ec701260f9475d80ad0152121429192bd0322308a918c5850b0616042a7854b008a12540809345005613bc04983e51d7539c623f92309cdb39c4736523187324e84749c54b0a9a1aac22a4e718b6239ba6fec59b0afa152c2a68e711bfa0f541e983c71c563ac4030953f095e3b0c23f86ab08aa1f3c42f8e9302de396c1858e989d270224016839a9bfb39c42be8ea5079a0f6474e8e2100c254fc2578ea11bfa02240228e4f061a398a6fec54902de132426184c71c9e3a4c24187151bf948be021921b814a02fa8f6c6ab0a96153422e80f51c9e479602481bd017d46de0718e7ca34b152c2a686ab08f64694b0a8454a34b152c2a4875108f61482738ce71234746547315199814a00aa8cac3091d253a6e3428e7c9ce30f541e38e710b0215f42a585491d36387471180411cbe389c99d84af1c360f0c24592bb0036217c99c88b1091a43947144e5f8a96153472f4e9b8a96153474d8e65008239447568e5f88fe1aac72f88e89ca30c347288493020258b28b8c48509163abc728916f82de2cf274dc57d2ca254fc03084af1d3639a48b7848b2ada395a8b7c0410afa54fc25780612d4a23a442c886310ca207475a8eb7082a45a47208c15061a08fc99b8e56a2d316142c1854b0a92010c052802b0112130c263817128e637da74dc0610b36152c2a6847f0d5611543e7885f07364aec01680412ad63922738c5b10b3615f42a5854d1d6639bc716953f008212bc762847f0d560e6c72fd3a108a905f674d817d1cbe0c1c7384eb58a9e152c30a83e28763153c2a683b09d53025c1f248199032499c11f808a82fb05f47548cfd02fa127c7544e319b0e35f46c287bd25c5217602a83b282fb21740be8e309d1706ec9e1485d9d16011442e83c71d6a45960b7941a90bb39c42d7828305be0b847f342838a9e152442e417d81ca3a2a04cc82701320a0c0be87c287d318541f4515f8b5e569a256d223288212b28acc36f2cda064c35d514d9b0a10b46be51498a5651c28a3c7050f4144fe32393eea22b19b466c443d815e10f280ac06b202944062ff85f90b3143fe381872ea1c71ef4335856f03c2107a870c0c524f5400e80182a505323f2a85cc0132b4542ce00a802301813ffe92e823c9e233ffc186830320a937be78890ff1bdd40562ed83c09e233c6c78783c91e2140161ac94ae9fff406418290e09dd719b49538eeb05913fe62c3857f0c19365e35d82f29b2b365c36a86cd1b293fbe5cd807915e13f8600c80d104764a9a7c8c0791c053e0e15680c28d7b0c3482646b98d7a1ae43d04f638e0e1e8435e84bc9e77121423f91249b83370c3668dc09e670accb2b4f278b724a0a782cfff201e3fd4ac5900a9dd70344149485dabb6217421c4ee7a536173c653806b254d38562e8823a9c0f2d7c03c8c5a90bb223442e46b18d661ac43d04df58dd2132c3774da583e602dc0ce473f8e7e0d7a6bdc7a90a321b5439994830ab535de06793aa9aeb16c43034b838e021bfc2cc46498c922e0a6b9c7b926e21bfc36c872e8d171984217868a9ae307ac20f4d6f887619ac3de86a49adb4ca426d4d6b83ee52c26b0c7af03f610dc2b14c09a1c642e25f4c38b00c2021497e425197d2302412e82512155355e2eb87a09aab58a43034d259a4a183a6a9d1e523d935461e591a09a1741fc16686771a150616091811d26de07b40c2940e9a9f543c015936f00be0b326a5c24104aa451a6a3c015003a022a696c30120dd23962f3866311ca540241ec7ab107934ae289844b2495349e0a281729a4b09b42e88606967f179c38f49db967e486a4ecc9d913b600aa691c589194d2f2e5e5919b2382122c8264d21890e466268ec57d0b0e195268dc08b00b6018420f4be9a31e2fa486648e591ca1a3268cc5130d964d3a681c3c300ca208a680c061011533fe8cd91b70902413267ec04d074133e630f865499e71e6c3c8869e99df1e6c3c88cdf0d3d21063d58431108133b63cd87910d4533ae2ff85f9227933a6285855e99c75094a1388851065337e2fd8601227933663028c978f721a92640c5cf0c153086ad581e1254d307e30a82a72a5d1fbe3d781f50fdd30762e59574983716e4329484dad4221348f183c723d50b4e16993b8914314344504be79f422f9a59ec1bd16792566318895898331cf48b24c178d1e33620a5c707029530562d4958c98271cf49eb45ef8e1e17ba608c5db2d210bae1c382ea981b10d49d14c0ba31e460c1e49184981344fc12190da8bab175488a4c05881e482257fc68f15fd2fa6123913a8e43)) (q (ReplayFast.packedGroup 6 0x219c1588003072e216442d886511160fac21c86871ce5000e2a7854b0a92000c02083e51cc221cc343888b0871219e2cf8c130a9e152c71c8397119a4aec1c9800308fe0f9472088731c32219c1d84e398a9e152442d888b08721a1c71c4c1380760874438839687c70acc71f80e31d010766004817d0a9e15242118e671cf610e433d86570c26163c31083e301864cac0ec43e38a9615249ec8c131b9d07662cf854f0a9638fc1f1887310ca219c42c81d89cf7167c2a7854b1112222c3e2886510b60ec41cb88cd25760e4c01680030076121423f83e51ca65acc73bce411c33491471e8e190b125502729ce3f1d723adc712916f1ca5399e0be859f0012153c2a585490cb61964309858f0c4219ec21c888911161f14432885b07620f8c95d83931d56394c23f933b1d6d0fae2a7854b013a186c1f54e5f8cae196c33587b30e7a1e84383863a9b0312bc6c048d78b0e195a1cec3d300120f640398283a34605f2039c6af250500260be80730b6a16e414180091d9a39bc1ec8e2d288e127c73d4009873a16d42c088d71d8600248d2910f1d8d235e24783a1288e004c7159339079e20662578eb0873b0f341ec881911ae0e72718c6151d6a4a2c31c439d8afa399c23b839d091e3adc75a910f10ee39dc760481987b20f342cd857d1c62235c72f8e67073a39b440c8e4b891e3ab240cc47700c254fc2478e41055600e488788191c9639de45890e49cdb123c7134e678742511c0078e232a92389a72fce1d1cca55047344e4b895e3b0246bc0090742392c46b4e3187b20f34025940311ae38c4725d10f1b3138c62bf9403091e11dc97a857d1c4e3ab4030953f082a5a948b44d99a34a0c3424f8e5891af443c2478e6b234a39a2448c25f0cfe153c2a484391116224446b88d10bee17c436685750c7119462a785491d6a10e44458872850701cc0be82830b6a16e43288e3108461a8433f8d989c6319442dc85b508463a2435086871b3315342a48d991b3e12fca014dfd803604b2328c5b90b6a108c3288e6f0cfe153c2a48e308ca319446fe83a1009a0c347194dfd8b72391c2a5854d08ee37f444a8e931c82360422f8d829bfb19fc2a785491127222421c46518b72166c0718e890bdb153c2a4867f055610e4445889111ae234431e85730aea1b342f6428380e616d42dc8ecd08461a8474386851b0d01ce141807302fa392c6fe8651236e38ec1598ca88ca31ddc73185b11d4a37f42a78549052e194474f86590cf610e44448893112a207472f8e3b2baa39f272fc57f1cbd194673185b11d4a37f43284e4b850601cc0be8dfd0a9e15247538e4b1cce222474d84389ccf15fc43288951d6a3a7c72fc0a52a8647b47504e4b80e6392c71d4e519b0a361c5eb85670d39392e03991b6912f1b54946428380e605f46fe82831d4a16c47538e631d461d4444b8e7c978f0a5c06148978a9e152434282a7178e10e242ec0491c9d0a0e039828302f91d660248e8a850737f4751854f0a9615342a482831d421aac23d8455112e222c21c86871cf90a0e2c08dfd1d46039c7538e6305061d6442e8e3b076612bc73e8e9d2baa57ac1d8485daa9e0ecc22f8d7e8eb337f47318e9f0ca339f42a7854b0a921a1c21c88891122219446883e30aea560a141c5811bfa3a8c73184891c9e4cec74e85c107621f1446595831cf9039e2a785490cfe469421c8ea11112223c3e288b10762439474e84892676393a039c17d00e6039c141446f90b2216c3e2888b076214cc762846f1d6514ce2a785490cfe10e2141cdfd0b36125442c87c507620a0a24ad5db0726121473542839bfa125473282830d0e39fa24ac59b1bfa11bc2998f3b092a39a2299c041050639c43438e8288df12bc1d9c54d1b01039e039817d1bfa16042cd80e7076600ec738839710b21f1443283b1043a39a47328e6709de12bc246846e876705f46fe859b0766148e23f84959d261f3c42f8392876705f46fe807301ce38dc2c0857f0b36153c2a58e692a86399c24683b31cca0ec443487c510ea21641f28003072d0ece2a6933b095e39242458db883b30ec495d839308fe4912073c0730bbe05f46fe85bd0766142c21182830cf61a1c24a859b00820e5c431881d0c621e1c0e581d90f020a5c32892d101ce1f9447787591b15125632c8495018638e224ac54b0a9214cc9ec8dce8767166c6fe80411ce216041cb885901c6219410e8e81061a3a0c9188e4a843b153c2a58ea880e705f46fe8581043a39442d88e8510b2217443280731c5a387475a80411cbe389471384ef092a0c3470d407390b221942bf859b006a39c47368eb501c203940398e371cd2550c733407390b2219475a859b006a39c42c0857f076601cc7f3829705420c342918e4124e238ca291c5231ca6550c72b43b387662162291d25d014a028c73b43b38a9a1f142a783b3006a0c242915271a46238fa92ec1bd28c14916720925d1c65148e2cd8e710b02148c9228e4124bb4cec71e5245809206f49408e969d0b166c4668e2d1c3a0104985485d90be22c442e8e2d1c521214872485d90b21f142c0859b0a9e153401a8e711d0a12142458ec11cb24cec42e8eae9d0b217c4588e6d21ca03947424e6d81ca3a22728ce2b01ca3a1a10ec17d1bfa08742c0859b0a9e1534922805100c239441c9885910be1f1443288951162) (q (ReplayFast.packedGroup 6 0x129c159875889472abc251488d8a9215346e381d91117108ca3848898a9e15346d646c18916122475144f58f1a072c0eb878117090e7675883c71d4901fe03f839c89673b1c24284891d4a396c0269286873b0d1c36041d983b2152c2a683a7073a37121d3c54d0a92371a1cec1d902fa14a4295854d1b721b546e641d9800600242a585470a92108c0ec839d074e13d41f983f9002202a49418ea51112107c25984829113152c2a385490f2a1e6c3358d5510e713146e744f5873a076443443a7873a076427a83a710d302b41fc4867868a1b063c681cb03ae1e04958463b8f3a104c25e44f5873a152c2a484b38ad2373a1d3c3a7096607642a381ed015258ba1d3c39d03b205f42a583a709360fcc27a847f1b7513d62a5854709063ab41e38d82890712dc20a81ec874f05f41ce81d9074d0ec62a7854b0a9237ac25f8de2874f152c2a492ef07f202a41d38e570916373c25f8dba874f16ac23f8e930f9e217cb1d85ab0a8e38cc01f81ed1ce212dc1e38e3c873b0764001817d09de13cc27a839d09060fbc1d384bf0ad2159c26384c50a5a0ec4761847f1d261f3c42f886900063b0c1c680090a8e1b04433814f03da105420b84bd1ec618ea433c17d0b56000c01680451ce211be1ea8e2a87630e34004854707621b0421c8d550cd61e821d8c38d001205f42a383b109164aec6bf8a7d10b20f1c21c88951d263ab420987a08763151c72b847f1aaa29f433584390f410e9e241817d001207641ce84f3071a151c2a4886708ee126c26184c108de3a4c3e7885f074e21cc5448439076121ce0be886708ee11bc74987cf10be126c001886907390e9e001800902fa15242118533074e21a695d8e5a874f181c64a8439074d11be43384c10986120c1ce84f309de07641c680030012108c761886908de181c64a83a78b9e0e9a237c38d08de21a62a484b508723ab41e38a6c90cf120c1f7817d073a13bc1d2848b08fe395c8f28e4101c63a0a251c2b31cbd120e141817c873b13cc27781d9071a000c004817d0a8e0e7423b95851d4a3a842418e4f0946159c26384c50a5a355432883f70cd61e8421c86c1802a009c096465180222ed2251c4a30a9217b67b38d848a672bbc53644a3873a11dc27a84f309de0764001800902fa0e7c7528ea10906393c141838d0a8e1524335844d099205b40b7889b1c42105457a8e9d08720f3c536446f8a8e0ec633587bf0f410e761ce83a50a5e13041d844398b9a1c1c2cc43b18a9237640be86cd1bb50e9e6b896c6874b15246de439d89e607641c68003001205f42a384bf0ace13141cf8ea51aaa58a41418a7d0cd650a42cc41d982fa07641f6828285631ecc35142838a9e15246d884bf0a5613146d58db70d9636d20ecc6250c52161c00481d905060e7c33d8003001205f42a58547050606f42b384c50c0e3a943d084b11b7611fc76142838a96152425f8dce83b3152c2a48dcf03b2189431085870012108c2b384c52af1076631286210c52000c004817d0a96151c21181bd097e159c34e87a11bf212c4761839f08fe3a920dec54b0a92373a073d1ff2299000e073817d00060a0c73182832329039e0de80e7000605f40ec82b1091e3b046cc8e6a8563039c0ec800302fa167c00483a51c520f641ce41d9800619fc0be859f0012153c2a481d907b2224421c888f1162439423b8489250e013472441d9801205f40ec847709120e94943804d1c3507660be859f000619fc3a88e31234a07641d4800921ca22c445988db11e215cc31c857924d60ac47368e251c3a4e3418682ab1ced0ac61d2848f1d2d039e0ec817d00060a0c33f86310b3e177c2a6854908463a8c8d287511d4238c42578e9f01ce0f647108bd71b9a371c6e487b50d39039e0be80030506469475080e70d823a3c1818e6283b305f400182830cfe153c2a482b103b20e9c74e41d9800619fc158817d0b3e00242a7854907620e9421c88890f8a076471188911cc90ec615880030cfe05f42a7854908ee123c237889285630ac40be8003050600241e683d91d3a3abc71191a51c960e92158c17d00060a0c00482b1079a0f6474e8e23092e0e92158c17d00060a0c2cf800907623a7424b82b10bda39921d8c0030cfe153c2a483a7876221a444684388563128c1d382b0892b012c90d439d912239aa141c67f0c62167c2ef842307a614cc328888911161f1442d81d925760e4c98588cd090a11fc01d8e771ca60e4c23f8485119a1524141839d1d823944713439d895e12542a5854d09de3712141c47f1d5a45c471141d9879a0ec2001c39d00060a0c0ec45238efe106420f80a501ae00aa237c7c5112a0ec47498eac87cb187c310850087c718842cc4283850611dc9ed42b19c660c3471b42838a9235fc1d984bf1b090766001800902fa0e8c72e830d1cdd06f6004958480070e740be859f0a9615341418003037a00ec6098e71072e3af4762885903b21f1476483b109de3acc2578dc4837b0e74141800302fa167c2918e470a8e3b140ec8ec9091a35fc2458e5d009206f459e816d02ce332405f41d98b3e12142378392800707640be800307c6188415880410076167c2a785491cc238dc34384391116216c1c9849508fe550c73442b182fa167c2a785491ce20e5c42c885b0f8a222c1d884390d0e153473f8d811d05000e2cf854f0a92) (ReplayFast.packedGroup 6 0x87423b80030a8e152420d84af096a14cc4118d85151254e427d872b0bca3a9435883e30d3a3a9c33f8dd68bcb151c1e98ec308f21e842798ec689f7000c23b84fb0dd5178e39e87a08a6711dc07c8483083612bc00184230f36104c72a846b0eea1512234c3d307b2388220dc0030a92108c20d841f1b0a54e4234872b073913ee39e85470f4113d627a841e8907131423b800309061baa255c51f28c60652241c0f9084645220adc47701f71bac00140f98846087423b80030a9603e407d8823083619bc335838b095e06f4262848302b6374a241c5bb250e00542cc415b8006131468684c70906152c0ad85e71ba1056e00186c50f1a152c0e581d70f023a9438b8ec307aa23ec24087f902b62dc207dc38d01f2108c23b80032a7203ec23984af004e107c3bf85b3073a120a07dc00308ee54e407d8482894716cc37344838a96360a10ec6730772107a07dc21d01f611a6001866b082634341cec39d07a60f3474e40fb837a131c23b80f9043a000c2a38423083e11a4a928ea51d860f5407d44698846107c25a85470f4218a41dd81bd098e0f4c1ec8ea11c4211a4434848288d315a4751808908fa011472740fb9c56120423c8e5b1d8e01142b4848301f60fae0d3812c843b152c2a4887281f3000c3c6854b0a8e072c0eb87810a921adc07c821d07d61324262872b25862e1c6a683371d321ac41e684131d290fae1f5854b1ba50fae3c081d70396152c3c680030d6e1b1423484a307d64ffc5b843eb868a0faa251c6b50a8e128a234c0030d6a151c23484a3828e18ec35844698a9604545b843eba5860ce45a2421d8d6e087207cc0030d6e1e342a581cb03ae1e042a48423083a208c33580f9043b366c26384c516c23674255833f258634ca07cc4770006160460e821d0d52152c2a483eb1c162b1c56484c51c1e0f4c2f285e301f2128c2348e9e894716041cf44698c2a507c75a40f98006160460e821d07b20f4c07c84fa843b000c35a86b70d5211a207cc0030b0230741f5854b1c1e1ad435b86a907a617ac10e8c771d1e026c07c43eb80061ad435b86a908d219fc1e9868707b213ec10e8e8f01f30fac07c421d8b02549a07cc54b0a9a3a7c7508e3b01f21174948821c87d7152c2a684a32b623a7c7508e7501f2117494883ea89f73a9ca8d8e2c8947530474444698a96153475d8e911d8603e422e889910ea3ad41f5821d1d9a39e4a608e4487c70e342db83e283130624015428383ce105428440038a92000c141854b1b9d05f620c841b0f3a01ce0f584bc8013079c284400382fa01cc1418003094619ac1c780090a920e9c2998468894715342a48423083212bc6e340038eb205f414180730012152421183a709460e2c001882309f6079c56d873d0a11000e039879b1caa108c0be8283074e128c25a838b08d60e94335879b0a16000c14180090f0e07440e585490a662ff46b1877f0d860b94a3589110ff91d6640c80028d83106420d879b28b511ae28085030f3651b21d2c18d27e105f62a78549050636c203fc54f0a9236c2001c28300e6153c2a6854902fa000c03f8de91bca37cc22f852f0fc101fe23582830a9236f426184c1084600240398283000605f42a484dd0d0601fc411841903ce0e2c28184fb0a5e2b6a03fc00305061a0c26e817d00e615243cd85010a5e376a001c28300e6000c004854f0a96151c2a68549084638146f58df7083a130c2608d9b170e383403f86c118ea208c3ca879b0cd6026c6aa8e8682fb0a0c0be854b0a9211ac1d28df709821b3470646c18a92152c0f084352b56382a1d2c28308d605f42a78549074a379426086cd1be10e96211800900e60a0c2358549074a10641c58a8909f50e96004807308d61d34001817d0a96151c3ca879b0cd60e94260845f1aaa140475d8ec3092e3a4c7528bb72b6e3b321d2c283074911a6234877e88d715342a48dc7050701cc2a6828308d6132c3608759103236e23acc4230eb215346e648198daa05f2360c2830d811d663da875888d70a0c0be854d08d61b0429585291b9637343658db88d83152c259c54d1b8911ae141854b0a9a3714039842308d651bcb05446b91120a0e2628073001205f421186c10f6a11ac14184b30eb314ac5e18c188967153c2a58547150e36bc5428419096a0ee489e87a088d711ac00484bf073e1b04001817d0a9612cc752852b08fe360c76183c710310a0e2a7854b192a305c3359601050636ba360c46b098a05f4291c6d10daa378227dc419104612bc1dc81e707de142227ac4b50f41128e7df841888d7222c26284bf02fa152c6dd852b1b810fbe3a087450b310766335882280e7108c0ec9471111a00242a483ef00e636141cf84c300f62dca1f7c009071a22342a481d9000605f421184a30a4613d42a785491b62152c6e783ef151222340ec838d001205f42a38423095e11ac27d845f08d236f43bf86c1090a107c72c8e4303c20384a268e288a47153c2a48db10a96373c5448759095e11ac22f84691b7a148c3608485009239623acc54909eb13d46de847f090a3b0227ac549098613042538b731bb2042c1a284f4894722340ec838d001205f42118ea3236e38ec3ac8ea10946469475347598a9e15246d8854b1b9e2a24257846b08be11a46de85230d822172251c0a508a6553c310838d0a8e1524750847b0946)))) (q (q (ReplayFast.packedGroup 6 0x131c3b084c907b51d867b38c5a87b731ac6368c6918b607ec1ed4469a8fe4824166434b8f4213e470243278ed61d843d041bd811e1b0c1269015275e09e483f927902a237cc23582110aae01841d4838b266e05c4257936903da0c9c0ba8103015600ac02382e50986131c264806f261a36c43d181bd05c20d2c7088fed1b3e384c36584690bd6276a1a5c1fb1aba0d2c42888bf273a53cc6d34d5d83f635e46ae84331bc906f617081bd1bf638046c981fb1bc91b0e6cd8c110d860932705c40908a51b0e04782030d85381635c84729bf305146f983309b37366c6fbd50d011d37ce2eb870f2a7d37c63b195709bdb4ca468743db8f5e179c1ed4deb9736526c62a4de986c20a526f3c1f50a2240926f2c5eb07b5378e28e81f527c1374e3d8872f0dc213526e6c5d70e0654fa6a5c62b06b20a52126cd4b2d8609326e5c4f9094d37263358bda91273c444494dc58c3a187c3d04dc18afa55ba6ddc5af2a2536c63db91589ae319b46b84427884e5bf21adc79306f90c9e193835a95fb303c08c8afc99ab51fc66a8db09b7315fcab04db58dfa04ec96993ea9b6318fc16443f181a60fc236cc6d90dbe16626d7d0f5054e47d267bc437293531f607181d698f70cdc67b4c59a8fe18fa627cc7d18b231ec1778c4e9b5b0b9c8294d9d80760e5a6cdcc6b05b230fa233c4670a8134ce3118d329b330abca5f4d91807e0e5a6c6c5a10b86417a126cd4b215e093487c4d818d42064c32d8d718f661a926a5c2591a953536336809a9a67572c14780a705990fc61f88822992b04ec9699492878b19ac1e2482b90560e82648d4911ac115860fa85110ac131de63b807d00f62c0a63bcc2b00f22c7263ac70f2c9930768c0830120a1224e4499106983355f499647c38406349a0e3c5e7038d114602a83870f8a1f0c2289520982f05c4b244c138c5213cc1fc4c07881240525f7c5ff17050fd621e93af07e92f0e2c485810c0d2ed6ad784092506003c008955707812e1e20483c0970b16d4ac24b7b844e0b3259fc6f5167d0eee33583bb083d1f5e3eb92c296e30ae404a4b6f8b621a5c32945558aaa50a25b0c5890b0218325aec6bb05f107262c0865281e311e42d7963a81d703ac0e480f0838f1ebc21881c691530ddc09c8808837b06f421984371b2513b62b088a909d92d5610b8f08968b10fca084b3d85a2032c0764b21885a4c82577c30521bd2b2668e93108577197c0c982ba958f1d8c6774a85851a029c6484243848609147974a7d96aa44ea536c2d90cc61ebc6b08437276528163d78d61086e508a4a1c1f327ed25062c3858f05ee0532488c341068a31b2291c5231b8123c64a189410055236e31083f89167164c2c2865a9133084c5f389dc911f223c66e48939e224734180907c8c13161c2bf86088bcb0ffc2f248918b1a1614304488f8b261614329488d8b22160c329488b8afa0f0a444c5870afe181a439c705065d219e2da93a890bb4d6c34f483f8812594240cc5a92b0e30523c6c021002204aa3c3c5c30be11e0639593c68eb31994b7346c3abfe0df4360c7bf0c1d1ace30b86408d532fdc6e1851d1b7918ee34b86588bdb08345ae45e59642576a2f1c7a92115151e2a3906108fe416a2a3c48b09024752299c5b92a6913ee994843e89eb168c12f92d1284256e2241d59724cd0bbe19c82e70dee1ccc1778bee88df1efc34f42ef907e2124177446b9822036480a446986de130c375441b8a3a07d4a4243b18a2623e21cec51528b907460ef837c83971b8c36d859881f719d43d040f99dae3ba41818ed080ff4d6c3524003884615343c081cb03a2152c2a7878700061b1407c807f01f6379c1d884c716f60e74603947109561dd46f6439d8a9e03ec07c854b00fe15346f384c5097e000c211839c8767173c1de439da7b21baa07dc0fb084651c403f40fb80fe03e4001854f0a9a14a4a9c80fb098a1cac6c6839d223211a207dc07f0a5614a407d418983160622141c04323310876a86860680ff03e403f41d7a8d21d5a0decd91086a37ea07cc54907661e040eb81cb0f1a000c07c8791037a1ca42a68dc705061b1426196210439105e135860e837b06f41d9c7c101f10e9e1a28a04850736147b387b30dd508765fe8b731bb20d14b0c415b88320a0c411407380e6107a07cc54902b603e4001821d093236f210ec15b0a92152c6e783a70846087423584af0d8108761d3815b043a079c20b841b0f3212c4282421d87da0e9c0ad80f900061524211821d07661e6c3598a89071a000c2a484230b3216ec2d9846f1b7a36146eb86e308d23764261806f0bce219c5b943b382b603e42a48dbd074e151c211845f0a0a079431d84f4874f0e9c0adc003111612640ad80f90a9a36e20adc88b000612644458003098a5c1a07cc3b3084603e4241871308ee056c2b7820509b1056e0ad848301f2152c2a6852b1b89056e1d9871302b5120e07c83a6876715341d9854901f2371a1d9c0f90a9a120c1d984fb1b9603e42a684d116dd13ee07c800308ee54e42a3815509b21c94395839d08d254fc2be85890ce6178c37744b38b9e54fa241c54b01f212ca237c5b70b661a7207ccb2b01f111a6234846f1d49106e0f5854708461e8420d838b0772000c2a4842315120fbc2db85b30d3a17b220dc4bd09f210621f1c8d52b2903e624180f90846) (q (ReplayFast.packedGroup 6 0x165401482f702aa07cc6f9858307160e3ca6b93870d864d0c374880900f24d2c4da89a913720d142a780cd06ea05e408788fe9013005c0c88155005204ac2ca880185ee380a3f3c1550b2a160c51e93870d864d0c4e586e91f210d6e0ce80e906c237cc0148595062e0be40aa819106b62aa452e854f1c210d6e52181f30a1652920cec0e906c237cc0ce80cd1552291c4a295ff06b60bbc552419d81d20d84285819d06b624dc9c39343127605e44ae873303e606442ca80290b06005c17b812b0d86255c37487a50d9a380c0eb80df183a437a1adc59500520bdc51282bf840605141ad832e83b70514a4c419d9be6076c1b0838d071e06740ba817b02f2293c49d85090f224c320edc5490a9a153c54f8945098e2a620cec36103e637cc0ce88c311fa0afcaff81db026e04fc42988012bfe1f9c1778ad916422a920edc8fd06ee076c42288511012214e52e8a5906722e7a404d16d15ca0ce487742bf86ee07cc4ae893b057e16542c185910b160e2c1c78137027e252425e870305de255a0cec37706c207cc6f98809026e04fc0ce47e7abfe04fc2638a4d05de2afa0cec85310021f9c0ce916d127506761c5838f28164c340ce8aba90030e2c1c7895d1582067498647e78fce251449d842d29351f9e1c5838f2a1a4c347068793097a526c526419d8f2612f2074c9df0322009400b80bd1be64ca4074819d1c2626fa0cec191004a005c05e850b033a384c4da419d816e07cc216819d05b652d454a419d871a0e3c4e5932111724bdc9e295f713520e944dd40e9833a4ca405b8191004a005c05e81f30a1637cc9c3950d01d22a8c554894514ca1ea4219807b1912073c40040e9953e28c44a88e33019a007c1c4801707160224537842900f63b6c0748edd07921f9c77287f50c0a058419f8ad8954707cc55180cd2a1a02dc285838d071e10b43d49321100222e497b93c52bee28fc03d8add929a0e9449d4a3f871a0e3c51f83a514d52a8ea8693870f7e4ca42c18591147a2b744ae842d0cb619b49bb950b0bbe2b943d6833f29d5067605b8191004a005c05e850b1be6160c2c886551c6e4e1c0ce82df1fb218dc54a419d816e06441c6838f15462b8c51a819d15960e941b9419d86ee03342a781f302f606743fe92f70fa222e409c95f912aa502c56a4e378322009400b80bd0b06164432a80b71c6e0b7c7d18fd90c6e085c4e54e379c26270a70ec9b106de064470e8025002e02f49948df31c6d200e40195f69c6f1edc2ca8583004a16442c5838d071e0df40ee820306ca1ddc3b2850905262f9c4f189f713de3dcc984842f0f5e05ec0878de69c3b00942c88e1c9c670e2c1c78139027638c651894d7157538b654088a91c57535c51248e391c65822714c6372a11388e3d6855a936326c41b88e2294e716542c185910712162c1c59243138e29cc10b8dee9c4f18dc4ef4e239c4607fcad585950b0600942c88389071e0d8c1b682931c4a1ba425381bb0caa2f9c4ef4e2583fe4bca711c36d189e07fc1b892f30b2a160c37380250b220e2400b838d071e030432d8a7f150e2a5454889df0a261b2c9298f05055247024d8c025002e02fc4d84e19937614444df4e0d885a10dc5514de386de195a3f0c38d071e1f82606c7331bc526c660686311be6160c2c88a7912f226c432d8a9506c24ca45218a8b0e6610b46f149b192f238344d8836f1c3130367068979136238646f98a791c1a25e47118a8f0cc226c417081f3019a0dbc54a87a7181a298a711d3290f7e4b7454584231c460d84521836f29362a52711c9b11c33277c709c217286138366f98e0d1c2638642c180250b22195c32d8e1d86ca0a4c70e4d7189f635c2710c1e127013866706836f1c320abc4468e1da702386e0f095aa9c3337cc709ca8f0cda13ec45a4e0f885a1b3a706d3871c1a383c1b78a949c230b9c4ce8029002e25740958139021e0cdc06d903e9c1f1654014801713be2a544bc82df0f6e02dc17a930d1f9a3e8c180812b1f1538366f98e0d13be29e44bc82df019a10bc33093009c1b1e9c9c38df306c2290c53c8979144a0dd40bc87330a9e0334217866103e63834014801f004a005ca0584e911e24c0c5484e0da9362a2a558ce0d0a3e14745584e0d930214644c84d939302364c4ba47c7a01e1f1c7c04dfb8376129a6fcc1190daa321a296c52d189d37ce33b838b071a03642104de5803e005c6d8d50d0111369e13d8a969b3f19ac20c4d9b8f322bd26c9c929003e0e2400b80891af301ec6668d5d1eba120477f4d5d88fa11e477a4ccd87120e3c77e8f79090e3d6a627c18729012a5ea1f93f5284904d61c5838d0196033409a476b87160e3c09c813b0ed5276e06c92928ed728a4a6b8aaa826b2a5c9498a0e8207556c487810302691b0e382832f03be4bca2ebc57d0b1217e442e45578e624ed43d286cb114e3332235d27928fd11a623582ca837b37dc0de43dba0fe51fc88c41bd837a183caff808e837b1b0c0de855700c20f6ca3f846922320f0490481e703c2162416493b7002601142eb828505ee31d4142808f0b1215f4aff836f189e1ba498687c1088a3b7a2ebc55700c21b0c23481e103ce4edc0228013011e51fc90482c90782175c2c480d12bfe37e417a876b200a03ea3b5c5890afa1f043db844524c21ba471a43db837a023c83f806f0752) (ReplayFast.packedGroup 6 0x1524a6489290a622534398850f101e156c32f866508462b92446c88d12f20db4139488d8b2a160c3748017005206440958273106e2ba4087906f26521b3456c4837871a0e3c446895726520db456c89990f5207e428e810f272622e497b883726ce275a446c6cd068a4ca44a8836d1252106c39987e78e622a6210ec21d0fce03a4499834514351f9e446821d04e603a449986cd0f4a28243f38a17097e284409d94cf11f61fe46b547e781d224cc689836d12d1087613985950b061ba41c4838b071e130c26687e7111a1e9436680e91422285c504821d299e53245d588fb12d2108c45f812513ce156a3f3c7e7111b03a450d47e78b2a00a419c80e90abe280a344c5950b0616442c5838b071e1bd437b894929ae24da139c2730b2a160c37480290b220e242c58017071e1a2409584a70fce24c492189651a2607c40878f73140214a44f747e78d1200942c880e90522160c00b865b10111e8e8a890cd053e3f3a344c58303fe14c413985950dd21a24012859101d20a442c185950b164ca41be87a30f7e19545f38a591262490c4f781f90a1e0d14884468987120e3c0e08dfa84e71f9c266827315162a444bc888d144909ce3f385950b061ba4266838f071a00a413982bf05ee0e941c4816f199509ce3f380e90b2a160c37484cd043a1a2424d827304ee0e341c7936d14e64f8c5a48799137e140436689ba84e7007c2c5823d04e62d24451468981d21654014801f0b160e2c3e1823d05ea09cc5a486888fcf16542c186e9024a08742c88389071e129c32d87e7134108762c1858b04391f9e0aa83170fcd2686074801f0b1608f4012859105222d6c12681c117ce2682344c6891359228e4b088a3137d26ee4dd89610e62106a503c38d071e203ca8a8731140e0e945094b93908a2992298c531189d2d561c5838f0dea1bdc7184add8a9a152c55b4a4d819a032c5264a99871a0e3c56e4a2787160e3c51394d71531238e1c5838f027604e4471471b8f5a0e2c1c7871b2bea1bdc4714b21946a179c5104b17883652140fc892895cb10644a24acd86f22a960748a1695472b141d28a5294b316542c180250b22162c52c8f7305222f9a52cc0250b22293e6f482b48cc319843318a4d953e37cc50b4a4785b203a449995ff1435283e16c80e9142127ee014801f004a005c47849e381d2280a4ebca59074a2b320f4c1e90f41271e02085af2b5256824dbc705065926c60748a0e90e30f1c1ff8d9d10e2571a1f1c8c1104e0f8a4d4c19b098e498a4cac5af291d263e1d2854292e300cc2d4958724cd259e3d48c88922b0b540748a08921726e41d589b4919b169c46648ff8b5e499a47ec6630cc228346f98a788eab17243aa48e3947a535c56042518c622e4a126c24d04a1228e4e589a5138e223619c94c890a70ddc1bc8a02908b0e2c1c68d9e90030e2c1c6866b0876106229cd2f7293910be4b8899d05de25b20cec353057d066e29587e081d326c4074819b100225e41b681ff033a0dc497989ff13f60bbc1b189d6833b160c00b842f1be600942c8853906d60a4c22186570182067229cc42f0a162a3c5458915152910be29c836d13be2234547842f1c4e2a52217c2df1be6159453c842f2365202605e8be690030c5c6f985830cda4ca4400880512fa26444b0842d2a1a24a45d6899925e6542c0f087770fb64e02402c1ff2b55200600f858b047e08ec610435b83ee01e4af7419b81d2066c4d8419d972a2a2c21b8a8e8337066c0ce835b03fe160c2c895ab06da19543f3c595005200942c881c106c60a4c17b8be713a60afc498435b9be61654014892912fa25b410193872b5625844ca842f06b6157e1b0853785ee0afa1adc995133a142c2c1859112ca195410b8637122a44842b28990833b066c3db8371261a24a20cdc155033606741ad9343002e055401483710256258403c83411de63c3418687751ea906760cd81f70a160e2c1c7819d29ae4e1c1b8898512c20d1409d807902c21fd445d855f265226420cec37112d9066e6f985950b06066c0ce87130dd21f9c29b938712da274c2c180250b2207041b182930cb62f9a29bc34502aa4d0c29b89d3134a01e410b8f0c8a6f1e941a281f70a160e2c1c794d7100201e44b089b917ba259c4db8537137d2006366859500520e2c1c68e2f1eda3dac78f820b100a085c4b081bf06c62002402c37f13c62c5c20183ff00e11f9e1a281f702aa37cc1c5838d071e2aa44ff8a3d019a535c9c38ac12686272c09d8079042e0b6c0b08c951e261fdc1ff93c8833b066c0aa835b268606744ff89cb042e01e41a08f0c86b74e1c4b68e25147106760cd81550a1637cc9a1819d00f226d44b089a103fe56ac1b188a3138626a421787a70cc2238c714419d8b0600942c8835b12c226840ff95ab03820d8c32a819d13850d6e1a0835b05b62d521adc5950052259478681bf06c63bcc17b83011e8106761498637131d066e1b0819b06da25c20cdc59500520d8417b819b0d8606741b68998833b066c1c5838f29ae06741b6899c833b0d1428587330f4a1b34999890911ee0db4a67898483370db44b640e99362142c6f985950052005c1c5838f032207cc70e80e906c206740aa835b05ee04ac3f38809144e287c2a780cd021e0dd40bc873303361ff440287d1121604dc09d9333145628e438184bc9013))) (q (ReplayFast.packedGroup 6 0x4d3c92583ff0216075c422817d086e2f820ebc1d708962a6a001c3b10005075e1c58aa9153e289c0eb894514ca0f1c1ea908302de3daa001c37509ee000c21185950b06082c3738a9107160e341c78a950a762a1c3d286cb0e6212ac2258a8129ae05f42638a2514f227ec1bb86f7067e1004b2144ab87160e3c255922a86eb033c1c6838f06ea2a4421284230b2a160c10586e707120e2c1c6838f105a484c543844b14f205f45404553819e082c1c6838f131e290a176c38b071a0e3c254817d098e289c554897d05da251227bc5950b06082c3738a9107120e3427b8425240d13de2ca858304161b9c1c6842f0716487c255c3c714c5075e37b81d6885f2a44212c6cb15290ec6067838d071e0dd61d28a4283b70e349198565246d04f6b6d8a90819f2a4425587a50e6616542c1820b019e1b9c1ba838b071e076c09e852d14fe2a1c365854b0a26154ca6b8a810dea34ac1d888ab114e21542b2856711ee240c3f888c50e2e1d4c547865f0bbe18c434e431583ee212a09ec13d12f1076e2558733027a033c1a48a910416165401481db1322260455886cb05ee10bc15f8b1683b72a2c0ed8c4f0956082c548838b071e29fc54388a11502535c27b41db8956033c548820b07160e341c78a7f151614ec72a879903b6535c212831483b70e341c7820b019e14ec72a80290aa6076c2abc20b09ad154e54884ab09ef0bbc51243158052007c012801707160e3ca6b84bd144a051c47881d7867e41b209ec1910b2a160c10580cf0dce2a440148389002e0e3c18a81d70a8612ac3998a8714fe04f468c8557025a131c54044ab819e2a520ebc0cf03ae1ccc54a4315952a147c53f41d7862a0e341c784f709561e640eb850089ef0e341c787910ace1402255c31509ee52040ebc50b02f216542c1820b019e1b9c5488029003e00941c4801707160e3c54a8a7f0f4a1b2c3ab81f3121212ac0eb8c8711ee23c408584c7100e2a042b280e30dea48349138a6307921c5a27bc1910b2a160c10580cf0dce2a4400f80250712005c1c780bf09ee2a5453f851f0d961f1cab6934e89ef0e2c1c781e5097a154c28584f70f42197c0678a9104162a5453f8a810f4a1b2c2a68c84862b033c105838b071e0c5209eca9104162a2c54a8a7f03ea04f2067c0cf071e49f44bc80cf0fc2142c0cd8a9105762a2c3d681f526a622e497b946a873b15241c5838f01ba38b215dc20b14fd033e37e8a87019e0aec227820b14fe14541c5838f14c60e742638a8108960eac2b29228873b298c53f81910052007c0128017011223c4096811116650aee0678423150e1cdc2a586fd06ea2a441c5838f14f237cc4008a0d151e298c33182d90f56179c3d1929c819f1bf4a3886fd150e05fc39b87b5073a2a3c4008a7901d22834067836f0eee277c13d8351109e20c415d86a2873b082c53f86fd27b225e437e8a87152203a43d5850b02fe1cdc2a583750052007c012801707160e341c788fd141a1fc442a88f9073a2a044d494d702fa23c45128a7903e227ca3f8c7ab07160e3c47e88c50f471bd437b8e2b15011bf65438a8b04161bf453f8a910416165401485830712005c1c783710a7a1bb4099940c8dfb143453f44258dee289218acd9b071a0e3c2848a7b0a01087684b847f20e9086623f83c7212d082e5488315041608641c5838f043a535c212842313f62eb4512457b80f62882212c38b043a0e341c7817d29ae082c10c87ad084a15ec2ef89fb21e622ec47b8ff7144915ee1c5801f0712005c0448f5714c514be3db837c86ff07e4b37421d89b6082e10584bf15010866105821d1576130c4a8838b071e535c518833f0272086456281f706fe1fc4a198a6e86ff29342a58acd0fa2086c0bf836b14a5082e1058315862a1334545431594c610cc3d68a6329e622f432e8315043a0dfc227c37112f10dfe0fd80b7167a03a450643158dfa277a189cd4d0d3d086e4c88acd02f629343e842198a5e1f82105c9fb043a0dc410e86fd0f4607dc37a83450276005c014812b106e03a4012859105221d3423b8389071e05743f887f30ff2227c41c88fb29da524c44684a70fc21b14ab4871d0f56082c4ef8389071a0c5410d8219062640cc81a83c90732138445743138712086c10b821905320c4c1bf83c920850dfe1c4838d2856232c468889510c256841cc9072841717041bf8389071a41e48449023206e0f242d0820b0082186c1cc885910b615ec3e4844f0be2085c4f7488d8a6a2a2a41bc389071e1eb40fc93ff02ba1b143fa84a7117633a23d1c10f12f11bf61b7821d843a2a52344c3630255198667287a28ab7454486682a1232109ce0fd8a04843b09cc34484c3043a156c55f86fd0abe28e22adc4c30dea1bdc2af8a2a843b09cc10e86890986133433087a90b2a160c3748a91106e23ec45f855b08460c846b08433172629c22adc7a907120e3c2ad93210a16129c092855f06c210ba41bc6cd2c6e1c5c19c82032b562c842afc5950052157a330c37915b22aec5aa8a6f0f4a1b342a686610fce23d438b85e7106d19863308837aa1a2b523f3c38d071e203ca8a873115451a2610e837904e616542c185910b1620dc44689570d121e94b1b88f51146254425f89490a9a24c440795150fcd24c6331866512aa20044a248a38d1258dc47d88bf11ea1e941bc838b071a) (q (ReplayFast.packedGroup 6 0x131440089b9121636d2212c0cf0ab25b042ae89cb0a160dc43f08e1912c1100e06582d101dd100610e8401125a01f449f440180f601e44d643b1855a40121d5c0cf07120e2c8ee83d523cd0c86067838b07960f5c8f5412d800604b419081d713ee18146f2827683af0d840eb432180061eec074832086eb0f1c7a5412d80061eec074812d06434db4176c1d1022104b617680e9064208741c5838f29ae033c00183890c0a255455e8a1914e204ec0fb80cb05a235ac03d87f71e8a3d1c32e812c864309dc176c21d05d7007c00b808885a7033c1c4838b071e47a48f083cb1e990aee2688446819f000caff800305da03a417582bb019e165400f85830b220e242c58017071624cc4aa80890cc610d4169930925e60dbc1b6820715ee257449489510bbe14743f742d385da033c4aa82bb086a03a449983211276250c169844886430bb40678955057610d407489330196198c175836506c62574980892885db000caff80e905da4db400b801f0576022c0678933125a01f400187bb05d6033c1be8f2103be0884088893685db000c17582bb003e0e2400b838b2a1a18140448af685d7033c00187130b2a007c2c185910b16005c07495ff011224cc52382d505a2255449693090c0a0d8413a81d724d10aee067893f043b57fc001421b8f7218143974219a1fe1352066c0cd085a4e5c190420b816e09ec7de4135848629f2067c0e9026a033c0ebc0030b2a00a417b86c2827b05fc0bc8a6b12ea14c429684d4826b033c19b801f0b1608f4014859505f200942c88295002e05540448a1f0af62884501813d026a1f9497b896d02f207dc490815500520e2400b838b071a0e3c095810f1dde52747768ef91dfa3bdc778819904fa35742708059016a0baa09ec5830b220dc40ff8a3d06da56ac4e98655146a09ec31b8f2a826b032c0fb815500520e2400b838b12da04ac0878eef1dda3bd477b82b9025b0f1c07741118e0a0cc2067c36312f20e3c1c683a5071603a41b28363019e0d8408894d715ba005c0128155005204ac0f8810f017a04d40bd812d11c628744ff8379019602dc3e887fd033104d650989ef05a202dc7c5412d83e205ec28b949d0ffa4bdc45c812d026a04ec54041358006086c265817d01921f42096c7a927250446088833703e2214c0018a3d145228b450185170982152c0bd8a2b293a04ec3fe80cb0fa1044619b896c819f00a423b8155002e04b41b280e9071e0e341d285950b060e2c37780cf29ae04541b08111133a26244c286d50896427a088c02908ee005c09685950b061bbc0128591071e0a440888ad11582150cb08411188ee0e241c5838d071e1b54a3a907d211a427c841903d164e14fc2b2821d0c36027410c85e4819f0cdc2ca802905ea0d9423b85830dde055400b812d147a25b436a811120c20bec81440c9819204d2001c003027a25e2001c003019e0dac521413d86ea05ec0eb8a8b041604f453f41d78052007c012801703ae131c478838b071e075ca6b8003019e2a441058a4314fe0dd4512836b02720cfc4bc81f1022214540bd93bf02b9080628a807b1dfd076e0148017025a364a0ebc38b071e076c54081d7040229e453183ab08524882100c1db03ae20045478a6315220e3c2f3843508da48ea0edca9104160e241c7842303b6075c53f8a79150237cc4008a0d151e11b453182d90f56179c4729211090a159492441db83b6075e10581d714fd076e53181db07562a020edc00304160e2c1c78565245229fc1ba8515089d000e54a80030576144c1ba4003876216542c1820b0dce000c15d8a910d960bb421281db0402100420187a50a9e0e2c1c7875712061e8c40744259d96159475f4401871648b42b2922685db0aec54886cb0f4a0bb4100854f019e0e341c78a53159a2d541d28ac50e621d5c48187e70cca2a921d8c73106e90bb6548800305760ec428c8e23117623dc17680cf071a0e3c2008425143e0e9451688a506c625b2212c6f706722c92200c5590b2a00a41c5838d071e535c2ab8401074a14da200ca9100060aec1d885191c4603a445e88e7117223bc45b82ed0f5a08042a787570f061e143c48731140e54342af8acb120227ba1d8c2ed0ab20aec00185950b06082c37380cf15220e2c1c6838f14ba0e94568850d1c4622ec47b871b067228f4a6b8ac106c6112c29f924a85db2a4421282ba84030aec548842504022a2c54a82ed06eb033c1c6838f14860e9454342ed9522000c15d85191c4622ec47b87ad0402137c2ca858304161b9c548838907160e3c57a86f314c614ec38b85df19a5080615d85950b06082c3738a9107120e2c5318201152a29e4365880108da2eaa100ca63057616542c1820b0dce033c548838907160e341c78a43152a29e41d286cb10022a1c23685130aca334a0ebc3b124c505f61bc89b08007082c53f80030aa6108c1ba800309ee16542c1820b0dce075c1ff83c70402082c1c5838d071e134c0be8a64840316542c1820b0dce033c548838f05da080453a8a3f1a5629a2100ca910d9629d20ebc38b071e075c242847f2451075e1c5838f0801000e1ba84f7084616542c1820b0dce0e2c1c6838f000610bc0eb82010ade1e5420c8a7907fe100691584792459075e5458003152a10bc627837509ee108c2ca858304161b9c548838907160e341c78519245a) (ReplayFast.packedGroup 6 0xc42e41898006062203fc00300fd1f9e0018d4e8fc3000c67747d1800650da3dac00319bd1e8e0018cea8f13000c6b9478580062e0a0c2c00303091e0e00191008eff000c89f476b80061dfa3abc00326f11bc600186f08ea7000ca8147498006503a08fc003023d1d1e001932e8e6f000c9b8471b80064d6a38bc003266102ee00180ba8dfb000c479469d80064c1232fc00325c11796001913c8293000c0a445a7800649fa0a7c003029d00ae001802a8b33000c2cc459585be34a22c8c59105323f122c8d0c105363eba2afc55f24dd162e7c4830d1f95160e7d28fb88af71d442b9456f85860ad44404567854a0a9c7f9455f854a0a9c809455795de432a2a9c2110499153610a8211061a42b2110c2d30422088419a90ae8a970cd41a089348a871e6c352453f8b0a1634306442f83ea10ba29bc1f512cd14c623c89c68a5b169c43842438482090a28ac7ab167d144e020915e89ef010447f43bb81ae0eea26ac66d16f512ae3df92dc88db1274a9c444f8876438a225d63505a50ec605183b087e319bc1f8442f8f523522201c1f528010b7614b82dc88031ea4983424f826a42ac866824f1e110eb6180917a8757169c31c417f82fe20ba1d2c9e9118631d445489d0873b0b4c56b8a6d15bd0d460138015075a04aa102c2050add0d3e1a8851d069d0d464c3850f13190d3e28b8ac284ff0d3c13f8350871f00eca95438d842a08444db438b91222d221c4c1791bf10dd610a821126b10c6e3d4856284ff09fc18d435f80f224f2190c7af01990bae14b80230426005440442d39416087610882132a1e0b1c3ca8b2a840319545f341dba1ce43d417e901e83af075c561898d0a2a2aba0ebc1d7130e14344bf41d78a22146c55641d599ba22620e8c58504221634136860a839b084c5f3419b860206620cac10f00f2057a0c6d0dd061a413a0bec4b507850576196832b0f260742012c18d004904fe2e8826b268104f6257907e82771c9439487a082631a4434c86b0825b16bc2d090da81d346d4824830d21a9033e023808a8193000c3a18747220100a63dc869e804b0854109874906bd007e2d88652802f000c36d86e32a05000e10e89fb04020094074800303f2488c46187af002e074c0e681d50739005e012820103f2488c0679405040204b4012807b28462822001c00314de04fc0eb400380061314100812d004a033c014801f002e132c0988089027a159409d81db02ba05f43b582df00f635ac06481f7285d04ee00184cb003e005c044813d0aca131409d852d032904f600b8029026208040cd893f027a299a0cdc19b06e9076e0968297071a0e3c1d28c4f0fc20dca096ca6303b60b4c0968a6303360dd4001801f002e133c04442d3825a298c0cd8375019e000c0148389071658b4426872b2a0d080653181db886a00920ebc025086a055400f80170806066e067838907560f2c8ef413d822a033c833412d825a04f400184d105d504f609689df06da04f20cac017005204c4067838f14d224fc5338a6b022a112c834417d871235e20aec5950b0616442c589471292253422582d2827b005c00184cb005213440988565098a16542c185910b160e3c0ed813b027a251c4a481192c2225340cd86ef28ea257209ec003098a108c06781f7021e04f40be8aab0ed615340ae807b01921fdc77f9479198d04f60878003098a04f40cd819504022ada0cac38f2c222a1a09ec5950b060e241c786ef00f62d1a09dc00309a2132c0ed8017005204c426280cf071e29a449f8a67027607dc087961102ba29ac51f87f3033604f497b819514e904b60968a8a827f38cc5378423004a19ec0678445149a01ec0fb8d6b1be61fdc50b865d05b203ba096c13f00de04b401287af084603a46b081fb141222dc16b866305b229b406592fb135a177ca1a82bc827f04b401280cf0006007c00b80e925e6080c504808905b23cba096c423004a19ec2228df3025a00946f987af019e000c389801f0712005c1c5838d071e075c97981df03c2080c21080890f3a241c25e82d9141e291c501813f280d04b601280cf07120e2c4e780cb05b229b46b081fb0bbe22f432e80ef06420f448ee4025804a10bc200807b025a10bc0aa8401003e005c201c08906e904b622789f7025a28d42178401019e108c0fb807b28661fdc32e840301d22862227c42f02aa100409680cf003e005c0128a350272022403d83750846113c56a96c106de2b8a227c42f02aa007c00b80890802009403d8375000600a41c484cb0aca04c455a8ccd1aba045477f4449912638246c7402581d2000c0128605025a007c2c5823d04ea10bc0aa82ea885f00940968003003e162c00b80e9047a4bcc10189550112181413a44258c0a09ba200ca710802543449f440194e203a4096801f0b1608f400180250c0a005c0aa82e287c71ee49bb4025884a100400f812d002e022c01283e3019e3cba1f1c2d513c5009600b801f0116109420080cf004a245479740258802005c00f808b06ea1094096858b0476033c0018583004a0e241c5838d1e463d1470f8f471e9208841e48f510e56182c34986971aa6241c3218f530b560b6c1f180e91a963ca21bac0cf07120e2c7a283751e8d1096200812d138626944d68425084610a442289b4884b26b40678003043a24b409c8d6b03ee1fd445d8425137e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb643d78663261e2a5c41992fb117e1fac470856101de52a4346802f0b3a4a8a063c023001a09cc1694057801a01c405e93cb00460b4c16c87af0cc6015c41988eb261e52a4346859d04e61acc945953c817b0b4c553836f06e20d944f0897b12862912038c00d00460b4c33182d903f61d6c03886370c620b4c28e93f90162032c16c883700de198c9ea85df03f61ebc99082d70422337443540718c6e0b4c16c866301961ebc03880bd27a20b4c16c80cb0cc607ec05e8833057a4c3c31986350c6e1ebc2a482110bbe043444387ed01de03b4037825300a6031c138891c821b0b4c16c80cb0cc602f441982bd261e18cc31a86370f5e15241bc82092796581c1c2809d00b2043412983d1018e50fc9fc87e30a1e1d3c40794590df61be42fb410d85a60b640fd8320818f21441698379041200bc1298c192a561ccc3ee88c5013209fa05ec6330c6e07ec45f87eb110a53d407780ed005e4f2c04b92b280e325ec1b689e080af22fc6b0402380e2003402b867b0b0a164c109802306da195485989dd08822e52011c67b004602ce3cf888e804719ec2c280230b26084c00a80bd0402258a038c2d30196003416c8057056e19ec33c837106de0d943db898d12f6258c4b7855102fe09ec4c38ce3261e1cf429583dd10661e8428088850962260c9e0897280af003403880570046064400a80bd016627740f982d301960b6433180b712862cf45288a450fc61fac43e88eb278220f452584c514ad02ce33d8027003a16140118593002a195c0e689d880af0dbc006807114ee015c9948ada80af153c0f982d305b2198c1bc821504221e9c05981790e664ca449280570162337431886ad0d16184447586f32aa604dc18e8333145d02d6828903f0606405a059c1910b2e009c2c2801514a2502c274812b12721ba452b810f0d9a4142038c07106ca2a4a038c00d05a6198c1b082d901964c044ee400d8332066c0ea8071018e00341b08a50801b0a5c16980cb03f604341b78361148a296c332851d2642489445b88b925f621f497b942702ee045c4d382d5296a35dc05980b50019045e10884252a1a295c5d28938801b248c169820904220164006882110524c7ca1282d5134e1d54212950d14ae2eb449c410d86c225ba063c07103aa066416980c713e229444c680b7004a0d940f98b3d15862b6c3f2817b069e037697b8da4818f008c0ea8015017a0b4c038821303f6031c4b1896f05a200941b2898713360944a6940c783f60b4c06380dd016e2cf432e88bd264229040128365159d03764ea802513d9031e0fd854905a6032c1bc817b0a2203744ea89e1123e0d9433289fd26421ea4a698731244a229445b84ed1bce185440786d3018d03760fd82d3016e200c59e40c78d9215341f08117021a17142f6407180e203740ea819b0046005413e836f0e7e031c32e88bd12ee4c8454940c783f60b4c06580ef018e082c1a840c780de08445a98697018d09f60cc8a8880e303740ea819b03320b4c1bc82150412084416a835104fa2a7449289bd0cca1094a86836f15ae253c56d82ef00e228bc63a8ab886a30b4c1bc8215041208444bd891b12be19941b784252a1a266c4cb892705de01c44b58c75130509f606e836f0417526c54940dd83aa066c0cc820b08960b4c1bc82150422032c168896313c227c40f981790a9e1094a8689f9125e1eb487980dd0749082e0ea819905a6082c54e89f1131a09ec0f980b7284a4fd459e420b8046075400a80bd04fa0b4c109897b0416278213ec27d13b90ba64b18027003a008c1088015084a54344fc892f0f5a043c1a294f913b109f6169827b152e02dc4bb41d5900a066e0cc82d30336264c0ea82d106da27d20eac2d315422b4c1b88ae10f520db41b189f514aa09eca12920b1065066e0cc8ad3154207540cd8ae105a60dbc1b289f514aa02dc6d3419ba96a02dc4fa83610335075616982d113ea0dbc1b08ae10337526c52a419983362a3202bc17903e6153c16980cb06f20824076880b0fc61f9497d884910fa4bdca128d7729ee509c9e2819904fa015c1748517022e1f2c43a953c8337216c011801506a221c4109819b0046005405e81d5172a27720ead2db0337066c4468015004602f40ea488d84221a5c137419b83360dbc225419b804600540cd88718c9e1cfe05f8cdc83370b4c0658d47042a008c1098015017a21c44af89b3133e07cc05b80ed0fc61f9497d92f7284a09ec4d3873f02ea3e8c0cd8fcc90e308445a480c70d2e07521a8c85b0b2e16146fa835090d709c44cf485d842209bc6a34351842a00742c2858d002a0d4471a879f25060f04449901b10ba363c1e48a6090bb164c5b781d490b70db485983711166226242ac5b713d501a6034920090a71f440e1484f815e18b4148484ba6ba4a9a422c0d700550e2639983889073018406744ed82f607d42764837886e07ec9cc4831814657ca417c6210b72173c941800f00220f041e183f9082610e41f792b90f42181c3d88532905b0a9c408480981ea116a3cbc7970f2a07b492f81450b4e589411e48018b321cec30346d983ee01ec476883c8bef21ac3aa45f58c5616622b8c5f70ae217d22e9c5d31aad000e00186d88c93000c32445d78006175a3fec003158d1fc60018bee8397000c0e5428380060a0a1f7c00307dd10e600184388fdf) (ReplayFast.packedGroup 6 0x5940b5844b0baa02fc0d1838a8c6b1ffc5ed8afa8c6707849f946118f7218149bb418b8042062c95b85088bef173cb524147828e07f40c2889b02e602143e8400987da1d14004842086ef0ddc09c95c88a7314e445c45f58b6232022f6c353121d1756006844b00921d2405f45d38b5e3ff2033c06700c607b202bc6ab00ad11a62ea8469182117162e285d3213e121483b45d388f211ec83e45c59076428a2c9c0ab03d91586382872e88371ccc20d45538dfa007a2a8c2af1a11153e1618d108a9b16c437e8cf88a971b0c1d6838d0be9078e34d8332817b078c05e406983c601a2066c1e3019914fe0f185d28a23078c400450f83c620ba098c1e3026104ee0f1813a8a1b078c6cb44f383c637121a5c1e3069513b60f18e04864f078c19344eb83c6190a272c1e31509138e0f18b5c81f7078c07d44d183c63d8a228c1e32c2d11360f18d54830b078c0c2444b83c63322202c1e30d710f860f186b087bf078c7ff43dd83c64eda1d6c1e3228d050e0f18142874b078cb14439d83c6418a1cdc1e308990e360f186ba8717078c9af437983c61cea1bac1e3267d02ee0f180ba86bf078c34e435183c64ae21a7c1e325d10cf60f186a68667078c3d041ed83c607b2196cf592c622cda190c1e30346599218ec1e300d20f02175c623055e0a3c42793ce85d3017c13593dc85c74b5496542d78b12160430542bd90ca236433e42b1902a1f24a15427f8b121bb213ec2ab102109ee007947684e70c643aa425190ca225452f4221867e0cf4ab1420b854e095c4b842098ba2182a100c5a1007e0e6a0ebc5190a1a336a0eac1f9068a10120e6c1cd1bb6373c28b8bfc839b0734601850f17f50736288851d1ba9071e2c785810cad066e007959283331c0437f879d0efe542a0bfc3a1073e003c967417b89e6372a0bbcf650e3601fc35185fb0efd04de3d9944482671ea4a0340cd8086512a063c1f9021e1474a5540bd8f7e1ae2059c2ad036a024204cc26f011d01c607f95e080af03d42408458804f1efc955401d816e52b2006c211003a003429f8d4701790036aff801d1a8e0034013807d06bd009e4d5807b1255003600e800d042a009c00a8e0300e204ac1b6844a803b015c00e80151b622e8a02bc2150422031c02b8099146e4d64063809901664ca484085df073902ce00e8211002a2714043838a8133015c04c83751445026602b80cd016604cc169809912a64ca4139894e813303340068098826700344e88375125e02661a2809881670dbc1b680b2819b015c06382d305b20b445198adf13ea0dd41b7836d12a64ca457089931a262b4a02bc0c705a6015c16c82d115be27d41b7836115c20bbc52a4057801a026402b8215019904367d18fcd06063f6a066c31923020c248654057842a084402b4071842a01c2063c01d002a57fc06680870b0a08442c6860b017b2d244d74099842a00968c98023a19a0c0c8ba400d85a6165c2c28023001a0b6416882d513ea27041b7810c801b008c01282d303f60b5400680c708960e34aff836d06c20dbc4d1892b12be269c69b89c8801b003433585970b0a084498d86e90ed21a7c29f813304d90096006802505a6165c2c285930b1a0b4416a8f73137a031c6784025887602f2011c00d0b2e1614011866b004a031c98d86e9013204dc21d836f06e20bac4f841378046165c01280c726361614374836f06e20bac1744133803a00549868088818f1814840402580461efc006866b0b2e009498d853f0d3d0096012801d002a0e34aff89a3010e24ac19b89ab00f63cba012c01d042200542a9853f01160e34aff81350a964332011c02500461dcc1b7837105d6267c2a98891071a031c4e84023804a008c1698597042a161410886e9135e154c2ef89b7018e28cc51d866301961e9c34688eb0fd60d6caff8934804b00942c28597021b1ba4066c01d002a57fc0448ba2804b1dcc1b882eb0eea008c0138015019a04dc370813302ee075c012879f19ba04344b1851b13e105de10a904d075a436209bc58504221634303826e819b165c00e85850422163400a80cd0dda181c26682e2822f0ce40e340ed83f603b2086c2d3156629244bf894313c9033600e8211002a134439582e28047108c0068597003a1614108858d002a008c05e80cd0dda133425f849d0786181c0448af7169209c44d540cd803a08442c684cb098a1cac42e953907862d2484087ff135502f633587bd01321cac35240238846003401180bd0cd6336404c40bd951a10dc5444023842a084401180bd0aa62244391832d018e28cc21b8a2e818f0b4c1089454817b270421b89bc8047108c0068211002a19ac68d8023049e10cc4d540998b2e161498d82b10dd1008e4de800d0cd6165c10880150f7e4aac98d838d145e346c09a8220801b008c00640719e1252847964057a27242ac18191408047008c53b402f821e3e2a011c42914c1003600680231922003403880bd004607ec16982d90cc64f2cb038057018e1d6c169810d07be0f841c280cb05b20824066925b106e4fe4afe88b7005e01542ce85c1114e190496688d50e6a026422884ea819b0b4c08681fb05b2144427184e5019a50fc32e88bd244503361c281fb05a6032c16c87af0a92198c1bc8a6d244603342ce88b705ae00bc02a92fb1092203c60c827f057904361f081fb0196)) (q (ReplayFast.packedGroup 6 0x100402588a305b9100604880b306c606a4b0181ed0b0e5ae2154cbb305520a9c49742bfa9ba4a8415f83d12dca0a9c7d542bf854a0aa4a6e967b2541050e1cd82970c4623840a1876d0ec61ddc3b9836506e24cd4ae5850700220064010893b038e1f4cb3680c50b720ccc699893f0d860afc3879329025611d426b4143852e23841cd86590cda1efca08880506e610041ac819d0406050ca3f84fa88030a5c311865b0b6e0dcc1a9835905b60a5c32c866d0f7e0e6ca088423265218c44a483ad18de31a414b80c30f5210045738b9928a62e6a200c0b719161004085830d0b05252614b86590cda0e6ca0880c308464ca43188c6f18da23ae36688eb068a2c3c80e8ae6928f0b7c5884945852e5b2447590fd2396596469649438cda0adc16987b90f0a0cca49dc2b705a619b4325893b1dd51b3e5ce86cf18ad24fe1ba823a927b0b7c63c493b86660dd42b7823a925f24bc7d449399fd63fc41e88eda926f4ca45a249359fba42f21edcfab053642fa1cdc3db0cda0e6ca088933a65223b2498d6a3053a5442476d3af087d216e42d92529153121c2e2448b8b8a122c9a74835906a0a6447296ab1da1220e07180e51da20a6476947438c3e11263a1859887370f6c14b827707361ecc9bb8365089120de00788828ae3368c4988da887370f6c336846f04ee0a5c1cd8449ab96305cad5439b87b619b4a089329073622a21d3c5550e1616621cdc3db0f7e19b41ac833308de188c994950d056e0b4c115839b0f0a23b42cc439b87b6543413b8229270e0224016866d282255b4ad581ef052e4ca41ac839b0f7e0ccc1a9836308de188c41b84230c62166c2db83a70ae23734224457189b612d422443a788ee01bc1ed867b047e0e9c3898d8f112651442b845e396d20cdc69d43a789b612c4253850b074e2ddc5f88da9080636821d3c5e31b462d8c69a83a717d9178e49886cd0bc524c65b48bad1a7524be7d583c91f69086610c84dc913b227425384b109b524b61778da0925716e43ed492986b20dca493c405094d2496001965a92471edc1b9492187de2cba48fd0a520f60f5c780491d9f363b3c1eb8f8e92371204245900a88ff3e3c7cf847f1f2d1dbe3b7833291870d94ae54851a0720a6c7cd47099f1e0a6c819462d8a7e0f022b7c70d0e1216621edc2b705a60a5c428826f04ee4ca411582291206246c7d0856f122e0f6caff87bb1c4a59240449005008e0ccc37f8dcd252618b49a488c3039616f21edd329122e30cc7d09387056e0b4c14b96c9261a080c04287b705160dcc99a814707b64a4a145c2b705a60a2c1ab85a703d9246e0218d172d2a4c3410187968fff1ffc1644917888a498446349158ebe0cca089c6eb0226157a485c3ef1213062428348c3918604bc45944e79862139a481c0d9058211149308916920318a419946ed87c21bb247fc4cd088d23f644d907e8e431c8487845678ace441247cd3af202a3262451cdef054e228a459cb7f1f0e0aa4813485b8916122490a44d7894e135a428c29704ee2144459930c90a34ca414b82b705a6216c42885912c924b6247ac61f027523ce4498e0307ae363a478c6230b31214614b885091df23bc69c833716ed23be19c8345168116469d79261088a1642476c55509b523ae7f482a521f92396862829b1f69162e14c82a50b15238e25c84da8227238c08982df1c01044e16f811291c71b5436882df1c2d23861ab80ab2b952316885923891870b7c6078afd16d922fe3b1876d066522ce3b68658915f099440748ab8f7e4dda454d47f087d229e96184da914b17bc26d48a3a432480c7b083c91ed1228632d87390b31227e3c2872e82db059c0b681ec91332e2c7f2489189e60c9c32d4453815a114a42dc67510b5223eb2d950a911b0e3419484f30b31221e2a0854507de5b320a4c1ed02920f7a442c23b0fa205240f6488380361f9a43ecf1d22420f64899487597420b22438c4b5066521ae3cc87910e5d06de8a581b71e1e0f6488141b787a60f5478d41ab836e06ac0f6485d8d66407a42dc79d0f2a03140c9861d2872000c3974851ac4a591a0a9c15303d920f62db8bae907703fc17a475b8c961ecc098875d0eb520de2dc865a90671e141af482f80960302414c04b2c95208625b83be901f168482f480b88de111a401c2d1187920062d887d28fff010cb2547ed82d205c40f647e5ac921fea3e5c8d70c0d1e8622580c08f3f0a5c32c475b86ea16623a7cc172c9205a40f6473f801e0124693823c8e771f440f646ad81fe00aa2abc6ad0aad1cd639a8fb70b3a3ed239ac5a30b524042398c3070616437a391c30721a91c0686f926d238d1bf6463888323651bee183830b24dd1be67d9912f21b11b4e3b183a48d930fbc28046bb8f261e7435146b98c2a55ea359c3070616448a198c1110662173430346b186ae0ad234ec6b10d3a32aa358c43308523312356c30d18390a8686c9157054246fa353cc330d191a762168cae87f7084c1fd862d269253ec0e592ed2aba181c0f392a68d1b53848c844578b5216b485443e990ca22541f4800b08ad071630a81c48d1757fc3074679a7d202c42c890d5053e4552332d087061a444217ac38d05e9195e27e81e88c870fbc283464181920cca31bc637060e0bec82c4637a0ce0c048e445d5885210cc638416b87aa095c41641658092) (q (ReplayFast.packedGroup 6 0x11dc1c9413181f2050c34880f30f7e0a5c21292f309d204c402f828f03c216dc1ed439b82861a24a08814301f203cc14b86671b920e6ca5f88e10aa11a2607c80f3052e19541cd867181f2050c09880f3052e195434c95712a7e12d4279865b0b6e03cc4178b2882631a6400684251b9a1cbc2ed84f30262072c42a4655a97e23843118551adea1d3a1edc65b087e188421042a58df20a9c152900c87373e8407c8bd907b5050e0a195ff02860a5c0798e250f7603e42a8826f00be0a3c0448725008a14dc1cd88b28c5f0cdc297439b8ee616dc14ec4f30ca90a3e9b9872f0e0a08f20a1c28f053a0e6c10180f901e60a5c7d0826f02d213940ce8357028607b21cdc0f30b2a158414e828f06b30d1461942df86722cc2154c62b06b10a7614780f901e60a5c02185510b2a0244101930d0f261edc2c886cd07360ce429793e3028a112c1548307053a1baca8d84c320fe0b7c49880f31a0d0a7614e91368b1718bc2b7455181f2141e0218297058b5a54b248d1710ae0e2a147c0f3052e1654283828f0ee60d94a09882e851f0a5c07985511a3a141c2ca8b5b058a20bc311819d051d154614b80f301f259246cc85070b2a0b144174507852e03e43cf876d06e24c343f243db8ede1e3c1e482988537400c2c585830536302214cc3db05320a947e144c59f4230cc1a983370d8614ba23ac7b30d3d0e6e14b809106f70dec8b0829921f50dee15396c481230244051836305190a76153829d218a42ec38a90c8819b010cb4a80cc858b16dc6dc8654857f0f84a5940f988ea03e435080f306f61ee434f866704ee285415f8c99058a301215fc0f3142a11d407c86a1052e4ff464e82bf003230121bdc47501f20a5c0c9846e858b0a5c0078019052219c207cc00d08ea03cc14b82770f7e03e41b887770ec6192c322836501860a3c50a84c50a7e0b14419866b0d2251c40738678858b11d407c80f3052e09dc1b880c30c8a0d941478773105e310a07cc0f90b6e0a5c41484750cea196c34888f481f309dc0798a1508ea0a5c33a86912ae220a41bd82c501f216e494193db001e0c2e26083c281f309dc0798a1508ea0a5c33a869106f60b1441485072ae208dcaff87bf0aa21dbc3c783d701f2400caff84750f7e43fc33083c3061609ec1cd4551a97e188c2a88d330022008434488f286f756c440140f986c6143407c82a506f520d6260812e905311d414b8193282220a4098931a82fb05f4279482981e60a5c13b84750f7e0df40ff82032652064c4149410900709dc0798475052e1efc84290b906c606ec22888f31b1e380c13288029053108c3189631105120be801876f0e2a1982414c2970186310c4758c6e8fa714fc1e187070e6d1f36961907e8f1f24d414c82a51f810d661ac828e8efb101499c476f91ca0a641528fc68ecb10440f647099ab624b469a46758f7e50448708bc88bd718b46f883c0858b131449582c48a871e442a1447581e611d2297c2df0a5d164616f96b48ac30b7c59c453785be2ce40878c9e8a5f0b4467a439b8736247414d8eee8a0f1eec2b044d780d20f0a23ac27718811006152910c87371c241eb8850858b37bc15282c484673294153906483431d943b7414383c25bd42c383de81e703cc9d784d70736050c0798297011e57fc0c981a10116010c9948590828703cc9d784751ae203cc9d7839b05ba10041cd829701e611d43db876304665c040a1447581e64ebc23a84d78cda24da262c835054a0a6c47283db07a23c1a23ac0f3275e0e6c16e879f0803100416482c70cea329c64c440181e623e21bdc29b1e0d0aa614b8fa12bce139a119c7b701e60a5c3b9856103262cac16541518f320d54197414385920b2c031893e81e703cc14b81512bfe064c0d0814308de0e6c0de808b05ba033c02182a8836f0b6c4a341a1803220da0a8c39b011e03ce15b82d3052e0544aff8203032603cc0ce87c3028a1f341be8185124503ce0d08143052e0544aff819308de080c1cd82dd052e0afc93c947f01e6245c03484c7077d068614b815104060adc16980a32bce06842d3817283430e6c0a1829702a257fc0c9846f05ba028caf3804b114649e431982cc82a3050c14b81b70466064c2378297036e08cc0a8814307360682119c7bb0d861584979840106a607fc3af8372836f05440a1839b046606da162c93916fa0f5c3c742338736050c3dd937705ba0a5c15f927928fe03cc48b8207098a01a41df41b7852e064c23781a1884e0b74a6e92a10bd601ec4a34175928e24f40d082971a261df20a8c14307360a5c05883b1058a10040c9846f0f9a0b740db882909ae228ca3f80d920fe4ca438781512c620ccc49e837b0f6e07b40d08175035214dc3be41b787620b14200839b052e050c0c9846f0f9a028caf3823328fe2d244a3882f036d08ce1628297076210040c987cd028611bc05195e707360adc16982c1046658c44a3847500960244059888488eb0a5c20081930736050c23782dd0f9a06dc451947b20fe0d4c96144018f764bcc63983ac858b050c1cd840103c20b1423792f30a5e11d45e344d782860e6c16e844511461f04316447583420a5c21383632c061b342c78db905e625120dbc14307360b747ab81b70c5a0a9c3e0891f24c23dd40ab8dae8803100414b80a3195910060a1839b052e0b04161927908de) (ReplayFast.packedGroup 6 0xbbc5a140cd811a45448c882a31f9d02ce01f9016811b03340a180b3052e03cc046868918821eec1be81e115fe0b2a0bac85d0d660c2484b414381e60a5c04680b302ea050c13585b1019a21d20a1c0b3011a03cc14b819301e605d414b80b3011a16c4089826b0ac20674979814303be1984198862e833b02cc0798297072602320c9d5ff0725044e08995c482eb0a5c07980b3011a0e4c2d8826d0a9a0f6a089c3652825033604680f3052e2004059d50d019a023c3a180b301e60334302826b2652339461084db0bde0b7a07cc5fb0d1e1a5c2d8800d0b32039c310882281a30e343c140cd81e602cc3a1808d0d2e220c33c40b381a2023431180f30d1e1a542d8800d2b56077c0f092a70ba216641c680b3018b15bc19740b381a256ac10180f3052e003404681e1254e17440ef85b10c46166405980c5019902ce07992a70ba24ca4046868f0d2a003414b86050166134426d40d1811a0a5c07985b1282603161b287da817b15bc9b440b38d1e1a5434b85b11dce0364a3d829b1a1502ae05e83e1094d02460b7826c811b03cc048808d0d165434046c0f3011a0a5c04880ab0166044c0db8c33011e4a840ab88b325121eec1be81ff1f42031416e80d109d603e42e8900500d606741e1411381661eec055808d0122003407982970cda17fc2fc8fa10a963f8438a40b3812203cc307808d01564ca407984db01222d847d08c33016616cc08986fb1165044ead581e1254e07fc13d8e150bc24b0a066c2931dd617447f040b3ab56078442540ab8122023c167808d254201ec50a408d822602ac14b80f301221eec1be80b3036e0234af380cd058a1c9c1d880c50665023604880f30156044c3dd837d016606dc0f08019014659cc046890500e21b0a059c1e10f7600342ff85f90cda4e04953854b0166003c70a40ab852e064c0f196252bce024404780ab05960b140f095ab036d02ae079809126520a5c05584270c12580c1b1836505b605d20f1c0f30122023c14b8ff92bba08cc50a837b04c201ec1688b04819b215c0664113852e024464680ab8f7e5982048c0f30156180c2fe809103c6003414b81131f421c9c9948e25122e19dc275835f125106762608650822702ac7128bc681a30b3416484eb01a24012055d3290122078c07982a5033a0d3c98687b704060a947d0809104da0b0407985d103c60a5c44489170c0e16d4055828b0226049c02740ab85824cd41499293015623f21a7c2a503c630cc04893872d910a9614b8193012203cc152826b0ffd0a961368297054a0d8c06142a5852e064c04881e301e62224481960305950676135947f122d059e69f8d3d1a8a34bc7078bd081234ca414b81e302ce024497995ff0f7659240f081431f42245c154884f193a10846e68332812303cc0b3829703c6064c0488fa11866213c0ce8203111219d448b96f506ae108444d84b2833b16541a285608123078c2ca829701e6059c135804301220dec283930d0f264f8c19c852e82cf0a5c0f180f302ce57fc2b0819d1f420aa427584c5186d06760f1829702ce57fc2b080f30bfa09b40ce834f05890676aff95e700e20064361823c82cf0a9414b80f306b2080c1368fa10892059c272819d06ae0f7a224d3471a4e0f7a1acc2a503c616541ac8560854b0a5c00680f3054a080c986826d0ba21cfcb4a8797013e579c31942a583c60a5c2b082a52d3e0b12152c5610b2a0a5c04895dd2a4601242bf858f06c60d9429b85910dd21b341a2906e83c703cc28481e304d630820f1d3290a124e1ca8680f30c0a1d0c61988ef01e61d0c95082a511664a2403d81e2854b03cc302950d0e86137461992a102ae078c24e86fa83c71d0c0798509184218142fd86012a1a12ac40295ab03ba4a843cf82a509b61efc14b8193001a11240f18c0709761f8457c479f81e61814a8684db0a1230843a184dd254256ac0ee880509560a5c0c986010bf6003424b844903c6301c3f088868f1f1eb49ab94f28edf130c388856787c2249a284d50d0a11078e079856701f20f5425a81e3118d142645680f30c0a136c14b87431f420aa40798605032630cc16f87bf27bd0b7e16882df068a31ea16fc2df167512ee1f7850909760cca3a1cbc7036a56aa344cac90eda1a2238ad00509d51b4e05582928d131a24564429d8b620a72344c6d3262103160628c2e811b0234162467581e60a5c44483931f9119c62d585af12b244da32ac5b307c21ba22c5c57f0679139e0528420889303e4950419fa5f2067a1efc5d107bd1006087906a87b72e8427543938b621f2a1a7c3b127fa13aa162c23306f6055c27342a786660d3c224429b8e861552098c7990b1503e62b383cb0802159c1e5895b054e3fea079c0f9026203cc14b8df7191904c607c8297026203060a180432d2a1fb404f80c08287010c1624131828604c43d980f901e60a5c14d869f0726220214dc14302621ecc00680f901e60a5c3b9864b0ec6191432a83db03260ccc2b7950d06e20d94286829b0aa309ecab643db828604c432586450ee61ecc006889e87371ecc3e983328263050c07c80f3052e04c47d0846f0727199c14ccc37193a5bd41ab874e8263050c14b839b0cea0a5c07980f90caa04c4338829882630a5c07980f90caa050c098876f17b21e3c2d086910f7e19ec11f942b11a2218415f90031b2a)))) (q (q (ReplayFast.packedGroup 6 0xb3c26d85ef0566226406f82de914b0aa449782750b2a01dc447864f06da0f7a447c8a5111d01de497859504ea19ec0468b8923063cbc89d918f161601dc6c6492f85521a5c497822c9257460c4958f2e925f0aa415984fd125e023426d85ef04da223a497c2a90d2e460c797918907aa09b4703492d83764f9a14dc29b2c0524ae1ea918892531a8c95581590d3a4622447c88f185610cc61a42a985522336350834d08dd0aa63df892908460aa4136837d03fe0d841b7887189fa2472154c9290d26108c3df837d03c24a9c0ff84db0bde030c154892b198232f458f877b19250aa6254808d019a0aa443888cc925713f444748cda3063cbc89d9191120e46145e988cc92531efc1be81ff0d464aac495836f06c2039c8c491451e96353412589289257056407391889253319448e491181520fe2447cc77171d0e5e9638396885f31a46378b9d085e315a434c911111e0d0c5bb437b801a55741bd934890bb21a442e43aba58e0eaa2b8caf10ae2249ea4d8b4e8dcb1b7437285989247112c05f44a387c2128a48fc91f06120bfc785491f9e860bec78f491d98ae2e74637949b18d1245e12a82611e29240e00783c28767340c1d94901aa62499a3a5c62b0e9523f61b28c2891f30f5c13e42a3a1863ec4151912891eb107c06b93dc849f435479a825b231104d612784fd026a5aa2116d325045a4622479cf3d1e120aac76a485d90ba2c4c19c8b0690bb0d1442e48ef9e1a3d54181830d1e8220ec77948eb80ce4f72472d3dd0036250219ac8e5066a0d045a04885910a0d041a18b6690b7216c1a08343165922164428c6091cb2c2c19b8c4691c30bfc86548d78f760eb4463c8c706820cd458c48c796060cdc613486986820d0c43443eb89360faa0dcc76b083104660dc83c2822b046408a8af291671ebc3d38dfe83734c5429f41ad837206b40f648a38ebe0e9244fc3ef0a0919d60da81a903d904c63ce81308b8b15f49bd451b8a3617142448674911f24445864625961e18945734885868a2c2a312cb0929362c521f9c62507e5220e8218479209522062be858710011b9e39886e690eb18941fc4869866a2d2a42ec341066e314242dcc39068a2c0a3d8c7b10e5d12ee3db84ba90a3213c1b0955c8c4b18944804753852e1d4a0afc10f02bd212e2c38a4e906f375c6ef8ae917fd20be21b842d1b651cc63989017061241420c6c18d238d1536294854c90530a345f34821a1a60c34823481984c6095488f480f82b20c9a05cc5a301711c8e391904890070c248da48019bc6194a304c60921e91ffe3dd82ec8e8702343a147e58c5e0bda3f0cc2d06822c7a3cbc62f2ab5141e5ba843716e502d628380b4807f01043cb401f807e007a3edc7b1113d11ae23594c285f355dc17c47cba75e4cd44ed479f98c6315462e841b173500fe2c3857f0c1500ee01d803e8f2f00e401e8f8e8ef30184602475b997e10dc65e4753909e2f9a3a1cc2d05c232fa39fc4650d911cf618691a08e0315f446b41c98b1e0722367c7990d9d15460b785508c831ee4320455f8abe1c02150c08d0541005e10e8016830b07f40c245538c3e154a39bc21d0ea51c5e10e871685e71afc179466f83ea4ad2004c66f0011144e04685128e33192c322800d0b311c5618691ee8e2307f45f4470b811a49d2384c2ab10311bee24895368dcf4104866830d23250a7e80b9031053e3e2a0acc08d02b11b3e326800d0efe1c6c2ee46b3a19e467c1558fd08d17023480b904f05563e2a0bac1752a0d175e2eb8c6884871adc1214689961a0cdc624454d9b1636245f58b5f16ca360a195c54d1b0903160628211065519de15a862f052919d623e88a9242519867a5825721e918be1a982b481a31ee410a868f01a1182612c91f28bc34e2c13b40f381e62dda2ebc6cf18dd16ee3dc872e8b2b5adc5dc45578aae2fc22c8c7a50d9a1c622b0c7091b45156e20286c88aaf2f8c5f982ef179d15366c58d5929362faa29bcc011bc2526c6b345319b522fc4a4d8d5e8a374d3c245920f0b8914662ac851880db053c257806c8a331aa428c851b180514be3da833286f3192c3d987370bca1552001c60506f24204001853104dd000e84087b300050de63d986a50a5e1a82001d4fd0bae223c1bc80028a631ecc32586450eb6227a297c7732cb50e9e1d383328a131ee42eb45078216155a27ec135219a3c3412590ae84871ad40844135826a090c12b82551e4513c63d184ea85e70d5417944e5a0920c348da44d786660d5422844d189e214ea262c3e12a4912ee39e833288e7323c3bc871a889314fc26b41898312140a213c18910d10f7e5cd8b0b18c62ba462e43db9e9e47e412f90f687631ea49cf432d865a53921c9c3e10dcd00fe01f8f8686f71c1c15343598e1617721abc66d17a90d3e8c19187231a45d48c5853121990cc686f829f22b50b7e6368b0d1892532c63442dd811a3f44867829f22a50b6e243885a85a32bac167c2cf07b20f548f142cf9e8a0f4c7a842c58082170c123880e854b0234580414d8b3215bc1c6814c853718ac19941e58b764a0a034c069104207b2082c1450e1e535c2688333020a079426184bd09fa11ca145cd890d9a362a119c5cd0e21078e78483d5219d06de78490d10796433a0ced0db21a20f2486741938ec6187c32d4143811a156a079cb7916a2) (ReplayFast.packedGroup 6 0x257e3d687a919cd00ee01f803a92bb0d04a684803a306265486647e9a1aa200c8c440eb8fd203aa419c5b1106635d24adc5cf170d174e23c85d28f1f32a4660878f1979256601c9266810300cc04040a782460474109802b0fa2029a34ec69d118d255e009801b011506ce0d9837892ab0f940e644bda4f208d412484bc92a7468479f83d7238925466498cc119860bbc651458b8b0e162a4a7cccf0bce33423c5c78b2cf1222e4459282929b0e9c26d43ed82fe12fc960422d871a08b4199413187da04c20ebc1d7197925262d4898b182914fe29f83c2928f183c196494586c20caa38ec5e70e3919c6338921c87b71cac307425b84b60f6a13fc57d04fd250611884bc8c6f301457b41db8c6e076a49fc59f2266169489a459f8b46167c2ce9136926f53ec99a82930e8a1402494c3611239245ea6d893e854f0a9c0c7481983764b7a407d47300551c360f981fb17f904b609690cf0b464672339ccc1197a2c7c5d68c92830b13cc0c24661900e203c28d43c5878a1a9207dc70d01f518262db8392869719cc1a5424f849e245c330425d84ba2064304425da362435412e9188915343f412c91fa91473ddc80380df2369138e34c86910b1a138a344c6892d7e095c13280df1f69177619985dd07dd02ee09080ba8d67228c49b89288ce7223405e458d845e2232285c7850b75096e12d8f7f04ba3c6214fc08d053d0fae04686b2803b023400e40fd81fa0faa245c48b0a1622a20d9c673036514262c685088d5b085435648f1842623c23b7c7930edd0fee2d983fa8fa71e4c3e9406d801e01b22a5c7bb0a9502ae3df80aa82270abc089414984220522446c21511190c860ee83208db310d436c448b8722122a454c391115101de01a8076927f338466b8517176124f60fd8562927702dc7e7493982520484015493781ca038c771493598b2213a498c32d26a204d2286c1e10a19156e2c4855a925f0b0c9ee40cf80be033a11ad27913b608d2495c6410ed6208a494cf3901c23f5248fc1b1034a0e2a48dc0132dd923f6320841e91df46746dd90da8903231c82491ad0902465a46bd0d9132a466a463d197132a4352457d1a71aa23cfa273c4e71fa1200644488008e2f55442b8d3af0ae1036668580d501b20efa2b8c717202a15f4af1456198b255722abcc631bd63172298c5570ac215c46898530911f223c82648a58e2e3042451d1af2002037c7b848998aca146a447ceff01be3e62438d3af087a276a422ccff08fa34820d3c1a7072d1d2e06f8fb88e63437c40891a08e2f4ebc80a87171a460b1a344d0d9237a097c79c4235982208d45df80630841190606988448c4b3d9c9328d8686b3107c06988da83670ee41ac41a78366069c0f645d583ee2f022cac5c3090508c63c982308b27061c2814397801e37f2118c7990f3a0e9a0c2c53f0b3105161188145030a4cf20d6c1ad0a890b7e1cb863c84cf0b7c19b83451941096e12d826722590bce6608345163d00a617980288adf1df428d447f88fe246c5e68ff48a1b079c22444fd886631a200ec1fb00390fb61f6856e84fb46448c190cd04fa3f3a053c0a702d9128e208831c890b228c3c04023aa1a008a1cec4b507650d2e2b793e285ff079c20f42ed814e164a0c7c0ff08a1052e0a5831d078200640c742cf877a0efc2c395ac858b12143a882ce84c71ed496b424989620d2a011d329004504ce24c84a280ef0f5c457402384c6008c13a836f06c20db403b8631065a10ba03bc0770f720b14131836d06c20dbc3ff802304ea003428494fd0d421a7c39784230cce072c0998249073904ce011859504ea01dc131836f0ffe04ca131c023058a01dc3dc82750ffe0df40ff82ff05d90926130824904c63c92176c275011a16546138c3516062e5c09c8549021e2ba406d88fd18750b1603b87b905da008c13a832d0d120b121cec625073a0cdc6258c451af6314a162c67b231e460c89d8b89058a43321cecc4d066e2c3a185c2f3073904ce6248b0d18d231bc09c813318b50bce00686670cd224920dcc8230372035c1e1422d86ba1d2a064c0b71739008e03b87b905da01dc39586050f720df40ff8023066a08b434782f3011a04d4064850d05fe193c48f807b01ca189217fc08d118d0326302800d01920d8446b42f3845a1a5c03b860500460cd43dc837d03fe1cac2fc89130e6204bc13d830a845b01dc3028023066a1ee41be81ff0e5617fc2fc800d0e4e08b409a82f308461a4c320835f0c4a0cdc6268c451732526c62942f38d464aac0ac836f0baa0d84312807b1eee0c2478a422d80ee18143938023066a1ee41be81ff0e5617fc2fc800d045a108c34984eb0c820d7c17981350c4a01ec79f82ff1e5908b63dc86a32556244c904827b0dcd008e03b87b906fa07fc395860500461a5c34784fd10e20acc1164871811a31dc47744fd8d1e1a5c03b860512561c9c45f84fd07bd008e03b87b906fa07fc39585ff0bf2181400687270046223c21186930c820d7c438488f811a01dc3dc837d03fe1814955892906de0d8427e83df18ca3d2c03d8624804718143dc9193111e1a4c27582f30045223e955918909fa3192273cfd707ae3b521d5c09f09cd01de136807685bf2c6419c8b2c859f0eac474407780ee136c2f7885c85532c741a28cb280ef0aa449782750b2a01dc44788a51712)) (q (ReplayFast.packedGroup 6 0x16c40068351074a1fc43064095991a4ca44b340938bf609da045c08d04ae2042036c5b32ae9001e307935d00450006876808b228600048e9800723b2091c2e180931e8600cc1ec806c8127022c00391d90002474c04983d3079a47348e7826f1071024e003808b21da024c01e803920c23f7c13789808127022c8a1800723b2170c87682470002474c036d1810017023405c9582800f001c7a1800123a603948c0400792fe001c045914321da002caed8863103a144c8c0400b808a00048e983c722ca473a003c57521d900068c0808b228643b404682410126476c2d480011026144c0b191cd252a4182000c00123a203c4876809323b616a4045914304820234413881f112a24648e78bb52a8a10248e6915d0082185c04a82811fbe001c00592ff0906137c16785770952117425791d48003051c7ef80f121da024c8ed85a90116450c120808d00da144c93391cd00024e2c8ec8c1f2592088a036c1471fbe03c4169809323b6022c8a190ed04820234409881b102e209c40f886111b2230448c8c1f22ba473c8ec80a30b9e4e2c8e681a704024a6ca8283bd23ae174c8ea8ca700d908060a38fdf0126476c876881711b2307c8ec808d0116450c12080f105a6204c41388c122ba207c48c91cf034e51fc1368c3e834f028c02195e5096659440de806108221c4404441478126476c87685a90116450c120808d182a204c15e881681e343b404991db0b52022c8a18241011a051c7ef8c15102e2364078808b22860ae48ae82b710a1051e04591430572457415b814723a20ab442741478126476c0a391d90d02022c8a182b922ba43b40a791cd0b3a028c10990ed0126476c2d4808b2286090404692d102c63d0c83094472bca05941908938829f16a404682e30a25051e04591430572457405181471e860ab4b234147a71647340a391cf0796261a0a3d0ed0116450c9c591cd0a26205c46c82b922ba024c8ed85a9011a5514078c6b923a1024e0459143012603c415b82b929824572078c08b2286053c0a3869721da03c48e685131026207c1208919239e09b42fa414f828e43b4045914301e247342898813103e209c0498241011a010c418915d0572246446091cf107e47420a3d0ed0116450c07891cd0a26204c40f8093048247640a38f43008620c4137915d037a0ae448c91ce828f170c28988150f92204c40f85af04820f5cb2095ce81e356c4049cfdf21da022c8a180df1e862f648e6851310362184120808d132a11dc04991d50a8e03c40b7956d23ae016c02e81a6812743b4045914301be3d0c5ec91cd0a26206c3ef85af048202340a3838f283a25ac8ae809323a2188c46d8cd52c5e0baa0a3d0ed0116450c06f8f4317b24734120808d132a11dc0c8814720c2121c8eb87772a51051e022816f1845022e8c0808b23b2051c34391d30cf6538a0a3c08b23b243b42d1918104b2051c8e6808d09ee20543e48fbb239e176c40d8861029e5604100414f81164764876918104b2051c8e6808d09ee206c43095d11e85051e0a391db23022f647a180df12f9051e87691810116476412c808d131a051c8e7814f23a6038c1d78fdf007a4a6483091d1037612520a7c98d21da022c8ec9181011a051c8e782b11e86011c02f8259042202240a78fdf0e12185c30a915d23a205a40b8863f015e10f4206880e829f43b404591d9230202340a391cf05623d0c4c6805f2396011c4c58088828f26340a791d1028e26147a14147842246040de898d08c6474c03580470112176c1e1901508224b0caa881470e2e053c8e8861521da022c8ec82590e123e0c7ef4463829e474487691810116476412c808d214223544c488dc829f01ac8c08211176a474c07180e51fbe3d0c02580a5050648bc044888b029e511c231811c931b43b48c0808b23b209642d1808d239a13dc40b881511b21f249658fbb23a2473c416808b23b20f4c60391d29317059418390609313219440e90152b9a0ff40024985a1da022c8ec9181011a4b442cec81711b2307a2bad061060e472a045d1810b3a3f7c04580df1e85105e1ea8d9c811716747ef85d123020234876826b2a660ba402f813f037a15d48e691cf0b5e26144ac881b10c226241e3808b12ae105c9b291d3008a19b434d91db07024b0c23b877d0a8d26264c291812a664734046881121d926168c090ed04aa472a2cec985230216744c3d0ed04ae02349c58811239916762ce91cf00d617441e190ed23964b0c38b80a3055a0c1caf390608b3b0f2c2ce49859e86260e135805f0086022a4c0c165011d16769c591cc8aeb04fc9b5808e8563168c12f92d107a20ac2040c5a304be0f4402a808085bf41fc961871680ef0f5c340859d011a01dc2ba82de840341841008d910a8e0f24aa091ce92ff54cc8e6497dab623f7a4bdc08d0d0e32c24bcc08d10210c8613d805b001e0c840d7838a92eb02b43a744a3836a128c33a4973874e14fa32fc3330276510c32f47d78bde30443eb49718b9e2bd20c1d38521e5047608e8182848b014c122808084ff16cc13f860c92df023c01149018b522402481c39f074215f4481496d99060b6465f4449896a11221eec04307b925ae01c954712b125a6047832c92cf51fc2224373900a0dca1c9c5b306661ed41c9496588764aaa4b1c70528ad25860e993948db3032c33182d90db1) (q (ReplayFast.packedGroup 6 0x42a4828867b037a20fc814826b211a053c817400ba05240bc12980530b8600cc2d1800b084605dcae684831026207c43282250102069c7cf81b920fa012c5da83a12b62423423b90a903d2443c24790a3213e56cc270875907d107a612985c30066573440a87c9208a41420d3d02f02ee020401982532b9a205c46c881310ca002c2d181a72152075c47c907c83af2ed433e908c8103094c2e1805300665734409881f044a206c3ec87c500de420c04083d109ea0ac41db82210ba9069e019902f04a605dcae68813103e014c2e181a720a247f40dfc2af2079069e81781770b4606e483e8f27002200cc12995cd1026207c2e1805309060adca5f81a68373094c2e1805300665734409881f044a20543e485a307ae17cc3c382450f560c52005c033212e0f6481782530b86002c82841b385f600020d3d03d23fa41420bbc08d20a104de3de83128267193c1b68423128903c6078864b00c6546413b4129801a06ca090c78509b500be9958b5f005e2faa078c0f10d22191432581210f66003498688ad0ffa2532078c6450c9604843d9864f00c6360407886a50cd618d2090c00d0f0a1b8410d40f181e204a432586450f66193c031800d000601fc6c086dd1b12048440641298f66018c094884d05a2372435241298c9e32a40468fcf02430dc499540f18c9e59a2031c0f11e66018a078c06301e21ddc0df849b2652151207cc707124103c603195890b6203e4078886d05b903c607c80632b121a3c34a80f107c20e3444940f980c6003407c8133025103c603186050d1e1a5c34a80f1024104ce14b808d034e3e2c7d1830d1fb504a609480f900c656243478695047e03c420283e1071a11fc4ca8582825303e403186050d2e3ebc7ca830d2632401a07cc0630c0a1a3c34b869501f204863bb813302e903e603185fb0b621a3c34b8695001a03e414b808d1122069c090859911e2188414f833125762164432830d21a642dc5b583ff073a434207cc68f0d2a03c41f0838d01c602d2078c0630bf616c434786970d2a00340bb8599112232a43108cb7037212d46cf40d3996e32a2031c0630042006400884630c0a17ec2d8868f0d2e1a54006928301e2191c37880f90252039c069882312ea008a094c00d0d2a1a3c2fd860508c6018c00c80f10c8e008400886f101f21a5c0bb81370b620e3c1f0838d1c6a003404884db0e0e2484092c36d039903e62d8823d06960ebc26d40f180c600442d892830032118c30285fb0d2e1a542ef823f001a03c41c780f90b3223c438c862107e2242c0e684f30de604940948679013e06d40dd82330ce904a60eb869c824b02346618cc10d9a1e3a07cc68f001a17ecaef869508c618141bc854681e300342d885fb01e2018c00880210032118c347869701ce03e447e839b2bbd018e23185fb0b621a3c34b8695001a0bfc03180f1024a163caef812907f207a407384951046367c118850c83d3577c0618697071e0524461867882932ea465d8cbc82531a542d885fb024a163c17f84872bbe118c302868f0d2e00342ad8b1b06b207a40f3841f0a1e02aa092c06305fe00342d885fb01e2118c30286970d2a1c6407c838f039a11749868682824302341c680b480c70bfc23186050bf616c434786970d2a0034078812109a6018c1bc86090aaa03e40ba406388c6181409084dd03fa17ec00680910e92048c1148063034a0522090c00d0b6217ec17f84630c0a1a5c1d9859911e21c643108351021606ec0928129024224ac073867919522c7c65e82f312be53e21a8c5fb07661c642d8800d05fe03c4231860508320d4421c81fd089110e6231800d0b6217ec17f80f1076610641a887190c0a1a3c119843908934e2444e4439801a1dbc693808501061e8442942338972238c0b48d27046503e61a8800d0bf616c42cc86210d2e1a5407c80e703ce07842248d9e8833118cad8849d083203e40e1c1e703c2070a20cc69702e90ece17f83712bbd0bfe1b684870d2e1a5400681770d1e0bfcad893e70acd0bfe34b8695001a05dc323868f026e118c30285fb0b620bfc2b381e9039a0fe420c838f07665a9407383bb087107a624983ef06b214140f481e70462107c26d907f01210bfe32385b10d1e1a5c34a800d091e4a0c00785770f3225cc20c835905fe141220cc6470d2e1a3c09b81cd07f20e3c20c80e68aef16c4a8c86970d1e04dc34a800d03d2073435944398d2e1a3c00685b10b321a5408f849309b6250421c83c103d20fe459588228aeb1d2449c84dc8a8f4c3426d44958d1e22fa243c4630c0a1a545d344638d2e51c20f4c3ef03d24bb222ec5fb0b6200342cc871912a90ebe961888d0bdd0e3e1d783510ec60e3a1d7c695261a46bc8f88727075e1c3c45684da875f023439385b1001a4ca426d82310c8e099a1c7c68f0d2a0e3c3958654871f490488e830923e10d662c492ed08a61cfa049d381120a024c11e42eb8e561baa171c49b0ca101de01a807682db4f9c04f80a102da1e32167c7930f321e7432f42bd811a1be47ea82ab237d0a7624f9446848316c468e82410c0d0a0668685b30d6a1c6a040cf030102420a120c72d0e4e0a72111cfa71db2095c7e740c58c565a941af83ef045a0312100c43517d5069e3b88499107a577cab8861d2aca058e2db80f10275051e1ac916a81e3187c45040b98d2a) (ReplayFast.packedGroup 6 0x425c26588812ae5017600585b52506003c1cf805d210601be2e793ac80bb40a42d4800b0b6a4a0c0098011001e4e2c7cf839f00023c0c00283cf212e561425f856b0ada132c851844d0c1e181c444823f0ba23054032902f1026423440f83f909fe0fdc3aa840d062e054a005c00500163c0c023806f1f3e022ca01800d088e1104266891b1a2e5534320805d0ce9022e84b806f1f3e56c4854808b211a429c33f800b1e06011c00294471b0e00341e6908300c25a6424781892146427c2708dd08117429c0378f9f2b6242a433f800b1e06011c002938f288e16146c383cd2106018444582830986246a037c22500163c0c81480b1000a2f6485482ab00de4234a23808b088e1104205800b1e0654642bf90a9214e011c00290510d0232fc15a843d015e123c26694fb12361f9c14a408b80162f14781406f80163c0c8148bd9215201bc60a881711b2204c43282ab214e168c33e4065812e305403281c480df002c7819029214e08fc12380cf205d019630a82ab12d6145c4a4405b8b4621ec432881d11aa57342f492ca80b30f64089400ba0a2037c7cf90a72b6242a43408265011a01bc00290290562420c00585e118bd002ead890a90d020f640059097180e423430a820b205100160028f0320a2016406f8f9e80b340a402c907d00ca42349c59051011a00e40028f030cf6016a032c0051e06414412b808d0072115c0199267102e2364854867b2595016e85386a105622ed48414059800a3c0c8288257011a00e422b803324ce205c46c90a90cf605ac9659097211a01641eb83cb214e420c2e7895b2d4a019433a90e880b34144002808b1e0501460d590e88073414401c80051e0609848374039800a3c0c01c8f9f20a2014407290970d325982028c0391f3e40a4828808d000a3c0cad8907d034e13dc84b881b0d2e2184ae890a68073001478180df20a100160028061210607a45ec805920520004853800500be40bc12380612106170402885a30cf642a402d8f9f00721c2415584830c2e185415b810680b701640cd800480b340a400090a7000a017c8178061210607a402d80510cf60a5c5ec90a9026e4a9c02c857f02ee3e7c1b690e882ef00640588a4e826f091c2d187871196234c46787c5103a23641c18959259618f41fe8f9f2aaa4232002c005210607a40238db0820f40f4427908c800b000485390290b464144046800502ee3e7c83e95d51026205c43288d9020e2f640eb90a8820f00045ec86a0800b41440de808d020e40a400090a71b9205dc83e95b121521a84a858137176a10fc84683fd183e235446e8865103a0014ae64177820e40a400090a7072208847cf804302ee0f4c68b8d01212e05c40b4905104de023480a813d132a104410d851a82ef40a40bb881084430884112d09701c64142110c107044237241c890290002003433d822521521a64828808d132a11dc11985db20fe405409e837921fe10ec208851b09ba29ec3f64233800209ba112d0290e12185c30a903d2a8a4232110c1bd20a1041e00090a7020e40a210dc1ab124507a6814907d0002429c33d90510082168c04682592b9a50847dd41b9a05205ac82841a7852e40a482881a701ca3c0a0d3d051027e000485382591021053e0a7813f0002429c4bd9050829f0a5c09f90290002429c0838810827f0f541e98f030002429a089c5a30cfe4a7c384410784b2414202cc001214e0f24a8c907c800340a48288177020e0164a99907d0002425c0de908329860f1c17488471021041e8288001212e54cc83e965121060f1c082c979010309548374059aa6641f40009097047e09ac828902f0a26204c3e2881f0102594484183c700b217241da91fd211a18fc81e4081aa6641f4828826b205e144c409881f104e023411f800d28fe02048548063020a3e7ca60903d057224644609083211a2f5c2e7862102250416828800101c6425a040c26b2a6641f4828902f0a26206c430823f0082000484b882d0d0a23a41e3814f21064234acc84b3091612dc04080e31f3d020620a81ab245d0006000953320f90006082823f04d640a4828902f20de144c409881f020e246cb248081210601642e489190eaa47f415b8317063240f4000835305f10206083810520524144135902f0a26204c4328081001a01843bc883f2ca2173c68b908d07fa3e7c04b95c707ce42a430981138b6220cc3294107820a40a4828826b205e144c409881f047e020415d8107215216c4ab985bf0b9e420c02c891923fa0adc089903c820f05c40b4810501060214814905104d640bc289881b10c2204c40f906f047e0204006813f1f3e4ec422590a30056174c84f951f020e420c1398000827f18c40408105205209ac81790510a26204c15d888902e205a440d8861104e02c41c08b71207a0bb409f84c7088a51fc5278290827f11dc082902920a209ac81785131026207c837823f072212cc269908311321d54238831900010416040860f0576023a040c67b0d361a5c3499051215254cc83e8081034e09ac1748983027e255c0478f9f205241bc83e808d04aa265438484770c26185c30a903d211a0b043f69605020a15ba0d3c69b0d26414434b90a92a6641f40409083205e37dc2e48059011a19ec11f85fb0c0240a483784f7029e204c846881f0eaa47f418c903d00020e349a440818d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x524344413386de1d0a08ac08d06de330204dc36f02b100e601c824706de00e408a8d1505aa31ba01cc11503220034a8687bf011a060404d81591986000c1b88ba919820bcc087803908de177c3da8ca906661bcc902966680733304078864b197204bc36886ed0071026e0c08115032200341b6809b25e613a4001860503320d840f78d151806376c2dd8d69019605e409986690cd6199c6db81cb085a146429c855c82670db40018c0306c235a40bc800d03321efc30284e91bb6152408785bb25e607bc090950b07c204cc3bf842500f608bc1bb8d4481370dbc04d8191022a22b46ed409b83221efc04d812106da060408a800d0ab2057c0df82330266300c10d8de1021e59da0afc5df0f7e0484211836d02be0dbc6f0415f801a1eb41a290f311761fd447b871f0de608c46018d8b00f6057a0c0c115032254340468b7906de2c7a08ac1912a1a1efc04681150316060458f836d15e6067c04d81210846526c1b08b50833f0db4579800d0c0a06641b085bb048a2d420c0c18b022a1ea42ac874d032200343df81f9033e09241b681810c0a06641b085bb17ca1b143999485291a1aa410586db0dc624f43f788b90c6253520c0c191033e09241b6811503f2062c3df809b180204843668345084607540c18181080e2fe42ef86f317a206fc8b192c30c9a1632124c191011a20145d4419f833e0452105c18b022a15640c887bf08460414090419f821e1474b2e866f01c6067a0c5c2490322091c1b681150ab21d340c5824b041600bc27e807b0805092e0c581150492043c3d4834105aa53e46824249832254341248b0c8317091c1b68bbd05aa2e7208ac1152652092a08ac191011a599c0c8800d2a1a1efc1b6932916e62ff4386810f022a4bcc302819906c2077c2dd8d63255a062c43987ff05ca1adc1178c9b0efe1fbc3718dbc8317358c69f952d066e36b208ac1912652026c1b0836d17fa54343a681151bb21e943868b73021e0d1436695691b8e2d946e7845f0f7e04840068d6305de34fc38794d7258617bc199843f0bb610241c6845103161d143bf9591149d092e63482d51a1d09260c8950d05aa2cd2123c08d2c7d0916362841a8323064412282471bbe4ca46eb824906da2ffa124c1f30a3a09246ee95ff25e62dd40ef8361021e3594a338bdf05ca21cc6a042498a3a1ea40f986cd06c23594399817918fa526a123c36f032109160c882d9048a0dbc68a424585b20644122836d17790916122836119f5091667b8dec832302344b64115832204bc08a8523048904560c8810f022a2db2122c6eb0001090631886188467193ca7e82318c9e1ecc297869e844b0dbc06142218cd6530c47a405980b2508460a421b868a3782109c04b1245082e10983610415084e3df842325564ca4632420ba65224720f4c34d088d075e14b829917cd027630d809c83a30e1404b95be838b16dc38d813a80fb08fc03e41bf9a9a11ba03ec07d1c0d06f634d86930ca902761c2809d28c9015602a85c9049647f20dcd32909b905960b28321292d01962d48064834f16847dd41378b1204da07cc59701f105063de8964808f011ca0d411d8282047201dc39100750656267876e829716240a5418991ca1f520bbc23f1261054e124877c829f1da4242413f8426152a09ec341032904de2c0873e81f3162407c41218d4a018c351410789a20cca082c66b01cd03260648c2c81cb0abc49940cf96b2033c814847d2255033e23d8489204102c625a80d8812b08c40904081892e51c2017c02f06de0db41b08d8b1ab21ccc5f581f30c624ca46c2851d076100be04086590f7e0c3c0178c5b19520d8c5f580c31c2500be040865919520234031950d012a35641b180c3005e09eca4b8276812b0d241b94081995202343db877306e20d945f580c326560204986802f025e03c40e395c1021902066548e1318b501de3c686ac80df16e4acd405d8866545c0764005813209d2000c0050002429a002c05d2152002c83e800500de3c0a002c095212e002c83e8005029d000604a909700ba42a4005907d000206e4781406f80ee414202ec00b20fa41440469029008216bc03792671026219404080b1214e017484b80cf07ae0f247819083037a09bc6039015211a0ff45b581be819f002c83e9029020a4142058c00b010241f481480410b5e4144046806f24ce206c43080011e06025484b841705663e7a04ac00529c5020602e8081212d0176037805c8103020400085b120a2056400281d10482022c2e8826d0129022e2f2833c810341440379029011a002c83e8811010209bc005907d000a429c8288159011a0f24841907f027a12d432c87b1064e1984253894e81030204853806f20a20234005907d037a459c6154081a14e01bc828808d001641f4781827707ae30aa037d0290102414202ed02920a20234005907d027e2042005c00b0b6a00141cf805d00de425c266862480df017400585b5073e001447f405d80ba002c0008f0327163e7c00280e1088e425a02ec00b0b6a4a0c008800f20524e2c7cf839f00023c0c002805d00de42a422b808b047e305440987c5092e12fc26590a32a3a181c4448065210616fc84680552abd022e00585b5073e0014265860e80df002c2da839f000a132c400405d801616d4941800f073e0004781800500ba42a40379083079e) (ReplayFast.packedGroup 6 0x4ce6a68120823f1ecc26240698ada01a208bc5a927a6499a08ad125032e4082079c2fb060e417482a83c920ad038e0fb940881ab05e4435409b97ce1202027c1f903e22ff201cc8410bce10c43c5401781aa056404d803901c6258c071809b002e1814994961b01c600e410e80d502b2005c04d86050c22000cab880e50de602340278b1f03ee44542118cc3192604e465e87a90ac622ec4218337064903960b185ba81c7005c04680d51982039404680d5009e2c7c0ac809b00724e1c99480e32821039604680d5009e2c7c04d803900c64e1c99484ab01c7324c65e84230ef5036e2d1859481ab013c06d836f06da00e41b0809b270e005c994867b0cda1efc09080e50c22035408a40db86de00e404d8361270e03cc5bc84e916e6067c00b40d5813600e49c380d51a8635146898bd081ab4c9c06a8d671bc2300468f8bde81ab026c01c8bad106e108c33680c78f7e048200bc04f013600e404693872652005c1b68e250eb619ca00bd329013600e49c3804f018e0d841b780170f7603cc08a80e3013600e49c39329018e0d8400b87bb009e0dbc0798115264e035441794bb28fe087c4628836802f031c1b7803906c24ca404d9387009e005c07980db022b34fc5fe8dd90646358a06dc09b00724e1c063836106de036c071cd411a5e351467b8bd081b7005c027809b00724e1c063836106de03cc994862501ab026c3bd8536802f031c1b783612652013c00b8b7516f22d445798cf716e5005e063836f00720d84994809b270e005c5e88bff17fa0cdc09c87af086e501c1954017818e0dbc01c83612652026c9c380171a8234bc69f8cf71a89005e063803906c24ca404d93870272005c6b1810f066e0b9c06d8e8d2912393200bcf5f0272031c1b7803906c20df40f081dd2652026c10e80170bfa180c19584470e6e309403d80d509820364a6180e3058e09ac19b8f4a81c718fc4438137039a0cdc8f840178272031c1b7803906c20df40f09329009e026c10e832b184a01ec06a80172cb61cbc16582cd0bb21bfc14482af04ee08a42cc94950b7903560878dbf11661c82063d329013600e49c3804f011a32fc58f875b192632f42308ba8810b07f439d404faa1a026c98687b7281657fc01c9387011a013c1b08363198232fc3ad8cbd1926330c5d4901d0dee0ce4990868126aa1642027c09b261a1edcaff8039270e02344a8930d0f6e502caff836d009e3764a5d8536809f00e404d930d06da1edca059387010a013c3668d691a8a377c6ed8437022e0caa042c09b00724c34939836d0f6e1e543c8940b270e087416682c928fe09b42b080d504f249842218167010a1f9c2338909067207348f8404f8072026ca059387009e1894223816f02ea54b40ed404f813600e41158229261a49cc3ca82032bfe087413b80c70c6605cc16585a7055a013c2da8606818f00e4986927306da1edca0595ff043a047c9f386eb0c4a111c451409b81361c4c063932902be1d0c1b6836106de080c1be8793030204cc08a817706860bbc36680e326d24f8c0c1858112ae0bda0c1d3512bda22a20c0c761123905de063815f04060df43c9874306de0d8404d87130266045417780e326d21f0cae0858102ed057e063809b0e260234047815f128e30b20afd3290072057c1b68181050a23b20c0c18104f2057c211808f2652031c04d871306de251c2eb418182be4ca4476803882bf023c99480c701361c4c01c836d06c20dbc0af93af24c221a448e8f4b022a1b3413291f726fa47ca0afc08f06de0d841b69329018e026c3898279128e1d842eb413385c2359208ac2e11bbd038e1708d40818f031c0468c2d06da2e7404d87132a1a4ca4634836f18de21a4a6440c7aa1a023c3df80390cda026c389837d03c207fc9c08f83018e038c1b0836f0caa21a411180df1e1a3d541868ef30606063c7a040e380721efc1be81e1254e031c2ef821f03fe4e047c1950d011e4ca404d8713011a216c58f8cbd00f24c943d6942d21e6060c45d8825061a09a2063d50d12d1026e071808d0136330c63782e102be377a04dc0c72bfe038c04d8039011a045433685ff0bf24ca409981810316057c0c8418b985a2c7c63b8cbd19260cecb6541818cda4bcc09f8e2082bf031caff80390cda026c2ff85f9265204cc047821d049e13ec9d7947f051204fc93c894307de21c2099c42301ce4ebc09f846a822b031c3a1818b06c20db41708bff1aca07cc0c040e3818e026c01c8133043a19b427840c7822a31b46f0808d198200e41708ddd26521efc1b0836d1bb2347c6b38c010e1a1ea429b842301c6243496e409b8072023404d80c7198231b46f082e11bba19b4a0888ab26520d841b684230c6237646b38c0d1801031e04d8039018e057c637818b0cda325c2118191a6520db4494418b98d657fc1b683610f4e2c345ce8c5703ee33dc1c48c690996319a0afc0c702be57fc1b6836105c2377c5ba8bff1aca07dc0c0c1810a3e14746df84cb1bad0606aff8b75021e528ca338d4105ca1b0a0bcc4cf2b39057e063803907c619b40728c96818f02340ac8c2d19861d0caff94110f762c7c2118079018e4e0c5d440c7811a57fc58f9329197a4c8445d88b90fea4bdc3f080c6813700e410e808d013604cc3d9869f0c9e19143258c2d19821e14448932906e257fc25d808f0186)) (q (ReplayFast.packedGroup 6 0x367a08ec2510fba54ea08dc4d9040a134a060c1530efa13b432184b10cad002e942846d00161aba055cf971f620c34805400b82360304349869b27164a24051925708da180403185fb047e0474005868b0156405c06f8f86815719ec2d69267102e236405580df0af6413a055c00d0cf63e743a889010606184c0558f8c823b0304349869b00c611b49c592890c0217ec11f811d0256050c00b8fda8287003433d80df238e1c2430980ab016904ae3a590de823b0c34add80df0dcd046e9c59289014611b45c29285020f1abc3e3888f061a3ecc06f90d881834e94060808101f3039c04940c180c6009a05dc91f0255028e051860500c601c40e580a300561fa2051d50d0c0a35b448d80bb0d261a6c13586050bde0bd4060880504ce154405140c18056005c01240bb84d65434302806301760ad499484db2c921a4c34d86010bf610fca3f837b1a960ccc25a8e1b084102eea86836d2a9902ae1c68598814f134c25884050a22041a051d53304d6018c33d8297011a028c01e86a717ce1a2c1f589350056157c95d8859060e21947d190d321ba571c30a83fd058a594415e90d12a0a14b404940a58236435c17e85ed2195028e14b80c08127005c031823f21aa028c04991890e46011405288c7052e0a94b2586fc814b005c051809323121c8c13584772ada024448f83968147005c03191b321aa18042fd823f001a19ec9c583a3274a3f4c82484770e1230542bc86130c2a185c40985992352455444a843d09be119440491ac8127005c86a91890046010c183904880e31efc0994043aa1a01c4b4f8605037201c402192890c0a180413580630bf600342ef849b0942098c6b684a10926126c25f801708ee08fc006867b0126028c46b88052b56245c0ee889e8147027c1f582bd0abe0f5443c86fd061243740db82c5180e185486940938d4e200a038d32925121814300826b00c617ec006842b09ba136c23b84a104c60a5c11f87bf100a56ac1b081e10f1a09ec03882b50a9e063c961823d0e6e03e40e6801711ad01c603895f10125010e302826b0146029415480432652137426d80bb2b5601c4af881e104f6024e96180928087181405180a50552018c2fd800d0372126c250826326520ad400684db00860ad43df83610f1a153c45a818f08464b0c29885e2814b4a24031823f014a005c13e40a5809206ec6118071251224b405282e3002e0d3a051c063052e029c35381430146579a053c2972d3e0234944860504d6018c006809f07d600d40dc84770936124c25082bd04c6157c1ca830910be437486b88df0ea21aac36b834516d1027e04688f280cf10fc004853c808706940d8804300ce0bb414380a710de08f2021c1a50362019c2ba402b8332124439585b30156027c5dd8043001a06d40d48371071657b468b811d005502ae0a78199093202ac14b84772a36018c11f84910bf6005c46b800d0b66065436481d509f60504402836f039907560cc951b029e018c00b8297047e11dc46381cb804e071699480e6832b053c0cc84990156018c15a962b092217ec1fd947f10a102ae994872b2c5602ac2f78169aa1a136a055c5b30e560664250814f00c605a42fd84992c56546c00681c501561b9436e85110cce0654b24826718420d9441440ab8b6606640a7872b0942018c0b4950d038a1264a8d86e91b7206f425580ab03ae0bca0b4c00d0086027cb4a87fb10ae0e2c1b88d17005605a412186e8838b053c031823f033211dca8d86a7002e200a0a7c72b0b662d840a786e883331cac13f932905d606642fd800d0e5616cc3d9851107261ad46e48af4833300342d982ce82931814375411f83c6435208bc063022e1dd408f41178f66045a08fc23f001a1cac2d98d4d0e3619ac33682810d6e462c8c690cd274a0d3c8c18c7f0ea611e44ca41178e561312081c11f0dd503ee2d58b80819b2584a62409b865209b2043c36f0136021c0e59329019a17bc3ff84da819b072c19481e90165026e3b4930c810f072c3b48365010e4c343b986b705ee00840df87690ebe033407d809b17ce0bca04dc23f0eea51c448795c30ee607140df80170ed21d7c35b82150dbe0eb4001876b24c2026a07dcbe70fc103361468293270e189c1d68868810f1dd43b9837106ca51c435b82f70036008400981032b8606fc0e587690ebe08543a6930d019a4cd4146829301f610749c384ab0c2615fc313808724c2197c05992571e96066487a8fe325e20ca457682ab022d0336a3880cd17522c7c0a4840083970d94a9641c58d6e0d9417b801303c906fe1b881bf06d2030a0dfc6b706e2424a0cfc5b3074a182a0cdc3750471066665a912083230adc1698746831745fc86e8301209d02ce3b48914807b00f405990ce807b010401e9042830f09bcac08276830721144418cfe83034a0c01141798eba07120bbc2b31c4a030a0b9c3ef2d4a06ac2a041679f323ecc186900e82c706a42514161895e1362050c09f010b003405080430b4e2eec9948085087d02860308d16813f027c050874e82bf1694155889681730aac968408b8b621a5c31d87011742022a056c61f0b1502a603180b880d3382c20480a9015a01a421f415b815225d20acc187265207f40ad8af50786105444d413786da066a042c00d0822018404240e380f607dc45d88bd0fea19740b081d301c5) (q (ReplayFast.packedGroup 6 0x22f403d865d01de032c5de938728a62f42048c0912a1a2bcc03d8bea813701e404940918122024ea868af281233004042842d03f6005c96287e325f6197445e8093173a02445e881552b562e743dc8977002e077c0f0811110e6087c6bb8bbd0cda4e041d6838d011e18ac3c1832c812702140fd8c0100060c6c6014091802e08fcad58203011e2bcc19d8f2e811b1e24322864b0b1205e43ed4085980213a45fe406780ce145438e8bf9097e1b445fb4067802e2ff4027803880c72ffc5f59329002e2ff40288af3009e0d1c19f8841173a2f443319387177901565f5805500a2015e9948bfc80ab2fac5ff801726522ff40fd803880a3080c3d694f3117a239cad58bff0bce53fc5de834306722e749c38bd080874ca4a868446807b03ac5c840218042002c01e402182ee00843dc869f0cd613ea010c4fb00421a4c1d5938b0bfe05dc28487b9001a13ac39383ef006a21c421081e703c20f744758022808308dc0c4814c807b54344e6402180424a540b2803d035e068c011907f202a12dc3b2403d82da008601081770f72132c26084cf03d241fc34f950b271625ba010c17728060104010801b2b220214602950b0f72006c01e8333001a004c3e8850906e21a7cb5285ff2a3e0fbc0118109045a2292020c04128061ee40068c05007a0ccc0508043001617e42ff929b2a3a5a9401184bd018a2292021c7b9008230140bb869e808304dc874403d8f321c0c29f403586660fbc43a400b847e018c051800b007a0154021804100ae00d4302800d002e01444ca847703060a040814051808600d4300860500a1015e046868b057a027c5f386a7060e055c86e8fa3032e0292020c05500ce010402b80350bf608fc0488301060e024c0df811722ea0234060409380ce0244183830100ae010c01a80550146180430281bd2bda076c8ba816b1e8102460338043006a01543008605047e024c37595ed08ee029c048409380aa019c0208057008600d430285fb047e06fc048808d1a9a03040814091a0820bec81f40678c0a00d43008043002e0146866901705fa014486540578122010c01a80550c021814031823f00ce015a048c043006a181403181030dd635340df818a80cf11dc4ca808d209e0c1c8c84057a1f6409c17e90eb00a3021caf640438016028c0284035807a018c021808d006a0af415090d9238257c435e40358bf6018c30080a3008600d402b869b0d26019c04682972d3e1b9a033c08d0abe0c34181868b00ce45fc155810c80cf003441d809b054d015e0218063001a00f413180550146181404980570abe027c1ea828a80af010c04680570dcd00d6021808d052e018c006803d04c6015400580a30c0217ec33d8f0921ba437c01a8751058a184c30a86170b32434c85b8067023e362a033c84f0cda02bc34d8405126e0fd2021c67b00c6028c02a804300ce005c78490dd21be00d42bd92c701f5019e021803d002e4362021c055047e2654005803d0086005c5e5404380ce08fc02a84f7102e236440d88610016028c302867b0086024406989950af620442e9801708ee22bc0b091ba81a700f406980172381034e33d823f00aa13dc40b88d900ce265436a857280cf018c01e8067002e46fa033c23f00aa13dc40d8861008203ec069806300aa00f430086050bf608fc00691c7000235340218091132a11dc23c84dd249e1ef403340d3847e015401e800b00c60b6c4ca40c1801a19ec3a686e50c262402038c3710449015600b80550016433c183918280cf040406040578086024440c40558016028c00b904300a3010c011403d8016028c033849b00ae03a48218ef5007a037c7c7403d81d2002c033849b00ae00f424c806320f6028c77a8033047e19c403880d324ce204c40f90430aca19ec21f86930d3618042fd800d00a2595c15681c120e240cc9d790e90c2e0154480902b0e9a08f42a083ef02620cca074c03d0016019c24c8057002e1cf202bc06708ee08fc01e80630936015c4ca80d3852e595c3454057807a019c24c847700c608fc02b80a7811a2652028c0710aca10fc20885fb2d4a1a4c34d8601001a06ac02880a70185015e02b881b10c2010418688e9238d015e27b830d052e595c2af403d80e21594031800b00ce1264246849b08ee181400b803d219e437480b90df21ae23a442c889500ad01462b28051087d029e25a8333046205ca02bc057095205a2028d6a508220144a8e40718c0a01c4031800b00ce126424d80a30c0a029c06980270d7603e43de852907e5034e48984990936367c07480d301fa133490b854c81fb367c24c849b01f3039c07440d38a6a039a053c063004e17ec031806701f20504b49406780ce159400587bd0242029c0a4806325ba181409985690282028c2fd823f0126034c94d83bd095e0c7400784c701fa201c6d584291afd034e4898d7f1b1635f46c486cb11921cc463f8752814f0dc4112800b00ce159430287bd0266018c0a086bb0a560fcc04983710c020034090871b25ba15a405185fb014e4a6c1de831d029600643588c9d17ce034a053c9131afe35f46c486d12e0e2322033c067087e03e2033c1430c0a134c30080630bf60034335812b0d36029c19983a7096a019c00495b4828718042fd800d07de1ed429d412b8cd6134c26e86bb19da4aac1dd87b30a8a14ec0ac84af09de) (ReplayFast.packedGroup 6 0x1e640f5800d00021e0ca86887e808f0004019866b083e367c48885870afe18a402384eb00d9011e01980011b3e19ac0a386a08067020431240318d42150c280850503ce4b9c22940198102039a000c0592806011c01880592b62019400080330032470c12c8b8c8033000403280592b62006401880330d42024413b876080671a848998f1d10fa4374b46826504ee317a018c09700b24e3c2be859b2b62012c0329295000211b45da80a1014e104420780752d2a0a5c156827708d2016c35580332266409c78e9117218e42d407a8031041e0272019c46d0002019402c95b1252a0284025938f0afa029c208840f00ea5a5414b82ad04ee11a402d8b5706220c3401990a5209e40ec029902c80b72d5c7c2913724aa471c8b9914f0066014a00cc3ed00b24e3c2be9403097e0f0c06b80192d4a012c33a80be80b311b4000805900b6125c41593db252a024a02dc05b0b724a0c236929517b2041c02d85b92506003c00a806f0eda1d8c29f862d096a22fc0c2866b06de071a037c05b0b724a0c0078bd900ca0164000806f0136027c03f907f077e0f1412682711ade2ed405294fb0b2610ba052c11906ce073203fc05b0b724a0c007809b013e01bc00a8065252a11b405285890772029c03f40a587821dfc335838d0147005c05a409f9b8205f4329409b80de016c2dc9283001e00549ed80590f7e14cc6e086c9078612fc092406f80b616e49418015001e4f6c94a8059032601bc32c95df2ae2140438d83c3078212d425f8333039a1a640e181d880a7014c15c80da80df18842dc928300220fdc2098015001e064c037876d12e5025e00b805908da46ec04b8017252a0164186904a812f005c02c90d680b74a5402d4093a49e44a4186909c80cb026c9d2405b800211b400b818c80b312bc24789028003005c000829d08da1b9a000c46d00b20004a01882b274a05fc1fe839f0afa0e8400783c3095e019425a96a5002215fc2cd8cfd0c62016c7d8911b176a10442079111012e033c08a912500721d449468dc3052e0a8c1b5829280b711b402c800110560e7c2be83a1001e0f0c2578cfd012611b402c8001280620ac9d2817f07fa0e7c2be83a1001e0f0c257806519fa495c5da80ab00b6199204bc565034206b202dc2ab2b8e057c6bf805b061a426a032d12b249a48fc8058f7d01722ed440995d32469000603280590002005c86a400180024e3c2be96a5013618c404b406580024e3c2be96a50136127c02c863108da019404bc0a70822103c0b1807503ba084a03ad6a503da15b44054065802e1392000c49f00b211b40ba8065093e495c04d8497091e11dc02c846d176a029c1fe80970146027c00080f5032e00e42c980a509c204745418d830556074403a8f1e814b005c8d5409f802e11dc1d485a5013e2082051c63107521cd40518fad013e3ee2051c0171fb618c439a83a9013e0c34051409f8ea21aac30a84e12b6621dc43288df0f9e22c446a86d708b6115429085250c721bd407b81f50959025e92b8167070e18c404f893f225a408c78c9131222603d43558615012e571c43b87cf08b212a483f90b1041a519204fc09f1f0248dc92895c7257e02e204fc09f04b6305204fc81310ca571c04f4065892e127c247846d00ca4264925830d22490196236848f093e01640328093176a444491a830d210d024e847911b061a48fa032c46d00b2123c24f809b012602ac052911b1ede097c03240a588da11dc247849f092e026c04980ab012e1854318859f014a44ac08a8751014e0ff41f3887710ca22c446a85270ab2111c33d8638814f0fb421f40a5802e019412f8f3681473e545da8f92813f027c848830d176a422204fd11d176a444a02cc0590136027c1208624808f011c26195190afa54fa04fc05908460202049c093224d026e2da85cf250a01b400784c12a3901662369403073e0e844158cfd274a511c2be800f078612bc04d80a3013e0162051cfb101c23c5a02cc0a300b23b8460a94210225016602c900b061a3e5a051d00901c23dea04fc0a304be1aba04dc82b274a511c1d0800f073e15f41e184af013633f4236809f0147005c8dc409f87b21c5477e409b9e2e0f648934093a1360c34926409188da491c048849f061a4252048c39f074220ac2be800f2a9248f2042c309036501b6306800b0c0d019e2d984a5000d018e1be92f30d81015e3b3833280ab01b4005878080a3005c820404f8fe61fdc97b865d0e1500e6027803900c601444568bfc80a3013c01c806300ae2f445f580170f5a01440fd843329e656ac57988bd03c201ec1a3865d01de2e7406584d5177900e65f5804f002e01545fe87ad03f610cca79803901c6024c5ff405580ae2f445f5804f00aa2bcc4568bff086a1b640338bbd11f64e1c3fc87eb173a35ac0e9835a80ab081c02795ab00a9015e02b8af32a1a015c5798055009d015e5f5804f067e04e402b804f0f5a501a027c04f17a2026c579808501222ffc3d7945317d5013e0488bff040202140488bff0ab2026c579804f244622f432e88bb0fea027c5ce807906b6074c4ae409f810a02445ff8c01002e4e1c5de8d610cc622dc97d85c7043e1ffa04dd5ff18010246049815501222e7404d808f002e0d04797409181222fd4335808503f6300400b80032a1a002ca088c0315e6108c3d4831b17d6)))) (q (q (ReplayFast.packedGroup 6 0x26c33580450b621a54019805b0c3e03440179279009901160228c11009b002401140459ade19ac026800d016215c406c947f0c4612dc25783b924f20cbca1e869900d20ccc1d7822d06ba19342db86d30536005c072832d0a0631b402e80c9008a0c7a026c00d0c960004044866b009a008c035894b07350136044866b0f66192c00680610056002c078804d07360234193894b0252134c21d811a8113000432787b3202a008c03085ea810b09bc157871680ff1b9c93b802480ef1a4c00684f080eb025445f407380c214fa037c02b15ed007628e801c809f01e409e810f009d019e082941080cb304401d405b8b9e016a02bd47d2989015639580550b8a17342e580b28077002c1104037807600da026c7990fa50116108814480630bd419484d6805700ac047816f02e256ac1be87c1088e18940ba402b805600c402296dd011d01163b88767040a023a015c773006200ac2db8075008a1ca4af6824d01264dfc0ed404580ea00ac986809880634a3c2b58699088d00ae02f85b7011e00ac022962b00621c9409d805701a900ae1088589005608ea018c08f0b6e1dcc37584c320fe133437d93172c560134018806506ae2eda018c03107ca34c2032c14700fe01ea026c08f0ee61bac266844703d21a6415f402b8b1e1adc05e40118c420034008865b07f200ac011839f091e125c1d1849d0002113c026850b00ca4d1c97686cf0a090196335800d012a136c2ee869900e50136335800d01521a5c3cc8741083e01cc3c1863309b500ae310801107f200345ec804d0152002c34a802b011e1a5cac787990e82304c27c83ef02f61e0c1028970809b543404c40118022056c0c0401d803a4c840e780dd1171003e13d800f00ed000e9948003002e141c0094003809a0dc401c836f163e02dc0618365002e3e8c10b8b0d0016000c5bb805d0ee62f9c23a88ab186d01764068fce809b01349948b72809b20140fd8b790072531c33788b71172212497b804d163e0d845a8841b29ee0c149b3404d8cde22e497b87a9002e02dc6d281cf00ba2d7a024c4270fd901160c88b4c805b4a54236801f802e1b9a004c5b9250611b400486af003e5434025401f97b2026c004c0090b724a0c1cf8bd908da1abc00c8447099a09dc0254009802e01942dc8009073d005600b843f01ce0192009c44700c9003e00f8045001e09b402480150026004431782f10fca089c04b401f808a003c13b826d0ba2005c02a8024801f012400a82b5008a004c007801f065a04d44978e15265200fc0318b610406024200fc049002a005c026802d003e09f44428123024e0dbc1b093291b2a1e7a00fc04d002e007c00a80450092004c5c4809f00ce1f9435b830912a5019e00f8045002e013457b80670f9a0572033c045002e007c0268b89005a2174093836f0dd60092016c01f002a005c022804d009200b457b806706da022a033c011001e036442583c2805f1f344db402d801e004c024804d008a005c00a801f005a09f401f802e805b0ad43ca879b2cb61e5c016827d005e26dc161819a805f57fc19a402d8c6e2bea00fc049002a0ad400b8045009a004c007801f0f2a1e6c497802305ae067c016401f8092005400b80450026007c0338b61005b1f94012401f802e004c395872d0e4e01ba00ac045009a00b401780150046007a037c4d70049007e1b7801e802b4ca4016804d008a00bc0448aff09d61cb42d88017002a004400785d11c2a08241f783af0d2e236ca8e807f00c900be016804504da17442d8809b1a4a005c026800f00de0dc404583c3010a244c0174085888e0aecb68406f808a026c016826d0aa616c46928bb709d500b60268045002e0a5c042832d04ee02740268045002e00b4798809f00960c2417d812712a601bc8bb402d805a013400b812d008a027c933881b10c2012427380a12c7611dc18482fb12a601bc79640a1809a011400b809f07ae012c18482fb024e254c8be806f8b6e01ba04fd0cf1e120f5c86d409d808a0cb413b8c5a810b0cb48c190cd17122042012c025010a238486f409b801609da04bc58f0ced024e3b0943d18c902463f288a68117132441a40898b62001a01fc7bb0d860eb41aa818e806b102c01a4037807e3ea401b90188103005c797407f884618946cf80e680fb108c004407b802e019203ac02b07b501b62d9806c80df1adc04386ee80cb01bc03a91b50942019203ad0d506124622037c7e923124354037904900ea1cac2d994b705f645e203ac075094a465a00dc16f008a02240b7801b008a02ea03ac06500ea05bc04c805f292d01d61c8806504ba462457d90d510220bec1849179236a03fc25086b724b2215437e406f82160196391918880af1d7402b405b8b6201b202ccb23025e0142029c1910595012e703807d00f62c32019c4eb074a01b200cc01900661a6c1be81df2652543400585b500da219c2e6887e803300cc34d837d03c24ca421f8693003216d49418015002214240328047084100ce2da839f0066132c22340478e5a1c9c01a40338b6a546469240198b6a4a0c00a80190eae1a5c01980ad183500ce2da9283002a00643ab80330c92173445f40338b6a4a0c00a808a803316d41cf8697250600542c48bc30dfe07241af84cb03d1002600c8033092e123c000866b089e107c0f3804700124bb401881e70a0a) (q (ReplayFast.packedGroup 5 0x19ac67992d72a0a0012007d50d0f66003400080172652003c96b96010e721e8c26d80250bde01fa007c0171df61b9a001d3292a1a1efc9c1800f000600ac0148033003a0d0458e401d807200ac00780290066023c001801700f602dc00e8b63005e01e40108ed480672e6c62e801d185500a6001802b00f600040148c63110a1c1403b830b11561f5c6e94029800601ec0198b69005600044428077005100ce1a08002801f000c015950d06da0dbc1b08557001e00cc1a08b6880670d045b1949b15e1003e1a08b4e80072014a8680030056005c0478033006a0dbc3618f2f001e0d847f78051021e249c5b440358006005c03d8037006a2ea201bc02100021a3201ac00300f600840158017006a24ec63b40358056023c04040338056023c00b8c5d26ea2d8a001cd850056000c5f8950d03f6005c7f7803515e1000ea8680032a1a00cc6c481f50056005c01a807906de0f7a01ad0f3117a197402b40338056543401980b7006a000c015801700f231b487987ad117a197407681d32d620dfa01ac0b7002e00f4636804f16cd00ce00b8b1d196631dc3d680cc80271894009402f98ba2d8c1a38da080170004047800b005d00c6000802fa6522332015d329002a19ac005801b800211ba008c00100f64b8c0734009800212aa002c6a100030014211800100120044005802b004600ec0e24011800a108c9948066800b5434002807b00220034322864b087619ac03a4011800a01ec34c866b000200445958420802300bc04d800500f601143268009005e1034310843b0d321a5c335800d0036056c01983f9012a0ccc3a080490dde01ec34b8699000a10ec004801b001a1884206802f008a00cc0ad83f90cd6193404a89cd25ca004401a85bf1236138c01880010cf6005c23b8037052e08fc02680f30339013609688ef0be223444698861103a0e64ae690ce809305ec10c4045800a01ec310865b0b6e00bc9fd815b07f21034ab8807b0d2e061c002826f00be10ec34c80012a1a011411e828f2d1d011600280010f964e041a980a2806300bc03d86210d2e00c432d85b7030e007a018c00500f60024017869707fa000433d82970062005c60540338d8e020c0244031847e005c8c1918f230a069c46588d30f8a207494b95cd219900be015800100f61a5c0178009002e01ba017c07b0d2e00ba012c6e7004a03fc018402f865a316a002c4fb00f5000600290150002008cb28826f00550016335802f0056031c335802f0d320114002907f096a00ac00580432c92246c26b92c305be02148024005805e00ac00580330d324c340024045866612d403940338cd600bc063802a805f) (ReplayFast.packedGroup 3 0x4c0189329005200543358005004e023c007802303d617dc00c841e804f5434014400580524ca400a866b0f7e0014031950d03be009c194833302a20dca013d2c3004d00a600b93290025009e36184da8023004499480170026543400a84db0cd600fa008d3290e1e4b0c2f780ff002e004c3df801103d2135a008c7bf001200540328010804b00b40114021a652005200ec5d1003900060008026801b0034023401d801a0102007c5ef0222136a002c36f06e200143d9800d000254341be8775010e077c02a847529fa003c3348667124a11cc197826700b1003e00088ab00e211d45f38365186d0016000800f08ea))) (q (ReplayFast.packedGroup 2 0x4600b8906801b00ac0004007801a001a007c0050056012c040400b8046006403d807d274900160158df680034ca4000844703d2001400d802d2a1a002c01185d12b5607841b0800f00da004400f400f803617443df8705075a1b0c2ff813f0d7e014c00e4001a65201ec21186250002039a002c0172652) (q (ReplayFast.packedGroup 1 0xc20480091821000e01880210076001c21180030056010c19a800e800f00c4010803b00321744002866b005600343ea8fe1000e17fc008804310b9) (ReplayFast.packedGroup 0 0x148005004a4ca400a80030056000411a4003800a00c400580210056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35093 : (runProg 6 (evenMask 217) (s35093,get4 s35093 0) p35093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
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
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h38 h72 h82 h88 h90 h92 h94 h96 h100 h102 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7018,(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4318,Z7738,(R u79 Z788 79)⟩,⟨Z1980,(R (R Z5163 u38 38) u102 102),Z1980,Z1980⟩,⟨Z2686,Z5850,Z2686,Z2686⟩⟩,⟨⟨Z165,Z3683,Z7143,Z165⟩,⟨Z1046,(R (R Z4600 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2145,(R Z5317 u100 100),Z2145,Z2145⟩,⟨Z2872,(R Z6371 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7250 u82 82),(R u65 Z441 65)⟩,⟨(R u26 Z1296 26),Z4920,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2342,Z5452,Z2342,Z2342⟩,⟨(R u127 Z3049 127),Z6746,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z643,Z4164,(R Z7500 u88 88),Z643⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5035,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),Z6880,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7047 u82 82),(R u65 Z28 65)⟩,⟨Z922,(R Z4432 u100 100),Z7776,Z922⟩,⟨Z2029,Z5191,Z2029,Z2029⟩,⟨(R u113 Z2732 113),Z5991,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3718,Z7168,(R u65 Z225 65)⟩,⟨Z1083,Z4638,Z1083,Z1083⟩,⟨(R u108 Z2178 108),Z5350,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2908 u88 88),Z6547,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z492,Z3922,(R Z7276 u82 82),Z492⟩,⟨Z1363,Z4944,Z1363,Z1363⟩,⟨(R Z2369 u38 38),Z5499,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3097 u44 44),(R Z6765 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z697 u30 30),Z4192,(R Z7530 u88 88),(R Z697 u30 30)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5073,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),(R Z5784 u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6902 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R (R Z7083 u88 88) u92 92),(R u1 Z45 1)⟩,⟨Z971,(R (R Z4478 u38 38) u102 102),Z7829,Z971⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5219,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R Z2778 u38 38),Z6079,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3763,(R Z7195 u82 82),(R (R Z296 u72 72) u102 102)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨(R u108 Z2271 108),(R (R Z5388 u38 38) u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2958 113),Z6659,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4086 u38 38) u102 102),(R Z7319 u88 88),(R u79 Z539 79)⟩,⟨(R u26 Z1408 26),(R Z4981 u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2398 u102 102),(R (R Z5622 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3162 127),(R Z6806 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4242,(R Z7563 u88 88),(R u94 Z717 94)⟩,⟨(R Z1814 u100 100),Z5095,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z5800 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6936,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,Z7106,(R u65 Z118 65)⟩,⟨Z987,(R (R (R Z4554 u38 38) u100 100) u102 102),Z987,Z987⟩,⟨Z2112,(R Z5275 u100 100),Z2112,Z2112⟩,⟨(R u63 Z2814 63),(R (R Z6179 u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u8 Z366 8),Z3826,(R Z7217 u82 82),(R u8 Z366 8)⟩,⟨(R u8 Z1201 8),Z4726,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2300,Z5414,Z2300,Z2300⟩,⟨Z3003,Z6725,Z3003,Z3003⟩⟩,⟨⟨(R Z590 u44 44),Z4124,(R Z7432 u92 92),(R Z590 u44 44)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5016 u100 100),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2478,(R (R Z5672 u38 38) u102 102),Z2478,Z2478⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),Z4282,(R Z7646 u92 92),(R u79 Z744 79)⟩,⟨Z1886,Z5126,Z1886,Z1886⟩,⟨Z2653,(R (R Z5816 u38 38) u102 102),Z2653,Z2653⟩,⟨Z3380,(R Z6972 u92 92),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7024,(R u1 Z9 1)⟩,⟨Z811,(R Z4332 u100 100),Z7751,Z811⟩,⟨Z2004,Z5168,Z2004,Z2004⟩,⟨Z2695,Z5860,Z2695,Z2695⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3689,Z7148,(R (R Z189 u72 72) u100 100)⟩,⟨Z1053,(R (R Z4606 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2155,Z5321,Z2155,Z2155⟩,⟨Z2880,(R Z6395 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z455,Z3876,(R Z7258 u82 82),Z455⟩,⟨(R u26 Z1303 26),Z4925,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2347,(R (R Z5473 u38 38) u102 102),Z2347,Z2347⟩,⟨(R u127 Z3057 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4172,(R (R Z7505 u88 88) u92 92),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3240 63),Z6886,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R Z7052 u82 82),(R u65 Z32 65)⟩,⟨Z949,Z4444,Z7783,Z949⟩,⟨(R u8 Z2037 8),Z5196,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2743 113),Z6015,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7172,(R u65 Z233 65)⟩,⟨Z1092,Z4648,Z1092,Z1092⟩,⟨Z2189,(R (R (R Z5373 u38 38) u100 100) u102 102),Z2189,Z2189⟩,⟨Z2912,Z6567,Z2912,Z2912⟩⟩,⟨⟨Z503,Z4052,(R Z7281 u82 82),Z503⟩,⟨Z1382,Z4948,Z1382,Z1382⟩,⟨Z2375,Z5506,Z2375,Z2375⟩,⟨(R u108 Z3109 108),(R Z6781 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u94 Z705 94),Z4208,(R Z7539 u88 88),(R u94 Z705 94)⟩,⟨Z1765,(R (R Z5079 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z5788 u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),(R Z6907 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7088 u88 88),(R u65 Z66 65)⟩,⟨Z975,Z4486,Z7837,Z975⟩,⟨Z2083,(R (R Z5238 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2788,(R Z6103 u82 82),Z2788,Z2788⟩⟩,⟨⟨Z300,Z3774,(R Z7201 u82 82),Z300⟩,⟨(R (R Z1177 u88 88) u95 95),Z4699,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2278 108),Z5395,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u26 Z2972 26),Z6695,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z550 79),Z4098,Z7380,(R u79 Z550 79)⟩,⟨Z1447,Z4988,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5629,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6821 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4250,(R Z7571 u92 92),(R u15 Z728 15)⟩,⟨Z1821,Z5099,Z1821,Z1821⟩,⟨(R u49 Z2610 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,Z6944,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R Z7112 u92 92),(R u65 Z129 65)⟩,⟨Z994,(R Z4568 u100 100),Z994,Z994⟩,⟨Z2121,(R (R Z5281 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u127 Z2837 127),(R Z6211 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u8 Z375 8),Z3830,(R Z7224 u82 82),(R u8 Z375 8)⟩,⟨(R u26 Z1241 26),Z4905,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2315,Z5431,Z2315,Z2315⟩,⟨(R Z3013 u90 90),Z6730,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u108 Z600 108),Z4132,Z7459,(R u108 Z600 108)⟩,⟨(R u94 Z1535 94),(R Z5020 u100 100),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u108 Z2493 108),(R (R Z5679 u38 38) u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u94 Z3216 94),Z6854,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4290,(R Z7654 u92 92),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),Z5137,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2666,Z5824,Z2666,Z2666⟩,⟨Z3395,(R Z6981 u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z7034,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4348,Z7756,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2010,Z5178,Z2010,Z2010⟩,⟨(R Z2699 u100 100),Z5869,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3694,Z7154,(R (R Z193 u72 72) u100 100)⟩,⟨Z1072,(R (R Z4616 u38 38) u102 102),Z1072,Z1072⟩,⟨(R u108 Z2165 108),(R Z5342 u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2888,Z6439,Z2888,Z2888⟩⟩,⟨⟨Z472,Z3881,(R Z7266 u82 82),Z472⟩,⟨(R (R u26 Z1310 26) u30 30),Z4934,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2352,(R (R Z5478 u38 38) u102 102),Z2352,Z2352⟩,⟨Z3068,(R Z6755 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z671,Z4176,(R (R Z7510 u88 88) u92 92),Z671⟩,⟨Z1712,Z5054,Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R Z5770 u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),Z6892,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z7068 u88 88),(R u1 Z37 1)⟩,⟨Z960,Z4456,Z7795,Z960⟩,⟨Z2047,Z5201,Z2047,Z2047⟩,⟨Z2753,Z6027,Z2753,Z2753⟩⟩,⟨⟨Z247,Z3746,(R Z7184 u82 82),Z247⟩,⟨Z1112,Z4660,Z1112,Z1112⟩,⟨(R u108 Z2218 108),(R Z5379 u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2940 113),Z6591,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4060,(R Z7289 u82 82),(R Z509 u90 90)⟩,⟨(R (R Z1392 u92 92) u95 95),Z4953,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2381,Z5595,Z2381,Z2381⟩,⟨(R u63 Z3127 63),(R Z6796 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4220 u38 38) u102 102),(R Z7549 u88 88),(R u94 Z709 94)⟩,⟨Z1786,Z5084,Z1786,Z1786⟩,⟨(R u113 Z2568 113),(R (R Z5792 u38 38) u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3291 127),(R Z6911 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7094 u88 88),Z88⟩,⟨Z979,Z4498,Z7850,Z979⟩,⟨Z2099,Z5245,Z2099,Z2099⟩,⟨Z2797,Z6135,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R (R Z7206 u82 82) u88 88),(R u79 Z340 79)⟩,⟨(R u8 Z1185 8),Z4708,(R u8 Z1185 8),(R u8 Z1185 8)⟩,⟨(R u108 Z2287 108),Z5401,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u26 Z2981 26),(R Z6714 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4108,(R (R Z7399 u88 88) u92 92),(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),(R (R Z4993 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5649,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,(R Z6826 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z734 15),Z4262,Z7611,(R u15 Z734 15)⟩,⟨Z1828,(R (R Z5118 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2624 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,(R Z6949 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3661,Z7128,(R u8 Z146 8)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4580 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2133,Z5288,Z2133,Z2133⟩,⟨(R u127 Z2847 127),(R Z6231 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u8 Z379 8),Z3848,(R (R Z7229 u82 82) u92 92),(R u8 Z379 8)⟩,⟨(R Z1282 u90 90),(R Z4911 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2327,Z5438,Z2327,Z2327⟩,⟨(R Z3017 u90 90),Z6735,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u108 Z609 108),Z4144,Z7486,(R u108 Z609 108)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5024 u38 38) u102 102),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2509 49),Z5695,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,Z6865,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z759 15),Z4298,(R Z7669 u92 92),(R u15 Z759 15)⟩,⟨Z1913,(R Z5155 u100 100),Z1913,Z1913⟩,⟨Z2670,Z5833,Z2670,Z2670⟩,⟨Z3432,Z6998,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R Z7043 u82 82),(R u65 Z24 65)⟩,⟨(R u26 Z881 26),Z4360,Z7766,(R u26 Z881 26)⟩,⟨Z2024,Z5187,Z2024,Z2024⟩,⟨(R u49 Z2717 49),Z5955,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3701,Z7159,(R u1 Z211 1)⟩,⟨Z1077,Z4628,Z1077,Z1077⟩,⟨(R u108 Z2174 108),Z5346,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2899,(R Z6483 u92 92),Z2899,Z2899⟩⟩,⟨⟨(R u26 Z478 26),Z3886,(R Z7271 u82 82),(R u26 Z478 26)⟩,⟨Z1343,Z4939,Z1343,Z1343⟩,⟨Z2360,Z5484,Z2360,Z2360⟩,⟨Z3093,(R Z6760 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z692 u30 30),Z4184,(R Z7525 u88 88),(R Z692 u30 30)⟩,⟨Z1736,Z5060,Z1736,Z1736⟩,⟨(R u113 Z2540 113),(R Z5776 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),Z6897,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7079,(R u1 Z41 1)⟩,⟨Z966,Z4464,Z7815,Z966⟩,⟨(R Z2051 u38 38),Z5206,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6047 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3759,(R Z7189 u82 82),(R Z272 u38 38)⟩,⟨Z1130,Z4678,Z1130,Z1130⟩,⟨(R u108 Z2225 108),(R (R Z5383 u38 38) u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u113 Z2952 113),Z6615,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4074,(R Z7307 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1398 26),Z4963,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2390,(R Z5615 u100 100),Z2390,Z2390⟩,⟨(R u127 Z3151 127),(R Z6802 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4232,(R Z7554 u88 88),(R u94 Z713 94)⟩,⟨Z1808,Z5089,Z1808,Z1808⟩,⟨(R u113 Z2573 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),(R Z6916 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z7100,(R u1 Z104 1)⟩,⟨Z983,Z4508,Z983,Z983⟩,⟨Z2107,Z5255,Z2107,Z2107⟩,⟨(R Z2803 u102 102),Z6155,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,(R (R Z7211 u82 82) u88 88),(R u79 Z346 79)⟩,⟨(R u8 Z1192 8),Z4716,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5410,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z2992,(R Z6719 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z586,Z4117,(R Z7409 u88 88),Z586⟩,⟨(R u94 Z1482 94),Z4999,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2454,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2454,Z2454⟩,⟨(R Z3201 u30 30),Z6841,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4274 u100 100),Z7631,(R u15 Z739 15)⟩,⟨Z1837,Z5122,Z1837,Z1837⟩,⟨(R u113 Z2635 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3357,(R Z6957 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3668,Z7133,(R u8 Z158 8)⟩,⟨Z1023,(R (R Z4592 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2141,Z5307,Z2141,Z2141⟩,⟨Z2855,Z6339,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3861,(R (R Z7235 u82 82) u92 92),(R u1 Z426 1)⟩,⟨Z1287,Z4916,Z1287,Z1287⟩,⟨Z2338,Z5442,Z2338,Z2338⟩,⟨(R u63 Z3030 63),Z6740,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4156 u38 38) u102 102),(R Z7494 u88 88),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5028 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z5705,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3224,Z6870,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z765 15),Z4306,(R Z7682 u92 92),(R u15 Z765 15)⟩,⟨(R Z1922 u102 102),(R (R Z5159 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2678,Z5844,Z2678,Z2678⟩,⟨Z3437,Z7006,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,Z7019,(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4320,Z7739,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1989,(R (R Z5164 u38 38) u102 102),Z1989,Z1989⟩,⟨Z2688,Z5851,Z2688,Z2688⟩⟩,⟨⟨Z175,Z3684,Z7144,Z175⟩,⟨Z1048,(R (R Z4601 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2146,(R (R Z5318 u38 38) u102 102),Z2146,Z2146⟩,⟨Z2874,(R Z6379 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R Z7254 u82 82),(R u65 Z449 65)⟩,⟨(R u26 Z1297 26),Z4921,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2343,Z5453,Z2343,Z2343⟩,⟨(R u127 Z3050 127),Z6747,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4166,(R (R Z7502 u88 88) u92 92),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5043,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),Z6881,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R Z7049 u82 82),(R u65 Z29 65)⟩,⟨Z940,(R (R Z4434 u38 38) u102 102),Z7779,Z940⟩,⟨Z2030,Z5192,Z2030,Z2030⟩,⟨(R u113 Z2733 113),Z5995,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z7169,(R u65 Z226 65)⟩,⟨Z1086,Z4640,Z1086,Z1086⟩,⟨Z2180,(R (R Z5354 u38 38) u102 102),Z2180,Z2180⟩,⟨(R Z2909 u88 88),Z6555,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z496,Z3927,(R Z7277 u82 82),Z496⟩,⟨Z1364,Z4945,Z1364,Z1364⟩,⟨(R Z2370 u38 38),Z5503,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3099,(R Z6767 u92 92),Z3099,Z3099⟩⟩,⟨⟨Z702,Z4202,(R Z7532 u88 88),Z702⟩,⟨(R (R Z1761 u100 100) u102 102),Z5075,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2545 49),(R Z5785 u100 100),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,(R (R Z6903 u82 82) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R Z7085 u88 88),(R u65 Z62 65)⟩,⟨Z972,(R (R Z4480 u38 38) u102 102),Z7830,Z972⟩,⟨(R (R Z2080 u72 72) u102 102),Z5220,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z2779 u38 38),Z6087,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3764,(R Z7196 u82 82),(R (R Z297 u72 72) u102 102)⟩,⟨Z1168,Z4694,Z1168,Z1168⟩,⟨(R u108 Z2272 108),(R (R Z5389 u38 38) u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2961,Z6663,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4088 u38 38) u102 102),Z7331,(R u79 Z543 79)⟩,⟨(R u26 Z1409 26),(R (R Z4982 u38 38) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2399 u102 102),(R (R Z5623 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3163 127),Z6817,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z719,Z4244,(R Z7564 u88 88),Z719⟩,⟨(R Z1815 u100 100),Z5096,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z5801 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,Z6937,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R Z7109 u92 92),(R u65 Z126 65)⟩,⟨Z988,(R (R (R Z4556 u38 38) u100 100) u102 102),Z988,Z988⟩,⟨Z2113,(R Z5276 u100 100),Z2113,Z2113⟩,⟨(R u63 Z2815 63),(R Z6195 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u8 Z369 8),Z3827,(R Z7218 u82 82),(R u8 Z369 8)⟩,⟨(R Z1204 u32 32),Z4728,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2303,Z5415,Z2303,Z2303⟩,⟨Z3005,Z6727,Z3005,Z3005⟩⟩,⟨⟨(R Z591 u44 44),Z4126,Z7446,(R Z591 u44 44)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5017 u100 100),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R Z2479 u44 44),(R (R Z5676 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u94 Z3212 94),Z6847,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4284,(R Z7649 u92 92),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),(R Z5128 u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2655,Z5818,Z2655,Z2655⟩,⟨Z3392,(R Z6975 u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7026,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4334 u38 38) u102 102),Z7752,(R u49 (R u1 Z821 1) 49)⟩,⟨Z2006,Z5170,Z2006,Z2006⟩,⟨(R Z2696 u100 100),Z5863,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3690,Z7150,(R (R Z190 u72 72) u100 100)⟩,⟨Z1063,(R (R Z4608 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2156,Z5323,Z2156,Z2156⟩,⟨Z2883,(R Z6399 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z459,Z3878,(R Z7262 u82 82),Z459⟩,⟨(R u26 Z1304 26),(R Z4927 u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,(R (R Z5474 u38 38) u102 102),Z2348,Z2348⟩,⟨(R u127 Z3061 127),(R Z6751 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4173,(R (R Z7506 u88 88) u92 92),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5051,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),(R Z6887 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,Z7058,(R u65 Z34 65)⟩,⟨Z950,Z4448,Z7786,Z950⟩,⟨Z2038,(R Z5198 u100 100),Z2038,Z2038⟩,⟨(R u113 Z2744 113),Z6019,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3737,(R (R Z7174 u82 82) u88 88),(R u65 Z237 65)⟩,⟨Z1095,Z4652,Z1095,Z1095⟩,⟨(R Z2212 u44 44),(R Z5374 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2920 49),Z6571,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z506 u90 90),Z4054,(R Z7282 u82 82),(R Z506 u90 90)⟩,⟨(R (R Z1388 u92 92) u95 95),Z4949,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2377,Z5507,Z2377,Z2377⟩,⟨(R u108 Z3111 108),Z6791,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z706,(R Z4214 u100 100),(R Z7545 u88 88),Z706⟩,⟨Z1770,Z5080,Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R (R Z5789 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),(R Z6908 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z7089 u88 88),(R u65 Z68 65)⟩,⟨Z976,Z4490,Z7839,Z976⟩,⟨Z2084,Z5240,Z2084,Z2084⟩,⟨Z2790,(R Z6115 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3793,(R (R Z7202 u82 82) u88 88),(R u15 (R u8 Z308 8) 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4700,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2280 108),Z5396,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2977,Z6697,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),Z4100,Z7381,(R u79 Z551 79)⟩,⟨(R Z1468 u30 30),Z4989,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5639,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,(R Z6822 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),Z4252,(R Z7577 u92 92),(R u15 Z730 15)⟩,⟨Z1822,Z5100,Z1822,Z1822⟩,⟨(R u113 Z2621 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3321,Z6945,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R Z7114 u92 92),(R u65 Z130 65)⟩,⟨Z1006,(R Z4572 u100 100),Z1006,Z1006⟩,⟨Z2122,(R (R Z5282 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u127 Z2840 127),(R Z6219 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u8 Z376 8),Z3831,(R Z7225 u82 82),(R u8 Z376 8)⟩,⟨(R u26 Z1242 26),Z4906,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2318,Z5435,Z2318,Z2318⟩,⟨(R Z3014 u90 90),(R Z6731 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z602,Z4138,Z7460,Z602⟩,⟨(R u94 Z1536 94),(R (R Z5021 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u108 Z2497 108),Z5683,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3217,Z6855,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z751 79),Z4292,(R Z7657 u92 92),(R u79 Z751 79)⟩,⟨Z1897,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1897,Z1897⟩,⟨Z2667,Z5828,Z2667,Z2667⟩,⟨Z3397,Z6992,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7036,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4352,Z7758,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,Z5179,Z2015,Z2015⟩,⟨Z2700,Z5870,Z2700,Z2700⟩⟩,⟨⟨Z194,Z3696,Z7155,Z194⟩,⟨Z1074,(R (R Z4618 u38 38) u102 102),Z1074,Z1074⟩,⟨(R u108 Z2166 108),(R (R Z5343 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2891,(R Z6455 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u26 Z473 26),Z3882,(R Z7268 u82 82),(R u26 Z473 26)⟩,⟨(R (R u26 Z1311 26) u30 30),Z4935,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2354,(R (R Z5479 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3071,(R Z6756 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z676,Z4178,(R (R Z7511 u88 88) u92 92),Z676⟩,⟨(R Z1733 u38 38),Z5055,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2536 113),(R Z5771 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),Z6893,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,Z7072,(R u1 Z38 1)⟩,⟨Z961,Z4458,Z7802,Z961⟩,⟨(R u8 Z2048 8),Z5202,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2755,Z6031,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z249 8),Z3747,(R Z7185 u82 82),(R u8 Z249 8)⟩,⟨(R u94 Z1122 94),Z4662,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 Z2219 108),(R Z5380 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2943 113),Z6595,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4064,(R Z7290 u82 82),(R Z510 u90 90)⟩,⟨(R Z1393 u95 95),Z4954,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2384,(R Z5612 u100 100),Z2384,Z2384⟩,⟨(R u63 Z3128 63),(R Z6797 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,Z4222,(R Z7550 u88 88),Z710⟩,⟨Z1787,Z5085,Z1787,Z1787⟩,⟨(R u113 Z2569 113),(R (R Z5793 u38 38) u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),(R Z6913 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R Z7095 u92 92),(R u1 Z91 1)⟩,⟨Z980,Z4500,Z7851,Z980⟩,⟨Z2102,Z5246,Z2102,Z2102⟩,⟨(R Z2800 u102 102),Z6139,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R (R Z7207 u82 82) u88 88),(R u79 Z341 79)⟩,⟨Z1186,Z4710,Z1186,Z1186⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5404,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u26 Z2983 26),Z6716,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z562,Z4110,(R Z7401 u88 88),Z562⟩,⟨(R u94 Z1478 94),Z4994,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5650,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,(R Z6827 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),Z4264,Z7617,(R u15 Z735 15)⟩,⟨Z1830,Z5119,Z1830,Z1830⟩,⟨(R u113 Z2632 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,(R Z6952 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3663,Z7129,(R u8 Z147 8)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4584 u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2134,Z5289,Z2134,Z2134⟩,⟨(R u127 Z2849 127),(R Z6295 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3854,(R (R Z7230 u82 82) u92 92),(R u1 Z411 1)⟩,⟨(R Z1283 u90 90),(R (R Z4912 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,Z5439,Z2329,Z2329⟩,⟨Z3018,(R Z6736 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z612 u92 92),(R Z4150 u100 100),Z7488,(R Z612 u92 92)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R (R Z5025 u38 38) u102 102),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2510 49),Z5702,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3221 94),Z6866,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z4300,(R Z7670 u92 92),(R u15 (R u8 Z760 8) 15)⟩,⟨(R Z1918 u102 102),(R Z5156 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2671,Z5834,Z2671,Z2671⟩,⟨Z3433,Z6999,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7044 u82 82),(R u65 Z25 65)⟩,⟨(R u26 Z882 26),Z4364,Z7767,(R u26 Z882 26)⟩,⟨Z2025,Z5188,Z2025,Z2025⟩,⟨(R u49 Z2719 49),Z5959,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3703,Z7160,(R u1 Z212 1)⟩,⟨Z1079,Z4632,Z1079,Z1079⟩,⟨(R u108 Z2175 108),Z5347,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2902,(R Z6491 u92 92),Z2902,Z2902⟩⟩,⟨⟨Z481,Z3903,(R Z7272 u82 82),Z481⟩,⟨Z1356,Z4940,Z1356,Z1356⟩,⟨Z2361,Z5487,Z2361,Z2361⟩,⟨(R Z3094 u44 44),(R Z6761 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z694 u30 30),Z4186,(R Z7527 u88 88),(R Z694 u30 30)⟩,⟨(R Z1737 u38 38),(R Z5063 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2541,(R Z5779 u100 100),Z2541,Z2541⟩,⟨(R u127 Z3254 127),Z6898,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7080,(R u1 Z42 1)⟩,⟨Z967,Z4466,Z7820,Z967⟩,⟨Z2064,Z5207,Z2064,Z2064⟩,⟨Z2775,Z6063,Z2775,Z2775⟩⟩,⟨⟨Z281,Z3760,(R (R Z7190 u82 82) u92 92),Z281⟩,⟨Z1153,Z4680,Z1153,Z1153⟩,⟨Z2229,(R (R Z5385 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u113 Z2953 113),Z6619,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4076,(R (R Z7308 u88 88) u92 92),(R u15 Z519 15)⟩,⟨Z1402,Z4964,Z1402,Z1402⟩,⟨(R Z2395 u102 102),(R Z5616 u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3152 127),(R Z6803 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4236,(R Z7556 u88 88),(R u94 Z714 94)⟩,⟨Z1809,Z5090,Z1809,Z1809⟩,⟨(R u113 Z2575 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6930,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z7101,(R u65 Z115 65)⟩,⟨Z984,Z4510,Z984,Z984⟩,⟨Z2108,(R (R (R Z5268 u38 38) u100 100) u102 102),Z2108,Z2108⟩,⟨(R Z2804 u102 102),Z6159,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u8 Z356 8),Z3814,(R (R Z7212 u82 82) u88 88),(R u8 Z356 8)⟩,⟨(R u8 Z1194 8),Z4718,(R u8 Z1194 8),(R u8 Z1194 8)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5411,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z2994,Z6721,Z2994,Z2994⟩⟩,⟨⟨(R Z587 u44 44),Z4119,(R Z7410 u88 88),(R Z587 u44 44)⟩,⟨Z1490,Z5000,Z1490,Z1490⟩,⟨(R Z2475 u44 44),(R Z5668 u100 100),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3203 u30 30),Z6842,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4276 u100 100),Z7632,(R u15 Z741 15)⟩,⟨(R Z1843 u44 44),Z5123,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2636 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3359,(R Z6958 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3670,Z7135,(R u8 Z159 8)⟩,⟨Z1025,(R (R Z4593 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2142,Z5310,Z2142,Z2142⟩,⟨Z2859,Z6343,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R (R Z7236 u82 82) u92 92),(R u65 Z434 65)⟩,⟨(R u26 Z1290 26),Z4917,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2339,(R (R Z5445 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u63 Z3031 63),Z6741,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4158,(R Z7497 u88 88),(R u15 Z622 15)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5031,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u49 Z2524 49),Z5706,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),Z6871,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z4308,(R Z7686 u92 92),(R u15 (R u8 Z767 8) 15)⟩,⟨Z1923,(R (R Z5160 u38 38) u102 102),Z1923,Z1923⟩,⟨Z2680,Z5847,Z2680,Z2680⟩,⟨Z3445,Z7007,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,Z7020,(R u1 Z7 1)⟩,⟨(R u79 Z791 79),Z4322,Z7740,(R u79 Z791 79)⟩,⟨Z2001,Z5166,Z2001,Z2001⟩,⟨Z2691,Z5853,Z2691,Z2691⟩⟩,⟨⟨Z181,Z3686,Z7145,Z181⟩,⟨Z1051,(R (R Z4602 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2153,Z5319,Z2153,Z2153⟩,⟨Z2875,(R Z6387 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R Z7255 u82 82),(R u65 Z450 65)⟩,⟨(R u26 Z1298 26),Z4922,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2344,(R (R (R Z5464 u38 38) u100 100) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3051 127),(R Z6748 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4168,(R (R Z7503 u88 88) u92 92),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5044,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),Z6883,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R Z7050 u82 82),(R u65 Z30 65)⟩,⟨Z941,(R (R Z4436 u38 38) u102 102),Z7780,Z941⟩,⟨Z2035,Z5193,Z2035,Z2035⟩,⟨(R u113 Z2738 113),Z5999,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3721,Z7170,(R u65 Z227 65)⟩,⟨Z1088,Z4644,Z1088,Z1088⟩,⟨Z2182,Z5359,Z2182,Z2182⟩,⟨(R Z2910 u88 88),Z6559,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z498,Z3959,(R Z7279 u82 82),Z498⟩,⟨Z1366,Z4946,Z1366,Z1366⟩,⟨(R Z2373 u38 38),Z5504,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u108 Z3100 108),Z6776,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u94 Z703 94),Z4204,(R Z7536 u88 88),(R u94 Z703 94)⟩,⟨(R Z1762 u100 100),Z5076,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2546 49),(R Z5786 u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z6904 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R Z7086 u88 88),(R u65 Z63 65)⟩,⟨Z973,Z4482,Z7831,Z973⟩,⟨(R (R Z2081 u72 72) u100 100),Z5235,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2781,Z6091,Z2781,Z2781⟩⟩,⟨⟨(R Z298 u102 102),Z3765,(R Z7199 u82 82),(R Z298 u102 102)⟩,⟨Z1171,Z4696,Z1171,Z1171⟩,⟨(R u108 Z2274 108),Z5393,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2965,Z6667,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z544 79),Z4092,(R Z7336 u92 92),(R u79 Z544 79)⟩,⟨(R u26 Z1410 26),Z4986,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2400 u102 102),(R (R Z5624 u38 38) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3164 127),(R Z6819 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4246,(R Z7565 u88 88),(R u15 Z726 15)⟩,⟨Z1817,Z5097,Z1817,Z1817⟩,⟨(R u49 Z2608 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3318,Z6939,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7110 u92 92),(R u65 Z127 65)⟩,⟨Z989,(R Z4560 u100 100),Z989,Z989⟩,⟨Z2115,(R (R Z5277 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u63 Z2826 63),(R Z6199 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u8 Z372 8),Z3828,(R Z7219 u82 82),(R u8 Z372 8)⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨Z2304,Z5416,Z2304,Z2304⟩,⟨Z3008,Z6728,Z3008,Z3008⟩⟩,⟨⟨Z593,Z4128,Z7451,Z593⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5018 u100 100),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u108 Z2491 108),(R (R Z5677 u38 38) u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u94 Z3213 94),Z6849,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4286,(R Z7651 u92 92),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R (R Z5129 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2661,Z5819,Z2661,Z2661⟩,⟨Z3393,(R Z6979 u92 92),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7032,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4336 u38 38) u102 102),Z7753,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2007,Z5171,Z2007,Z2007⟩,⟨(R Z2697 u100 100),Z5864,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z191 u100 100),Z3691,Z7151,(R Z191 u100 100)⟩,⟨Z1070,(R (R Z4610 u38 38) u102 102),Z1070,Z1070⟩,⟨(R u108 Z2163 108),Z5324,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2884,(R Z6403 u92 92),Z2884,Z2884⟩⟩,⟨⟨(R u26 Z465 26),Z3879,(R Z7263 u82 82),(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),(R (R Z4928 u38 38) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2349,(R (R Z5476 u38 38) u102 102),Z2349,Z2349⟩,⟨(R u127 Z3062 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4174,(R (R Z7508 u88 88) u92 92),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),(R Z5762 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3242 63),Z6888,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7066,Z35⟩,⟨Z951,Z4452,Z7793,Z951⟩,⟨(R u8 Z2039 8),(R (R Z5199 u38 38) u102 102),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2745 113),Z6023,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R Z7175 u82 82),(R u65 Z238 65)⟩,⟨(R u94 Z1110 94),Z4654,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2214 u44 44),(R Z5377 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u49 Z2927 49),Z6579,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z507,Z4056,(R Z7287 u82 82),Z507⟩,⟨(R (R Z1389 u92 92) u95 95),Z4950,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2378,Z5508,Z2378,Z2378⟩,⟨(R u108 Z3114 108),(R Z6793 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4216 u100 100),(R Z7546 u88 88),(R u94 Z707 94)⟩,⟨Z1772,Z5081,Z1772,Z1772⟩,⟨(R u49 Z2550 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3270 63),(R Z6909 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R Z7091 u88 88),(R u65 Z70 65)⟩,⟨Z977,Z4492,Z7841,Z977⟩,⟨Z2090,Z5243,Z2090,Z2090⟩,⟨Z2792,(R Z6123 u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3794,(R (R (R Z7203 u82 82) u88 88) u92 92),(R u15 (R u8 Z309 8) 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4704,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2281 108),Z5399,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u26 Z2978 26),Z6703,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4104,Z7395,(R u79 Z555 79)⟩,⟨(R Z1469 u30 30),Z4990,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5643,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,(R Z6823 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),Z4254,Z7596,(R u15 Z731 15)⟩,⟨Z1824,Z5101,Z1824,Z1824⟩,⟨(R u113 Z2622 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3323,(R Z6946 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R Z7115 u92 92),Z139⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4574 u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2125,(R (R Z5283 u38 38) u102 102),Z2125,Z2125⟩,⟨(R u127 Z2841 127),(R Z6223 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u8 Z377 8),Z3832,(R Z7226 u82 82),(R u8 Z377 8)⟩,⟨Z1274,Z4908,Z1274,Z1274⟩,⟨Z2319,Z5436,Z2319,Z2319⟩,⟨(R Z3015 u90 90),Z6732,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u108 Z604 108),Z4140,Z7471,(R u108 Z604 108)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R (R Z5022 u38 38) u102 102),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u108 Z2498 108),Z5690,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u94 Z3218 94),Z6862,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4294,(R Z7659 u92 92),(R (R u79 Z757 79) u95 95)⟩,⟨Z1911,(R Z5153 u100 100),Z1911,Z1911⟩,⟨Z2668,Z5831,Z2668,Z2668⟩,⟨Z3399,Z6994,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7038 u82 82),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4354,Z7764,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,Z5184,Z2016,Z2016⟩,⟨(R u49 Z2706 49),Z5871,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,Z7156,(R u1 Z200 1)⟩,⟨Z1075,(R (R Z4620 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2169,Z5344,Z2169,Z2169⟩,⟨Z2896,(R Z6459 u92 92),Z2896,Z2896⟩⟩,⟨⟨(R u26 Z475 26),Z3883,(R Z7269 u82 82),(R u26 Z475 26)⟩,⟨(R (R u26 Z1314 26) u30 30),Z4936,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2355,(R (R Z5480 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3086,(R Z6757 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z680,Z4180,(R Z7522 u88 88),Z680⟩,⟨(R Z1734 u38 38),Z5056,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2537 113),(R Z5772 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),Z6894,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,Z7074,(R u1 Z39 1)⟩,⟨Z964,Z4460,Z7807,Z964⟩,⟨(R u8 Z2049 8),Z5204,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2764,Z6032,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z258 8),Z3756,(R Z7186 u82 82),(R u8 Z258 8)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4664,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u108 Z2223 108),(R Z5381 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2946 113),Z6599,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z511 u90 90),Z4070,(R Z7291 u82 82),(R Z511 u90 90)⟩,⟨(R u26 Z1396 26),(R (R Z4957 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2386,(R Z5613 u100 100),Z2386,Z2386⟩,⟨(R u63 Z3136 63),(R Z6799 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4224,(R Z7551 u88 88),(R u94 Z711 94)⟩,⟨Z1788,Z5086,Z1788,Z1788⟩,⟨(R u113 Z2570 113),(R (R Z5794 u38 38) u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3293 127),(R Z6914 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7097,(R u1 Z92 1)⟩,⟨Z981,Z4502,Z7852,Z981⟩,⟨Z2104,(R Z5248 u100 100),Z2104,Z2104⟩,⟨Z2801,Z6140,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R (R Z7208 u82 82) u88 88),(R u79 Z343 79)⟩,⟨(R u8 Z1188 8),Z4712,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5406,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u26 Z2984 26),(R Z6717 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z565,Z4112,(R Z7404 u88 88),Z565⟩,⟨(R u94 Z1480 94),Z4997,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5651,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3199 u30 30),(R Z6828 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z736 15),Z4266,Z7622,(R u15 Z736 15)⟩,⟨Z1831,Z5120,Z1831,Z1831⟩,⟨(R u113 Z2633 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R Z6955 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3665,Z7130,(R u8 Z148 8)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4588 u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2135,Z5303,Z2135,Z2135⟩,⟨(R u127 Z2850 127),Z6311,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R (R Z7231 u82 82) u92 92),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),Z4913,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,Z5440,Z2330,Z2330⟩,⟨(R u63 Z3024 63),Z6738,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z4152 u100 100),(R (R Z7489 u88 88) u92 92),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5026 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z5703,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3222 94),Z6867,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z762 15),Z4302,(R Z7671 u92 92),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R (R Z5157 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2672,Z5835,Z2672,Z2672⟩,⟨Z3434,Z7000,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7045 u82 82),(R u65 Z26 65)⟩,⟨Z887,Z4368,Z7768,Z887⟩,⟨Z2027,Z5189,Z2027,Z2027⟩,⟨(R u113 Z2727 113),(R Z5963 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3706,Z7161,(R u1 Z213 1)⟩,⟨Z1080,Z4634,Z1080,Z1080⟩,⟨(R u108 Z2176 108),Z5348,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2906,Z6535,Z2906,Z2906⟩⟩,⟨⟨Z486,Z3907,(R Z7274 u82 82),Z486⟩,⟨Z1361,(R Z4942 u100 100),Z1361,Z1361⟩,⟨Z2364,Z5490,Z2364,Z2364⟩,⟨(R Z3095 u44 44),(R Z6762 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z695 u30 30),Z4188,(R Z7528 u88 88),(R Z695 u30 30)⟩,⟨Z1758,(R (R Z5064 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u49 Z2542 49),(R Z5781 u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),Z6899,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,Z7081,(R u1 Z43 1)⟩,⟨Z969,Z4468,Z7821,Z969⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5212 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2776 u38 38),Z6067,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z294 u72 72),Z3761,(R Z7192 u82 82),(R Z294 u72 72)⟩,⟨Z1154,Z4684,Z1154,Z1154⟩,⟨Z2241,(R (R Z5386 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u113 Z2955 113),Z6623,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4082 u100 100),(R Z7313 u88 88),(R u15 Z524 15)⟩,⟨Z1403,Z4965,Z1403,Z1403⟩,⟨(R Z2396 u102 102),(R (R Z5617 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3153 127),(R Z6804 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z715,Z4238,(R Z7561 u88 88),Z715⟩,⟨(R Z1812 u100 100),(R (R Z5093 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2593 u82 82),(R (R Z5798 u38 38) u102 102),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3298 127),(R Z6932 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,Z7104,(R u65 Z116 65)⟩,⟨Z985,Z4512,Z985,Z985⟩,⟨Z2109,(R Z5273 u100 100),Z2109,Z2109⟩,⟨(R Z2805 u102 102),Z6163,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u8 Z359 8),Z3817,(R (R Z7213 u82 82) u88 88),(R u8 Z359 8)⟩,⟨Z1195,Z4720,Z1195,Z1195⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5412,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z2997,Z6722,Z2997,Z2997⟩⟩,⟨⟨(R Z588 u44 44),Z4120,Z7422,(R Z588 u44 44)⟩,⟨Z1491,Z5001,Z1491,Z1491⟩,⟨(R Z2476 u44 44),(R Z5669 u100 100),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3208,Z6844,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4278 u38 38) u102 102),(R Z7643 u92 92),(R u79 Z742 79)⟩,⟨Z1871,Z5124,Z1871,Z1871⟩,⟨Z2645,(R (R Z5814 u38 38) u102 102),Z2645,Z2645⟩,⟨Z3372,Z6969,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3680,Z7136,(R u8 Z160 8)⟩,⟨Z1037,(R (R Z4594 u38 38) u102 102),Z1037,Z1037⟩,⟨Z2143,Z5311,Z2143,Z2143⟩,⟨Z2860,(R Z6363 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R (R Z7237 u82 82) u92 92),(R u65 Z437 65)⟩,⟨(R u26 Z1291 26),Z4918,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2340,Z5450,Z2340,Z2340⟩,⟨(R u63 Z3037 63),Z6742,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4160,(R Z7498 u88 88),(R u15 Z630 15)⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z5032,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,⟨(R u113 Z2525 113),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),Z6873,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z785 79),Z4310,(R Z7687 u92 92),(R u79 Z785 79)⟩,⟨Z1977,(R (R Z5161 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2682,Z5848,Z2682,Z2682⟩,⟨Z3451,Z7013,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7021,(R u1 Z8 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4324,Z7747,(R u96 (R u79 Z794 79) 96)⟩,⟨Z2002,Z5167,Z2002,Z2002⟩,⟨(R Z2694 u100 100),Z5859,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z188 u72 72),Z3688,Z7146,(R Z188 u72 72)⟩,⟨Z1052,(R (R Z4604 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2154,Z5320,Z2154,Z2154⟩,⟨Z2878,(R Z6391 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R Z7256 u82 82),(R u65 Z452 65)⟩,⟨(R u26 Z1302 26),Z4924,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,(R Z5470 u100 100),Z2345,Z2345⟩,⟨(R u127 Z3056 127),(R Z6749 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4170,(R (R Z7504 u88 88) u92 92),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5047,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),(R Z6884 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R Z7051 u82 82),(R u65 Z31 65)⟩,⟨Z948,Z4440,Z7781,Z948⟩,⟨Z2036,Z5195,Z2036,Z2036⟩,⟨(R u113 Z2739 113),Z6007,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7171,(R u65 Z232 65)⟩,⟨Z1089,Z4646,Z1089,Z1089⟩,⟨Z2187,Z5361,Z2187,Z2187⟩,⟨(R Z2911 u88 88),Z6563,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z500,Z4050,(R Z7280 u82 82),Z500⟩,⟨Z1381,Z4947,Z1381,Z1381⟩,⟨(R Z2374 u38 38),Z5505,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u108 Z3105 108),Z6777,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z704,Z4206,(R Z7538 u88 88),Z704⟩,⟨(R Z1763 u102 102),(R Z5078 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2547 49),(R Z5787 u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R Z7087 u88 88),(R u65 Z65 65)⟩,⟨Z974,Z4484,Z7832,Z974⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5237 u100 100),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2783,Z6095,Z2783,Z2783⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3773,(R Z7200 u82 82),(R (R Z299 u72 72) u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4697,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2275 108),Z5394,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u26 Z2969 26),Z6691,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z545 79),Z4096,(R Z7340 u92 92),(R u79 Z545 79)⟩,⟨Z1414,Z4987,Z1414,Z1414⟩,⟨Z2401,Z5628,Z2401,Z2401⟩,⟨(R u127 Z3165 127),(R Z6820 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4248,(R Z7566 u88 88),(R u15 Z727 15)⟩,⟨Z1819,Z5098,Z1819,Z1819⟩,⟨(R u49 Z2609 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3319,Z6943,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R Z7111 u92 92),(R u65 Z128 65)⟩,⟨Z990,(R Z4564 u100 100),Z990,Z990⟩,⟨Z2116,(R (R Z5278 u38 38) u102 102),Z2116,Z2116⟩,⟨(R u127 Z2834 127),(R Z6203 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u8 Z374 8),Z3829,(R Z7220 u82 82),(R u8 Z374 8)⟩,⟨(R u26 Z1236 26),Z4904,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2313,Z5417,Z2313,Z2313⟩,⟨Z3012,Z6729,Z3012,Z3012⟩⟩,⟨⟨(R u108 Z595 108),Z4130,Z7454,(R u108 Z595 108)⟩,⟨(R u94 Z1534 94),(R Z5019 u100 100),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u108 Z2492 108),(R (R Z5678 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3214,Z6853,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z748 79),Z4288,(R Z7653 u92 92),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),Z5135,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2664,Z5823,Z2664,Z2664⟩,⟨Z3394,(R Z6980 u92 92),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z7033,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4344,Z7755,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2009,Z5175,Z2009,Z2009⟩,⟨(R Z2698 u100 100),Z5866,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3692,Z7152,(R (R Z192 u72 72) u100 100)⟩,⟨Z1071,(R (R Z4612 u38 38) u102 102),Z1071,Z1071⟩,⟨(R u108 Z2164 108),Z5325,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2886,Z6411,Z2886,Z2886⟩⟩,⟨⟨(R u26 Z471 26),Z3880,(R Z7264 u82 82),(R u26 Z471 26)⟩,⟨(R (R u26 Z1309 26) u30 30),Z4933,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2351,(R (R Z5477 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u127 Z3063 127),(R Z6754 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4175,(R (R Z7509 u88 88) u92 92),Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5053,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z5766 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),Z6891,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,Z7067,(R u1 Z36 1)⟩,⟨Z952,Z4454,Z7794,Z952⟩,⟨(R u8 Z2040 8),Z5200,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2750,Z6025,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3745,(R (R Z7176 u82 82) u92 92),(R u65 Z239 65)⟩,⟨(R u94 Z1111 94),Z4658,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 Z2217 108),(R Z5378 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u49 Z2932 49),Z6587,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z508 u90 90),Z4058,(R Z7288 u82 82),(R Z508 u90 90)⟩,⟨(R (R Z1390 u92 92) u95 95),Z4951,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2380,(R (R Z5589 u38 38) u102 102),Z2380,Z2380⟩,⟨(R Z3119 u92 92),(R (R Z6794 u88 88) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z708,(R (R Z4218 u38 38) u102 102),(R Z7548 u88 88),Z708⟩,⟨Z1774,Z5083,Z1774,Z1774⟩,⟨(R u49 Z2551 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R Z6910 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3594,(R Z7093 u88 88),(R Z87 u82 82)⟩,⟨Z978,Z4496,Z7842,Z978⟩,⟨Z2095,Z5244,Z2095,Z2095⟩,⟨Z2794,Z6131,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z320 15),Z3795,(R (R Z7205 u82 82) u88 88),(R u15 Z320 15)⟩,⟨Z1183,Z4706,Z1183,Z1183⟩,⟨(R u108 Z2284 108),Z5400,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u26 Z2980 26),Z6713,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4106,Z7397,(R u79 Z556 79)⟩,⟨(R Z1470 u30 30),(R Z4992 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5647,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3185,(R Z6825 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z732 15),Z4256,Z7604,(R u15 Z732 15)⟩,⟨Z1825,(R Z5117 u100 100),Z1825,Z1825⟩,⟨(R u113 Z2623 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,(R (R Z6947 u88 88) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3656,(R Z7117 u92 92),Z141⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4576 u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2130,(R (R Z5284 u38 38) u102 102),Z2130,Z2130⟩,⟨(R u127 Z2846 127),(R Z6227 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u8 Z378 8),Z3847,(R (R Z7228 u82 82) u92 92),(R u8 Z378 8)⟩,⟨Z1277,Z4909,Z1277,Z1277⟩,⟨Z2326,Z5437,Z2326,Z2326⟩,⟨(R Z3016 u90 90),Z6733,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u108 Z606 108),Z4142,Z7472,(R u108 Z606 108)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z5023 u38 38) u102 102),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2504,Z5694,Z2504,Z2504⟩,⟨(R u94 Z3219 94),Z6863,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z758,Z4296,(R Z7666 u92 92),Z758⟩,⟨Z1912,(R Z5154 u100 100),Z1912,Z1912⟩,⟨Z2669,Z5832,Z2669,Z2669⟩,⟨Z3420,Z6995,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R Z7039 u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u26 Z875 26),Z4356,Z7765,(R u26 Z875 26)⟩,⟨Z2019,Z5186,Z2019,Z2019⟩,⟨(R u49 Z2707 49),Z5872,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3699,Z7157,(R u1 Z201 1)⟩,⟨Z1076,Z4624,Z1076,Z1076⟩,⟨(R u108 Z2173 108),Z5345,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2897,(R Z6471 u92 92),Z2897,Z2897⟩⟩,⟨⟨(R u26 Z476 26),Z3885,(R Z7270 u82 82),(R u26 Z476 26)⟩,⟨Z1341,Z4937,Z1341,Z1341⟩,⟨Z2358,Z5483,Z2358,Z2358⟩,⟨(R Z3092 u44 44),(R Z6758 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z689,Z4182,(R Z7524 u88 88),Z689⟩,⟨(R Z1735 u38 38),Z5057,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2538 113),(R Z5773 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),Z6895,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z7078,(R u1 Z40 1)⟩,⟨Z965,Z4462,Z7814,Z965⟩,⟨(R u8 Z2050 8),Z5205,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2768,(R Z6035 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z261 8),Z3758,(R (R Z7188 u82 82) u88 88),(R u8 Z261 8)⟩,⟨Z1129,Z4676,Z1129,Z1129⟩,⟨(R u108 Z2224 108),(R (R Z5382 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u113 Z2947 113),Z6607,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z4072,(R Z7292 u82 82),Z512⟩,⟨(R u26 Z1397 26),Z4962,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2387,(R Z5614 u100 100),Z2387,Z2387⟩,⟨(R u63 Z3140 63),(R Z6800 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,Z4228,(R Z7553 u88 88),Z712⟩,⟨Z1789,Z5087,Z1789,Z1789⟩,⟨(R u113 Z2572 113),(R (R Z5795 u38 38) u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6915 u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,Z7098,(R u1 Z102 1)⟩,⟨Z982,Z4506,Z982,Z982⟩,⟨Z2105,(R (R Z5249 u38 38) u102 102),Z2105,Z2105⟩,⟨(R Z2802 u102 102),Z6147,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3811,(R (R Z7209 u82 82) u88 88),(R u79 Z344 79)⟩,⟨Z1189,Z4714,Z1189,Z1189⟩,⟨(R u108 Z2291 108),Z5408,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z2986,Z6718,Z2986,Z2986⟩⟩,⟨⟨Z579,Z4116,(R Z7407 u88 88),Z579⟩,⟨(R u94 Z1481 94),Z4998,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5652,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3200 u30 30),Z6839,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z737 15),Z4268,Z7629,(R u15 Z737 15)⟩,⟨Z1834,Z5121,Z1834,Z1834⟩,⟨(R u113 Z2634 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,(R Z6956 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3666,Z7131,(R u8 Z152 8)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z4590 u38 38) u102 102),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2136,Z5304,Z2136,Z2136⟩,⟨(R u127 Z2852 127),Z6319,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3860,(R (R Z7234 u82 82) u92 92),(R u1 Z421 1)⟩,⟨(R Z1286 u90 90),Z4915,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2331,Z5441,Z2331,Z2331⟩,⟨(R u63 Z3025 63),Z6739,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4154 u38 38) u102 102),(R Z7491 u88 88),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5027 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z5704,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3223 94),Z6868,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 (R u8 Z763 8) 15),Z4304,(R Z7672 u92 92),(R u15 (R u8 Z763 8) 15)⟩,⟨(R Z1920 u102 102),(R (R Z5158 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2673,Z5843,Z2673,Z2673⟩,⟨Z3436,Z7002,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7046 u82 82),(R u65 Z27 65)⟩,⟨Z917,Z4424,Z7775,Z917⟩,⟨Z2028,Z5190,Z2028,Z2028⟩,⟨(R u113 Z2731 113),(R Z5984 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,Z7162,(R u65 Z221 65)⟩,⟨Z1082,Z4636,Z1082,Z1082⟩,⟨(R u108 Z2177 108),Z5349,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2907 u88 88),Z6539,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z489,Z3911,(R Z7275 u82 82),Z489⟩,⟨Z1362,(R (R Z4943 u38 38) u102 102),Z1362,Z1362⟩,⟨Z2367,Z5493,Z2367,Z2367⟩,⟨(R Z3096 u44 44),(R Z6763 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z696 u30 30),Z4190,(R Z7529 u88 88),(R Z696 u30 30)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5070,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),(R Z5783 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z6900,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7082 u88 88),(R u1 Z44 1)⟩,⟨Z970,(R Z4476 u100 100),Z7822,Z970⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R Z5213 u38 38) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2777 u38 38),Z6071,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3762,(R Z7193 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨Z1155,Z4688,Z1155,Z1155⟩,⟨(R u108 Z2269 108),(R (R Z5387 u38 38) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2956 113),Z6649,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4084 u100 100),(R Z7317 u88 88),(R u15 Z531 15)⟩,⟨Z1404,Z4979,Z1404,Z1404⟩,⟨Z2397,(R (R Z5621 u38 38) u102 102),Z2397,Z2397⟩,⟨(R u127 Z3154 127),(R Z6805 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4240,(R Z7562 u88 88),(R u94 Z716 94)⟩,⟨(R Z1813 u100 100),Z5094,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,(R (R Z5799 u38 38) u102 102),Z2594,Z2594⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6934 u92 92),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,Z7105,(R u65 Z117 65)⟩,⟨Z986,(R (R (R Z4553 u38 38) u100 100) u102 102),Z986,Z986⟩,⟨Z2110,(R Z5274 u100 100),Z2110,Z2110⟩,⟨Z2806,Z6167,Z2806,Z2806⟩⟩,⟨⟨(R u8 Z365 8),Z3823,(R (R Z7214 u82 82) u88 88),(R u8 Z365 8)⟩,⟨(R u8 Z1198 8),Z4722,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2295,Z5413,Z2295,Z2295⟩,⟨Z3002,Z6724,Z3002,Z3002⟩⟩,⟨⟨(R Z589 u44 44),Z4122,(R Z7427 u92 92),(R Z589 u44 44)⟩,⟨(R Z1499 u95 95),(R (R (R Z5012 u38 38) u100 100) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2477 u44 44),(R Z5670 u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3210 94),Z6845,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4280 u38 38) u102 102),(R Z7645 u92 92),(R u79 Z743 79)⟩,⟨Z1885,Z5125,Z1885,Z1885⟩,⟨Z2647,(R (R Z5815 u38 38) u102 102),Z2647,Z2647⟩,⟨Z3378,Z6970,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,Z3682,Z7137,Z161⟩,⟨Z1038,(R (R Z4596 u38 38) u102 102),Z1038,Z1038⟩,⟨Z2144,Z5314,Z2144,Z2144⟩,⟨Z2871,(R Z6367 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R Z7248 u82 82),(R u65 Z440 65)⟩,⟨(R u26 Z1292 26),Z4919,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2341,Z5451,Z2341,Z2341⟩,⟨(R u127 Z3045 127),Z6744,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4162,(R Z7499 u88 88),(R u15 Z634 15)⟩,⟨Z1659,Z5033,Z1659,Z1659⟩,⟨(R u113 Z2526 113),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),Z6878,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4312,Z7734,(R u96 (R u79 Z787 79) 96)⟩,⟨Z1978,(R (R Z5162 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2684,Z5849,Z2684,Z2684⟩,⟨Z3452,Z7015,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35093 ok35093)
