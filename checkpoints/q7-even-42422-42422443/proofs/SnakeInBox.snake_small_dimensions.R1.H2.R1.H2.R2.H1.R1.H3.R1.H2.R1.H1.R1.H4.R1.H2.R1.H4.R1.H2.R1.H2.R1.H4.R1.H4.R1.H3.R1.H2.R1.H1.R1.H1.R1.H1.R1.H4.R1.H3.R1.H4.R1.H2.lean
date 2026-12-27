import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s15406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102261024423994) (lf 57349) (lf 57349)) (node (lf 11437260579116744491030) (lf 1062960569982205988) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13429720636300764741676) (lf 107213658587176)) (node (node (lf 10403029131) (lf 1004410480989077554) (lf 10403029131) (lf 10403029131)) (node (lf 57729259986953) (lf 115461874925636) (lf 57729259986953) (lf 57729259986953)) (lf 1693419988264583272) (lf 783712100156669976)) (node (node (lf 6107144219) (lf 134149546344456) (lf 6107144219) (lf 6107144219)) (lf 135804116164759) (lf 3391773) (lf 954848888547016732)) (node (node (lf 8486285992611741450374) (lf 9932505108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925351) (lf 3473751) (lf 100060658843692))) (node (node (node (lf 1597587) (lf 1135023662652096588) (lf 1597587) (lf 1597587)) (node (lf 32439015923739) (lf 882798990016774186) (lf 32439015923739) (lf 32439015923739)) (lf 7852679251) (lf 136350381572140)) (node (node (lf 5301985295) (lf 14966997074) (lf 5301985295) (lf 5301985295)) (node (lf 59928551710733) (lf 9002956974950468698186) (lf 59928551710733) (lf 59928551710733)) (lf 16846250203) (lf 102258474057752)) (node (node (lf 10478164982626875818004) (lf 909804095509135372) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1810525) (lf 3326251) (lf 981870486714155036)) (node (node (lf 128104447402121) (lf 115458653700116) (lf 128104447402121) (lf 128104447402121)) (lf 6778560549) (lf 3211625) (lf 119852807815212))) (node (node (node (lf 10000375941) (lf 122604942032908) (lf 10000375941) (lf 10000375941)) (node (lf 16912957596) (lf 990899676335603760) (lf 16912957596) (lf 16912957596)) (lf 8121131093) (lf 954870335869190202)) (node (node (lf 12013723795) (lf 6567707497755597504520) (lf 12013723795) (lf 12013723795)) (lf 120410819158163) (lf 1056887) (lf 95663954444312)) (node (node (lf 86441664369572614215221262) (lf 8117450174931155845132) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 68725718556749) (lf 3391803) (lf 963862685005742120)) (node (node (lf 59926403964941) (lf 1044928579017981988) (lf 59926403964941) (lf 59926403964941)) (lf 16577781927) (lf 3391869) (lf 1135023662652096556))) (node (node (node (lf 40133852209159) (lf 122606955348004) (lf 40133852209159) (lf 40133852209159)) (node (lf 125358554259650) (lf 1062977062656868400) (lf 125358554259650) (lf 125358554259650)) (lf 8121147447) (lf 138551552344140)) (node (node (lf 3691192343) (lf 8707610875103090622472) (lf 3691192343) (lf 3691192343)) (lf 134705007206611) (lf 3252619) (lf 6443073560)) (node (node (lf 1400995) (lf 9003074034455920082956) (lf 1400995) (lf 1400995)) (lf 778327) (lf 3342667) (lf 1134999473396187176)) (node (node (lf 26941189365801) (lf 990889780730806308) (lf 26941189365801) (lf 26941189365801)) (lf 1925227) (lf 13087014936) (lf 954858784151896110)))) (node (node (node (node (lf 1138821) (lf 6443073608) (lf 1138821) (lf 1138821)) (node (lf 93696104730988573316399126) (lf 15838576676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 138554371817700) (lf 100066497314860)) (node (node (lf 11476885643) (lf 1099000916571226162) (lf 11476885643) (lf 11476885643)) (node (lf 50033081294923) (lf 134153572876356) (lf 50033081294923) (lf 50033081294923)) (lf 16712130793) (lf 85767007469592)) (node (node (lf 10537361547) (lf 6272559594774731063308) (lf 10537361547) (lf 10537361547)) (lf 1108007568553853078) (lf 3359007) (lf 6715398554930970476572)) (node (node (lf 26940786663461) (lf 7305712375291212873748) (lf 26940786663461) (lf 26940786663461)) (lf 1925315) (lf 3318163) (lf 981884780365135916))) (node (node (node (lf 1409359877) (lf 119853210615884) (lf 1409359877) (lf 1409359877)) (node (lf 11585104751532957843482) (lf 1044928579018031146) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16846332147) (lf 819750800632234030)) (node (node (lf 11745222795) (lf 14967079004) (lf 11745222795) (lf 11745222795)) (node (lf 59929625468941) (lf 8707854105766852788298) (lf 59929625468941) (lf 59929625468941)) (lf 2072701) (lf 116553870049304)) (node (node (lf 10537361549) (lf 765688905688498188) (lf 10537361549) (lf 10537361549)) (lf 53332555816989) (lf 3506479) (lf 85768350056476)) (node (node (lf 32438747504683) (lf 134150351650836) (lf 32438747504683) (lf 32438747504683)) (lf 15906676933) (lf 3285391) (lf 5235114028))) (node (node (node (lf 4764803079) (lf 1004413776973873164) (lf 4764803079) (lf 4764803079)) (node (lf 565315) (lf 990900775847247920) (lf 565315) (lf 565315)) (lf 139104933028069) (lf 13086851144)) (node (node (lf 1946361877) (lf 747672307484622856) (lf 1946361877) (lf 1946361877)) (lf 8929206034056095482002) (lf 2056431) (lf 1116992771199516696)) (node (node (lf 1237135) (lf 8707754992490189996044) (lf 1237135) (lf 1237135)) (lf 139103053766869) (lf 3547567) (lf 1134999473395957800)) (node (node (lf 59926403915789) (lf 107756703318052) (lf 59926403915789) (lf 59926403915789)) (lf 66527500509225) (lf 3383707) (lf 119853210615852))) (node (node (node (lf 79791760605869319544422404) (lf 122609640030244) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1026937276495052932) (lf 9002902918560800620594) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712130791) (lf 981901280086278228)) (node (node (lf 14429642899) (lf 9002776794681489833992) (lf 14429642899) (lf 14429642899)) (lf 134705007206597) (lf 3350935) (lf 119853210615832)) (node (node (lf 6778363941) (lf 882786895388770324) (lf 6778363941) (lf 6778363941)) (lf 1585337444088922204) (lf 3440975) (lf 9298113868637915480104)) (node (node (lf 837769598262853778) (lf 13153894436) (lf 837769598262853778) (lf 837769598262853778)) (lf 16040960235) (lf 878304192388087836) (lf 95663954690094)))) (node (node (node (node (lf 1138823) (lf 1135023662652096584) (lf 1138823) (lf 1138823)) (node (lf 16577388695) (lf 1099005860212703268) (lf 16577388695) (lf 16577388695)) (lf 1958119) (lf 10939334700)) (node (node (lf 42334217805837) (lf 14966882372) (lf 42334217805837) (lf 42334217805837)) (node (lf 119860392116362) (lf 111063962566726) (lf 119860392116362) (lf 119860392116362)) (lf 8389615675) (lf 92361929850904)) (node (node (lf 14698111123) (lf 7453151215494289850380) (lf 14698111123) (lf 14698111123)) (lf 51133398212635) (lf 3195173) (lf 819740900531290140)) (node (node (lf 57727649128487) (lf 8117450179329202356244) (lf 57727649128487) (lf 57727649128487)) (lf 8929278100447367282850) (lf 3473761) (lf 102259413696556))) (node (node (node (lf 2483134469) (lf 138546787385420) (lf 2483134469) (lf 2483134469)) (node (lf 12550758555) (lf 8707664936990316838954) (lf 12550758555) (lf 12550758555)) (lf 16577880243) (lf 107214061436974)) (node (node (lf 9530605704) (lf 1099000919389798492) (lf 9530605704) (lf 9530605704)) (node (lf 1728595) (lf 134154512400466) (lf 1728595) (lf 1728595)) (lf 14020102025498824900700) (lf 136347495268376)) (node (node (lf 14832345229) (lf 8707628891700623392780) (lf 14832345229) (lf 14832345229)) (lf 51133398229021) (lf 3391797) (lf 981870487116922908)) (node (node (lf 1053944579064422562) (lf 801731996492808228) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7047274535) (lf 3408249) (lf 6443073580))) (node (node (node (lf 11208302727) (lf 122605478903828) (lf 11208302727) (lf 11208302727)) (node (lf 1614019) (lf 14093533232) (lf 1614019) (lf 1614019)) (lf 9298276040563618513108) (lf 13087014984)) (node (node (lf 5704491029) (lf 882780298319003656) (lf 5704491029) (lf 5704491029)) (lf 64327135158341) (lf 1958111) (lf 102261024309272)) (node (node (lf 2214830105) (lf 8707773006888699510796) (lf 2214830105) (lf 2214830105)) (lf 138553297944788) (lf 3260741) (lf 837761894499958824)) (node (node (lf 91277957943850287122137102) (lf 120952453464100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 13282196222757367775272) (lf 10939105304) (lf 138546787385388))) (node (node (node (lf 11342520453) (lf 14966636582) (lf 11342520453) (lf 11342520453)) (node (lf 47834057990151) (lf 127555295051826) (lf 47834057990151) (lf 47834057990151)) (lf 16577880247) (lf 981902379597906006)) (node (node (lf 963870385950048390) (lf 9002812823478508863496) (lf 963870385950048390) (lf 963870385950048390)) (lf 1098999269653364932) (lf 3293453) (lf 1135043453861691416)) (node (node (lf 88859811084653856798556166) (lf 1044916484390027284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1585337444088922144) (lf 3227987) (lf 95662343831596)) (node (node (lf 8929061901273685835922) (lf 1098986069003108388) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16040943819) (lf 1116999920441557020) (lf 954863182198407222)))) (node (node (node (node (lf 1204363) (lf 119852807864396) (lf 1204363) (lf 1204363)) (node (lf 2039991) (lf 107763280150566) (lf 2039991) (lf 2039991)) (lf 1958125) (lf 116561319460908)) (node (node (lf 10537246859) (lf 1004418179181199434) (lf 10537246859) (lf 10537246859)) (node (lf 59928551710789) (lf 129755660517446) (lf 59928551710789) (lf 59928551710789)) (lf 16980599003) (lf 981877083783626776)) (node (node (lf 1286173) (lf 765688905285795852) (lf 1286173) (lf 1286173)) (lf 8191345281055680184474) (lf 3162407) (lf 1116978477548503068)) (node (node (lf 57727112224777) (lf 9002902902068126203924) (lf 57727112224777) (lf 57727112224777)) (lf 7047258181) (lf 3162467) (lf 5100863532))) (node (node (node (lf 4630814725) (lf 1004418174752014344) (lf 4630814725) (lf 4630814725)) (node (lf 1532061) (lf 1062947375842476080) (lf 1532061) (lf 1532061)) (lf 9224480056519836713138) (lf 107214598160438)) (node (node (lf 10134659219) (lf 8707493781512778776584) (lf 10134659219) (lf 10134659219)) (node (lf 102158438020455122562727954) (lf 134156257230956) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980549853) (lf 95662612267032)) (node (node (lf 270351) (lf 9395634188) (lf 270351) (lf 270351)) (lf 53332555767837) (lf 3424567) (lf 92363808931880)) (node (node (lf 26941055131661) (lf 1044926379994693668) (lf 26941055131661) (lf 26941055131661)) (lf 15638257831) (lf 3506553) (lf 136347495546924))) (node (node (node (lf 11208417415) (lf 1004418175557320724) (lf 11208417415) (lf 11208417415)) (node (lf 1613893) (lf 16375513136) (lf 1613893) (lf 1613893)) (lf 1135041812513980628) (lf 119859854393420)) (node (node (lf 116558232961156) (lf 1062924286098178056) (lf 116558232961156) (lf 116558232961156)) (lf 51132995510293) (lf 8658034785) (lf 6443040792)) (node (node (lf 319523) (lf 127552744914956) (lf 319523) (lf 319523)) (lf 138553297895580) (lf 3457353) (lf 963862685005971496)) (node (node (lf 96218677297294) (lf 882803388063301668) (lf 96218677297294) (lf 96218677297294)) (lf 16712016101) (lf 10939367448) (lf 9297978763947629002798))) (node (node (node (lf 5033271307) (lf 122608700391472) (lf 5033271307) (lf 5033271307)) (node (lf 126457193447558) (lf 111063828348996) (lf 126457193447558) (lf 126457193447558)) (lf 9150697582724241866934) (lf 136352529055840)) (node (node (lf 1261025489527685128) (lf 115457848393736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1098999269653250196) (lf 3424537) (lf 819740897712635932)) (node (node (lf 127005338443943) (lf 8707628896098669903892) (lf 127005338443943) (lf 127005338443943)) (lf 1925349) (lf 3391829) (lf 1116988373152940076)) (node (node (lf 7852040213) (lf 1062958370958917668) (lf 7852040213) (lf 7852040213)) (lf 15772246187) (lf 92363473387560) (lf 100062001201206))))) (node (node (node (node (node (lf 90117) (lf 981886979388571706) (lf 90117) (lf 90117)) (node (lf 11437512784544503578662) (lf 14093533220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 110016824868412175078228012) (lf 107213658619944)) (node (node (lf 11476770955) (lf 1004413779524010034) (lf 11476770955) (lf 11476770955)) (node (lf 57729259970569) (lf 120959433146436) (lf 57729259970569) (lf 57729259970569)) (lf 1693423836756623464) (lf 819740897712504856)) (node (node (lf 6107389979) (lf 8707908112678497615880) (lf 6107389979) (lf 6107389979)) (lf 135804116066455) (lf 3440925) (lf 963856087935975452)) (node (node (lf 8486322021408760414342) (lf 990873288056373268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1990887) (lf 3490135) (lf 100060793061420))) (node (node (node (lf 7158066364012550996100) (lf 981902372551442508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11584834533905444192282) (lf 891806189405732906) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7852679219) (lf 136352529055788)) (node (node (lf 1171595) (lf 1004423677276291154) (lf 1171595) (lf 1171595)) (node (lf 59929625468997) (lf 120959835799626) (lf 59929625468997) (lf 59929625468997)) (lf 16846250171) (lf 4832198680)) (node (node (lf 10478164982626875817996) (lf 9395535884) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 53332555817045) (lf 3440941) (lf 85768350040092)) (node (node (lf 15637749897) (lf 120956211920916) (lf 15637749897) (lf 15637749897)) (lf 16443580645) (lf 3309929) (lf 6443040812))) (node (node (node (lf 13221601413) (lf 1004396184787566604) (lf 13221601413) (lf 13221601413)) (node (lf 516155) (lf 1062957271447273520) (lf 516155) (lf 516155)) (lf 8389566549) (lf 107214866743354)) (node (node (lf 12013756563) (lf 81372987424776) (lf 12013756563) (lf 12013756563)) (lf 8929206034056162730178) (lf 1007735) (lf 100060390408216)) (node (node (lf 1269911) (lf 8707745985290935238668) (lf 1269911) (lf 1269911)) (lf 51132995575837) (lf 3440955) (lf 981877083783659560)) (node (node (lf 26941055082509) (lf 1062942977795899428) (lf 26941055082509) (lf 26941055082509)) (lf 15503777959) (lf 3416479) (lf 117654187327532))) (node (node (node (lf 40133852209157) (lf 122607492284452) (lf 40133852209157) (lf 40133852209157)) (node (lf 116561454579844) (lf 107764085456946) (lf 116561454579844) (lf 116561454579844)) (lf 7986896951) (lf 117660831105102)) (node (node (lf 5838675991) (lf 9002758780282980319240) (lf 5838675991) (lf 5838675991)) (lf 134704470319301) (lf 3260675) (lf 136347495530520)) (node (node (lf 1466531) (lf 765693303332306964) (lf 1466531) (lf 1466531)) (lf 778319) (lf 3391821) (lf 981877083783921704)) (node (node (lf 167129056116776) (lf 1044932977064558628) (lf 167129056116776) (lf 167129056116776)) (lf 7315742795) (lf 136352529055768) (lf 95663954657326)))) (node (node (node (node (lf 1204357) (lf 136347495530568) (lf 1204357) (lf 1204357)) (node (lf 12282388647) (lf 16375513124) (lf 12282388647) (lf 12282388647)) (lf 1957999) (lf 107214597963820)) (node (node (lf 13624500363) (lf 1004411581708681284) (lf 13624500363) (lf 13624500363)) (node (lf 58829174317131) (lf 8707854102468317904964) (lf 58829174317131) (lf 58829174317131)) (lf 16712114409) (lf 981870486713761816)) (node (node (lf 12550643867) (lf 666609713886167052) (lf 12550643867) (lf 12550643867)) (lf 9076798001593970114710) (lf 3408159) (lf 783712101901647900)) (node (node (lf 22542605918217) (lf 97866467393556) (lf 22542605918217) (lf 22542605918217)) (lf 1925283) (lf 3375457) (lf 100062001020972))) (node (node (node (lf 2483101701) (lf 1117012562409111628) (lf 2483101701) (lf 2483101701)) (node (lf 12550824107) (lf 1062942977795948586) (lf 12550824107) (lf 12550824107)) (lf 16443662547) (lf 837765199141748782)) (node (node (lf 1171597) (lf 15571083368) (lf 1171597) (lf 1171597)) (node (lf 12249124504285601103884) (lf 9003002010946742485066) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 14020102025499227619436) (lf 117653515894808)) (node (node (lf 10537312397) (lf 7305676342096147333132) (lf 10537312397) (lf 10537312397)) (lf 51133398294605) (lf 3522863) (lf 954848889352650780)) (node (node (lf 90068884532266470469812234) (lf 9003001981259928535060) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 16443547845) (lf 3482023) (lf 116553870311468))) (node (node (node (lf 4765048839) (lf 1004418175020449804) (lf 4765048839) (lf 4765048839)) (node (lf 581699) (lf 1062958370958917680) (lf 581699) (lf 581699)) (lf 139104933028053) (lf 13086867528)) (node (node (lf 46731190542357) (lf 765686706262540296) (lf 46731190542357) (lf 46731190542357)) (lf 1744981) (lf 2056415) (lf 102259413696536)) (node (node (lf 1826967) (lf 7748542315054057996300) (lf 1826967) (lf 1826967)) (lf 121510733455517) (lf 3178821) (lf 783718698971414568)) (node (node (lf 11068532859376786292748) (lf 108856349163556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 13282196222757368004680) (lf 3408255) (lf 1117012562409111596))) (node (node (node (lf 9740205152083657170950) (lf 1826852) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1630279) (lf 111062620389426) (lf 1630279) (lf 1630279)) (lf 16712130775) (lf 116561319559252)) (node (node (lf 12282159239) (lf 9127198728) (lf 12282159239) (lf 12282159239)) (lf 121510330671253) (lf 3211529) (lf 1117012562409111576)) (node (node (lf 88255274378863047984037892) (lf 891794094777729044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1585320401457348640) (lf 3457359) (lf 1134999473396383784)) (node (node (lf 1089973376620322978) (lf 990899676335603748) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 16846266603) (lf 954870333855924252) (lf 1135002771931103278)))) (node (node (node (node (lf 1204359) (lf 136347495694408) (lf 1204359) (lf 1204359)) (node (lf 135801968320663) (lf 801731996492890150) (lf 135801968320663) (lf 135801968320663)) (lf 1958063) (lf 13086818348)) (node (node (lf 9887652997285959254020) (lf 1062972120760156228) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128656485138570) (lf 115462009143366) (lf 128656485138570) (lf 128656485138570)) (lf 8255135803) (lf 837761893560287256)) (node (node (lf 12550627467) (lf 8707529812508821061644) (lf 12550627467) (lf 12550627467)) (lf 104576584825608357357895706) (lf 3227941) (lf 837755297698627612)) (node (node (lf 57727112241161) (lf 9002893894868871446548) (lf 57727112241161) (lf 57727112241161)) (lf 1876069) (lf 3490145) (lf 954865381221548076))) (node (node (node (lf 4630618117) (lf 1135043453861691468) (lf 4630618117) (lf 4630618117)) (node (lf 16845856939) (lf 129753781469226) (lf 16845856939) (lf 16845856939)) (lf 16846315731) (lf 1116988376039227438)) (node (node (lf 1812111379) (lf 5460866824533992112136) (lf 1812111379) (lf 1812111379)) (node (lf 50033618231379) (lf 9003002015344788996178) (lf 50033618231379) (lf 50033618231379)) (lf 139105067180253) (lf 138546786959384)) (node (node (lf 990878240020267148) (lf 801717702841729036) (lf 990878240020267148) (lf 990878240020267148)) (lf 68725718605853) (lf 3424565) (lf 783718697226567720)) (node (node (lf 1053937981793255562) (lf 891803990382395428) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 7986798663) (lf 3424633) (lf 136347495530540))) (node (node (node (lf 13355786375) (lf 122605479002132) (lf 13355786375) (lf 13355786375)) (node (lf 1630403) (lf 14764703792) (lf 1630403) (lf 1630403)) (lf 1135043461982863588) (lf 136352529055816)) (node (node (lf 85771907383428) (lf 891787497707962376) (lf 85771907383428) (lf 85771907383428)) (lf 46734814781461) (lf 137455464202462) (lf 1116994970222805016)) (node (node (lf 6509830173) (lf 9002920912068589207564) (lf 6509830173) (lf 6509830173)) (lf 121510666338460) (lf 3293509) (lf 92364077596712)) (node (node (lf 91277957943849737030778894) (lf 127550328537124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 13282196222757233557544) (lf 13086588952) (lf 1135043453861691436))) (node (node (node (lf 92368171745412) (lf 1004410480452206634) (lf 92368171745412) (lf 92368171745412)) (node (lf 98531217821732469624815622) (lf 134152364916786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781975) (lf 119859854442586)) (node (node (lf 10330320810210796666888) (lf 107761266884616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 990909030104334484) (lf 3326221) (lf 756690502258327580)) (node (node (lf 88859811120682653817520134) (lf 1062930883167944724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 843877) (lf 3277139) (lf 95662612267052)) (node (node (lf 3422855189) (lf 909835981346619428) (lf 3422855189) (lf 3422855189)) (lf 16040943787) (lf 1135014318951071772) (lf 100062001168438)))) (node (node (node (node (lf 1335435) (lf 6443089996) (lf 1335435) (lf 1335435)) (node (lf 2039977) (lf 108862791794726) (lf 2039977) (lf 2039977)) (lf 1958121) (lf 117658683621420)) (node (node (lf 10537246853) (lf 14966931530) (lf 10537246853) (lf 10537246853)) (node (lf 42336231399437) (lf 134153707094086) (lf 42336231399437) (lf 42336231399437)) (lf 16980598971) (lf 1116985074618007576)) (node (node (lf 51129237020685) (lf 801717702841630732) (lf 51129237020685) (lf 51129237020685)) (lf 9224371956933029675162) (lf 3326247) (lf 85767142080540)) (node (node (lf 57727649128457) (lf 7748542319452104507412) (lf 57727649128457) (lf 57727649128457)) (lf 7047258149) (lf 3309923) (lf 5235081260))) (node (node (node (lf 9463472261) (lf 14966390792) (lf 9463472261) (lf 9463472261)) (node (lf 2072763) (lf 1098976173398310960) (lf 2072763) (lf 2072763)) (lf 2007157) (lf 981891933365026870)) (node (node (lf 10403094675) (lf 666607514057605128) (lf 10403094675) (lf 10403094675)) (lf 120410953392339) (lf 16980484317) (lf 95662746484760)) (node (node (lf 221207) (lf 990868890009862156) (lf 221207) (lf 221207)) (lf 68725987057741) (lf 3506487) (lf 92364077367336)) (node (node (lf 59926672416811) (lf 1062940778772611108) (lf 59926672416811) (lf 59926672416811)) (lf 16040911047) (lf 3187075) (lf 138546787237932))) (node (node (node (lf 13355901063) (lf 14966489108) (lf 13355901063) (lf 13355901063)) (node (lf 46734412161093) (lf 1044956066809086000) (lf 46734412161093) (lf 46734412161093)) (lf 1135043461982748884) (lf 10939531340)) (node (node (lf 954848892909928580) (lf 1098953083654012936) (lf 954848892909928580) (lf 954848892909928580)) (lf 64327672045589) (lf 3162371) (lf 136347495497752)) (node (node (lf 352291) (lf 129751768203276) (lf 352291) (lf 352291)) (lf 1826911) (lf 3162443) (lf 981877083783888936)) (node (node (lf 130853629149350) (lf 891810587452260388) (lf 130853629149350) (lf 130853629149350)) (lf 15638241449) (lf 13086851096) (lf 837765193034842158))) (node (node (node (lf 5033385995) (lf 122609103093808) (lf 5033385995) (lf 5033385995)) (node (lf 1035945575395639430) (lf 8117477227315245695044) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2039929) (lf 1135043458626453624)) (node (node (lf 1261025489527668744) (lf 120955406614536) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1761367) (lf 3490073) (lf 85766739165212)) (node (node (lf 127005875364007) (lf 9002776801278559600660) (lf 127005875364007) (lf 127005875364007)) (lf 1990885) (lf 3424597) (lf 1135002771930857516)) (node (node (lf 169332575715348) (lf 1098987168514752548) (lf 169332575715348) (lf 169332575715348)) (lf 1941613) (lf 107213658357800) (lf 1135007169977614390))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102261024456762) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578646) (lf 14764703780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16980484331) (lf 1116999921246863400)) (node (node (lf 13624254603) (lf 1004418177570586674) (lf 13624254603) (lf 13624254603)) (node (lf 1477237857281671176) (lf 127556503011396) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 1693423836756607080) (lf 837755296490422296)) (node (node (lf 85232590957988797898440714) (lf 9003056017858387312648) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1108007568553951430) (lf 3490077) (lf 85768349777948)) (node (node (lf 8486322024707295297670) (lf 1098959680723877908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1892547) (lf 3359067) (lf 954863182198259756))) (node (node (node (lf 1089541) (lf 117654187327564) (lf 1089541) (lf 1089541)) (node (lf 11585104751532957909034) (lf 11408900138) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7718199347) (lf 138549404860460)) (node (node (lf 1171591) (lf 1062972121699680338) (lf 1171591) (lf 1171591)) (node (lf 51132458639373) (lf 129755928952906) (lf 51132458639373) (lf 51132458639373)) (lf 16846119099) (lf 5100634136)) (node (node (lf 10478164980977407000588) (lf 1044912086343516172) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 53332555817037) (lf 3506477) (lf 1116978477548535836)) (node (node (lf 127554691580040) (lf 127553281785876) (lf 127554691580040) (lf 127554691580040)) (lf 15638241477) (lf 3342697) (lf 136347495497772))) (node (node (node (lf 13221666949) (lf 1004400582834143244) (lf 13221666949) (lf 13221666949)) (node (lf 516151) (lf 1098986069003108400) (lf 516151) (lf 516151)) (lf 136905641320661) (lf 1116999922454822970)) (node (node (lf 14161436819) (lf 8707529810309797806088) (lf 14161436819) (lf 14161436819)) (lf 8043744303020015894674) (lf 974959) (lf 100060658843672)) (node (node (lf 1269903) (lf 9002893890470824935436) (lf 1269903) (lf 1269903)) (lf 68725718556701) (lf 3506491) (lf 92365419544616)) (node (node (lf 59926672416805) (lf 1098971775351734308) (lf 59926672416805) (lf 59926672416805)) (lf 9076870068535266164902) (lf 3539325) (lf 1117010363385823276))) (node (node (node (lf 40134926082057) (lf 122608700391460) (lf 40134926082057) (lf 40134926082057)) (node (lf 125357547602052) (lf 9002893911361545863218) (lf 125357547602052) (lf 125357547602052)) (lf 7986667575) (lf 13087014990)) (node (node (lf 5838921751) (lf 765686706665242632) (lf 5838921751) (lf 5838921751)) (lf 117112149942421) (lf 3285391) (lf 138546787221528)) (node (node (lf 3020234789) (lf 81367081975828) (lf 3020234789) (lf 3020234789)) (lf 1827035) (lf 3359055) (lf 92365419806760)) (node (node (lf 1466419) (lf 891820483057057828) (lf 1466419) (lf 1466419)) (lf 7315742763) (lf 89620667007004) (lf 1116988373153153070)))) (node (node (node (node (lf 1335429) (lf 116553870327880) (lf 1335429) (lf 1335429)) (node (lf 12282290327) (lf 1062970465587003428) (lf 12282290327) (lf 12282290327)) (lf 7449731119) (lf 102265520603180)) (node (node (lf 7453250302387237781643) (lf 1004413780731969604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99740291233316286277107722) (lf 9003002007648207601732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 136905708437736) (lf 1116978477548142616)) (node (node (lf 14698127515) (lf 6567707499954620760076) (lf 14698127515) (lf 14698127515)) (lf 1794139) (lf 3440927) (lf 783712102170083356)) (node (node (lf 57727112241189) (lf 8560090972305744085012) (lf 57727112241189) (lf 57727112241189)) (lf 1990851) (lf 3408225) (lf 1116992771199516716))) (node (node (node (lf 4630585349) (lf 1135026961187029068) (lf 4630585349) (lf 4630585349)) (node (lf 12550824091) (lf 7453286339975785627690) (lf 12550824091) (lf 12550824091)) (lf 16443662515) (lf 107214061240366)) (node (node (lf 1171593) (lf 15839518828) (lf 1171593) (lf 1171593)) (node (lf 12322920488879339945998) (lf 9003074068540780544074) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 14020102025499227619420) (lf 119852807585816)) (node (node (lf 121506572181645) (lf 93467883945996) (lf 121506572181645) (lf 121506572181645)) (lf 51133398294557) (lf 3211569) (lf 8043744272225569259548)) (node (node (lf 102816082649227) (lf 9003056024455457079316) (lf 102816082649227) (lf 102816082649227)) (lf 1099008067021611204) (lf 3252619) (lf 117653516156972))) (node (node (node (lf 9597689991) (lf 14966423564) (lf 9597689991) (lf 9597689991)) (node (lf 614467) (lf 13556596784) (lf 614467) (lf 614467)) (lf 136905641205973) (lf 116561319460936)) (node (node (lf 1677893637) (lf 74770012209160) (lf 1677893637) (lf 1677893637)) (lf 51132995625029) (lf 2023663) (lf 102259682131992)) (node (node (lf 1826959) (lf 111060070252556) (lf 1826959) (lf 1826959)) (lf 139103053766813) (lf 3195205) (lf 819747495990444072)) (node (node (lf 1433647) (lf 111055640854564) (lf 1433647) (lf 1433647)) (lf 13282128667113555558440) (lf 3539327) (lf 1135026961187029036))) (node (node (node (lf 9740205152083657170948) (lf 129757338239012) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 47834058006599) (lf 115460666966066) (lf 47834058006599) (lf 47834058006599)) (lf 16712130743) (lf 1117009268907638868)) (node (node (lf 14429642887) (lf 1062924286098276360) (lf 14429642887) (lf 14429642887)) (lf 134705007206549) (lf 3293449) (lf 136347495694360)) (node (node (lf 1368103) (lf 909808493555646484) (lf 1368103) (lf 1368103)) (lf 12987084341976450695200) (lf 3490127) (lf 819750793317302316)) (node (node (lf 1089971177395601554) (lf 1044942872669356068) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15906726091) (lf 981891931620196380) (lf 837769592691966006)))) (node (node (node (node (lf 1335431) (lf 138546787385416) (lf 1335431) (lf 1335431)) (node (lf 1107986125593821334) (lf 891803990382477350) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040943791) (lf 13086851116)) (node (node (lf 9887797121270128132100) (lf 1099000917779185732) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1053962173196812426) (lf 120959567364166) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980599027) (lf 92363808899096)) (node (node (lf 14698373275) (lf 9002677717688710758412) (lf 14698373275) (lf 14698373275)) (lf 121510733439179) (lf 3309861) (lf 837755299040804892)) (node (node (lf 26940786647049) (lf 7453376399873705295892) (lf 26940786647049) (lf 26940786647049)) (lf 7315726437) (lf 3514795) (lf 102261024309292))) (node (node (node (lf 2483200005) (lf 981901273442500692) (lf 2483200005) (lf 2483200005)) (node (lf 16845856923) (lf 9003001993354556440618) (lf 16845856923) (lf 16845856923)) (lf 16846315699) (lf 1135002774548742190)) (node (node (lf 5570207763) (lf 630578717038575624) (lf 5570207763) (lf 5570207763)) (node (lf 50033618214931) (lf 134155183489116) (lf 50033618214931) (lf 50033618214931)) (lf 16980599021) (lf 837765192095219736)) (node (node (lf 270363) (lf 882782497342357516) (lf 270363) (lf 270363)) (lf 53332555767885) (lf 3359031) (lf 819747494782402600)) (node (node (lf 1053944578863022218) (lf 909818389160312868) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 6912794663) (lf 3449251) (lf 138546787221548))) (node (node (node (lf 11208351879) (lf 1004400583371014164) (lf 11208351879) (lf 11208351879)) (node (lf 1663171) (lf 15570108464) (lf 1663171) (lf 1663171)) (lf 1135043461982863572) (lf 116553870311459)) (node (node (lf 954848892909928580) (lf 9127100424) (lf 954848892909928580) (lf 954848892909928580)) (lf 64327135158293) (lf 8658067577) (lf 5100863512)) (node (node (lf 6509830169) (lf 115458116829196) (lf 6509830169) (lf 6509830169)) (lf 1135028616763703452) (lf 3342661) (lf 92364211814440)) (node (node (lf 96218744414351) (lf 129749620228132) (lf 96218744414351) (lf 96218744414351)) (lf 16712016103) (lf 95668450738200) (lf 6863008546213539004462))) (node (node (node (lf 1138699) (lf 14966669354) (lf 1138699) (lf 1138699)) (node (lf 126458200121538) (lf 9003056040948131495986) (lf 126458200121538) (lf 126458200121538)) (lf 16577781943) (lf 1117012567442522202)) (node (node (lf 1261025489527685140) (lf 108860778528776) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1098995421161226388) (lf 3375385) (lf 756690504137375772)) (node (node (lf 100617059377319) (lf 1098959680723779604) (lf 100617059377319) (lf 100617059377319)) (lf 106994141370981130044981282) (lf 3293523) (lf 954858784151683116)) (node (node (lf 7852154917) (lf 13288128548) (lf 7852154917) (lf 7852154917)) (lf 16846250187) (lf 92361929850915) (lf 1116992771199664182)))) (node (node (node (node (lf 1597579) (lf 981901273039798348) (lf 1597579) (lf 1597579)) (node (lf 16644489384) (lf 127554489745446) (lf 16644489384) (lf 16644489384)) (lf 1941737) (lf 10939531308)) (node (node (lf 85771370446980) (lf 1004423676739420234) (lf 85771370446980) (lf 85771370446980)) (node (lf 59929625469003) (lf 8117513259410799607882) (lf 59929625469003) (lf 59929625469003)) (lf 16846315739) (lf 95660598984728)) (node (node (lf 10477894764999764770828) (lf 882782497342259212) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9224371956933029609626) (lf 3162411) (lf 954848888547278876)) (node (node (lf 11342766217) (lf 111060607123476) (lf 11342766217) (lf 11342766217)) (lf 7315693637) (lf 3342691) (lf 116553870278700))) (node (node (node (lf 10000343173) (lf 1099000913752653832) (lf 10000343173) (lf 10000343173)) (node (lf 16980074653) (lf 909834881834975280) (lf 16980074653) (lf 16980074653)) (lf 68727597867093) (lf 1116999922186387510)) (node (node (lf 12013707411) (lf 6124985639985762959368) (lf 12013707411) (lf 12013707411)) (lf 133605092925651) (lf 1139548161054703836) (lf 954858784151683096)) (node (node (lf 221199) (lf 7453367388276404027404) (lf 221199) (lf 221199)) (lf 53332555702301) (lf 3522871) (lf 92364211585064)) (node (node (lf 24741897609229) (lf 891806189405683748) (lf 24741897609229) (lf 24741897609229)) (lf 16040911015) (lf 3219847) (lf 116554675683372))) (node (node (node (lf 13356032135) (lf 1062972117538930708) (lf 13356032135) (lf 13356032135)) (node (lf 97926681115941660810297348) (lf 1062970465587003440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023543) (lf 13087014988)) (node (node (lf 116558702747780) (lf 91268592222216) (lf 116558702747780) (lf 116558702747780)) (lf 64327135043605) (lf 3187075) (lf 138546787188760)) (node (node (lf 417827) (lf 134149814779916) (lf 417827) (lf 417827)) (lf 794719) (lf 3244363) (lf 92365419773992)) (node (node (lf 130853629149326) (lf 909824986230177828) (lf 130853629149326) (lf 130853629149326)) (lf 16712016041) (lf 13086867480) (lf 837765193303277614))) (node (node (node (lf 5033517067) (lf 122609640030256) (lf 5033517067) (lf 5033517067)) (node (lf 57729259987013) (lf 8707773037675025088580) (lf 57729259987013) (lf 57729259987013)) (lf 70926621122665) (lf 756690501989793816)) (node (node (lf 1269787) (lf 127552476479496) (lf 1269787) (lf 1269787)) (lf 12618104422856248672278) (lf 3277083) (lf 85767007600668)) (node (node (lf 6715398561535624495238) (lf 801722100888240148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1876163) (lf 3359063) (lf 837769590141796396)) (node (node (lf 169332575600660) (lf 13556596772) (lf 169332575600660) (lf 169332575600660)) (lf 68726792429645) (lf 783718705078321192) (lf 100062001217590))))) (node (node (node (node (node (lf 1106053) (lf 116553870311496) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503480342) (lf 15570108452) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16980484325) (lf 95668450738220)) (node (node (lf 11476787339) (lf 14966734898) (lf 11476787339) (lf 11476787339)) (node (lf 1663051) (lf 129755526299716) (lf 1663051) (lf 1663051)) (lf 16712130805) (lf 85766739034136)) (node (node (lf 10537361555) (lf 666609713080860684) (lf 10537361555) (lf 10537361555)) (lf 1108007568553951382) (lf 3522845) (lf 1116978477548273692)) (node (node (lf 1384489) (lf 7231925398996240449556) (lf 1384489) (lf 1384489)) (lf 1990891) (lf 3391835) (lf 963870381587218476))) (node (node (node (lf 872488965) (lf 1135024762163740748) (lf 872488965) (lf 872488965)) (node (lf 11585104751532957909018) (lf 990885382684278826) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16577896691) (lf 138551552344108)) (node (node (lf 1433743) (lf 1099000918718709842) (lf 1433743) (lf 1433743)) (node (lf 59928551661581) (lf 134153975529546) (lf 59928551661581) (lf 59928551661581)) (lf 9298289549712696230074) (lf 5234851864)) (node (node (lf 10478164982626875768844) (lf 1062926485121433612) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 68725987057755) (lf 3359023) (lf 1134992876326453276)) (node (node (lf 1400875) (lf 129752305074196) (lf 1400875) (lf 1400875)) (lf 16443613413) (lf 3244397) (lf 138546787188780))) (node (node (node (lf 2617319431) (lf 1004410478438940684) (lf 2617319431) (lf 2617319431)) (node (lf 516143) (lf 13288128560) (lf 516143) (lf 516143)) (lf 139104664576213) (lf 1135014320964337722)) (node (node (lf 1220629) (lf 9002677715489687502856) (lf 1220629) (lf 1220629)) (lf 8929206032956583854226) (lf 115457138689183988937637950) (lf 100062001020952)) (node (node (lf 1826971) (lf 108861046964236) (lf 1826971) (lf 1826971)) (lf 68725718491165) (lf 3350935) (lf 1116985074618040360)) (node (node (lf 59926672416781) (lf 97859890708516) (lf 59926672416781) (lf 59926672416781)) (lf 1908841) (lf 3359103) (lf 1135024762163740716))) (node (node (node (lf 9740205152082650513412) (lf 122609103093796) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1026937276495052932) (lf 108863597101106) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712130803) (lf 136352529055822)) (node (node (lf 12282159251) (lf 8707628889501600137224) (lf 12282159251) (lf 12282159251)) (lf 134704470319253) (lf 3293443) (lf 6443089944)) (node (node (lf 3020201989) (lf 801722100888141844) (lf 3020201989) (lf 3020201989)) (lf 1827031) (lf 3408207) (lf 1134999473396219944)) (node (node (lf 3959873587) (lf 909834881834975268) (lf 3959873587) (lf 3959873587)) (lf 7181262891) (lf 783715955829489692) (lf 1135002771931070510)))) (node (node (node (node (lf 1597573) (lf 1117009263874179144) (lf 1597573) (lf 1597573)) (node (lf 16577388711) (lf 1062977062656868388) (lf 16577388711) (lf 16577388711)) (lf 1958123) (lf 4832198691)) (node (node (lf 1155085) (lf 1004418178778546244) (lf 1155085) (lf 1155085)) (node (lf 128657491845314) (lf 9003074065242245660740) (lf 128657491845314) (lf 128657491845314)) (lf 8389615707) (lf 1134992876326060056)) (node (node (lf 12550627475) (lf 7305577262904345001996) (lf 12550627475) (lf 12550627475)) (lf 51133398278219) (lf 3178789) (lf 819740898920677404)) (node (node (lf 26940786663433) (lf 107762072190996) (lf 26940786663433) (lf 26940786663433)) (lf 1990819) (lf 3440993) (lf 1135007169977434156))) (node (node (node (lf 1409392645) (lf 136347495694412) (lf 1409392645) (lf 1409392645)) (node (lf 16845856947) (lf 8117369126630537445418) (lf 16845856947) (lf 16845856947)) (lf 16577880275) (lf 963865988708352046)) (node (node (lf 1155209) (lf 16376389748) (lf 1155209) (lf 1155209)) (node (lf 12322920488879339913230) (lf 120960372670546) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 14020102025499227553884) (lf 6442811416)) (node (node (lf 14832345237) (lf 8560054939110678544396) (lf 14832345237) (lf 14832345237)) (lf 68725718605901) (lf 3309873) (lf 963856088607408156)) (node (node (lf 837765199679471754) (lf 765703198936973348) (lf 837765199679471754) (lf 837765199679471754)) (lf 7047274567) (lf 3375481) (lf 119852807847980))) (node (node (node (lf 10134560903) (lf 1062972117002059788) (lf 10134560903) (lf 10134560903)) (node (lf 680003) (lf 990902974870536240) (lf 680003) (lf 680003)) (lf 139104664461525) (lf 119859854393416)) (node (node (lf 5704458261) (lf 801715503818375176) (lf 5704458261) (lf 5704458261)) (lf 51132995624981) (lf 2023647) (lf 981886979388424216)) (node (node (lf 122056126677134) (lf 8117477196528920117260) (lf 122056126677134) (lf 122056126677134)) (lf 139103053717661) (lf 3227973) (lf 9297978760649094119464)) (node (node (lf 26941189349415) (lf 393252) (lf 26941189349415) (lf 26941189349415)) (lf 108807751456828358694338600) (lf 107212852920344) (lf 136347495694380))) (node (node (node (lf 11342520455) (lf 134155384815652) (lf 11342520455) (lf 11342520455)) (node (lf 56630151028807) (lf 120958225186866) (lf 56630151028807) (lf 56630151028807)) (lf 16577880279) (lf 1135023667417153620)) (node (node (lf 14429905047) (lf 97865662087176) (lf 14429905047) (lf 14429905047)) (lf 134704470204565) (lf 3178765) (lf 138546787385368)) (node (node (lf 30239724216359) (lf 9932406804) (lf 30239724216359) (lf 30239724216359)) (lf 12987084341976450695200) (lf 3162451) (lf 837765192095219756)) (node (node (lf 1089973376418857106) (lf 1062957271447273508) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15906726059) (lf 107212853477404) (lf 100060658991158)))) (node (node (node (node (lf 1597575) (lf 1135043453861691464) (lf 1597575) (lf 1597575)) (node (lf 1499305) (lf 11140464678) (lf 1499305) (lf 1499305)) (lf 16040911023) (lf 10939383852)) (node (node (lf 81000834017453136196747268) (lf 14966898758) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 51132458688581) (lf 127556637229126) (lf 51132458688581) (lf 51132458688581)) (lf 16980599019) (lf 92364077334552)) (node (node (lf 8043618171440365453450) (lf 747674506507878412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 9224371956933029675210) (lf 3326245) (lf 85768350007324)) (node (node (lf 57727649128485) (lf 108861583835156) (lf 57727649128485) (lf 57727649128485)) (lf 7852597349) (lf 3539297) (lf 1116994970222805036))) (node (node (node (lf 4630683653) (lf 1004410478170505224) (lf 4630683653) (lf 4630683653)) (node (lf 1126002723126591642) (lf 11945787440) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16309182643) (lf 107214598111286)) (node (node (lf 5570453523) (lf 6272523563778688778248) (lf 5570453523) (lf 5570453523)) (node (lf 102158438002440724053245970) (lf 134155988795496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980549869) (lf 95662343831576)) (node (node (lf 270359) (lf 909804095509233676) (lf 270359) (lf 270359)) (lf 68725987057749) (lf 3408183) (lf 837761893560320040)) (node (node (lf 26941055131685) (lf 11140382756) (lf 26941055131685) (lf 26941055131685)) (lf 15638257863) (lf 3473785) (lf 6443089964))) (node (node (node (lf 13355835527) (lf 1004413777510744084) (lf 13355835527) (lf 13355835527)) (node (lf 1728707) (lf 15838576688) (lf 1728707) (lf 1728707)) (lf 1117027414004498644) (lf 116561319460940)) (node (node (lf 116558702747794) (lf 1044909887320260616) (lf 116558702747794) (lf 116558702747794)) (lf 64327672045637) (lf 8658067553) (lf 116553870278680)) (node (node (lf 303139) (lf 120955675049996) (lf 303139) (lf 303139)) (lf 138553297944732) (lf 3162439) (lf 954855485617012776)) (node (node (lf 131403384971431) (lf 134148203610148) (lf 131403384971431) (lf 131403384971431)) (lf 15638257833) (lf 107214866432024) (lf 819750794793762862))) (node (node (node (lf 2885787659) (lf 1062972119015325738) (lf 2885787659) (lf 2885787659)) (node (lf 117661100425350) (lf 108864805060676) (lf 117661100425350) (lf 117661100425350)) (lf 16577650871) (lf 1135026965952036954)) (node (node (lf 1261021641035644936) (lf 111059801817096) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9003002017000365523092) (lf 3408153) (lf 783712100156801052)) (node (node (lf 96218610196615) (lf 6567806583544469602324) (lf 96218610196615) (lf 96218610196615)) (lf 1892581) (lf 3342675) (lf 95663954444332)) (node (node (lf 7852154901) (lf 1044943972181000228) (lf 7852154901) (lf 7852154901)) (lf 16846250155) (lf 92369915838504) (lf 1135007169977581622)))) (node (node (node (node (lf 1335443) (lf 116554675683404) (lf 1335443) (lf 1335443)) (node (lf 1531963) (lf 9003056034351061729318) (lf 1531963) (lf 1531963)) (lf 15973843176) (lf 13087014956)) (node (node (lf 1171471) (lf 1062972121162809418) (lf 1171471) (lf 1171471)) (node (lf 51132458688525) (lf 8707809069770579001418) (lf 51132458688525) (lf 51132458688525)) (lf 16846315707) (lf 100059182366744)) (node (node (lf 85837127537679366701088780) (lf 891789696731217932) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9224371956382669815962) (lf 3309867) (lf 963856087936237596)) (node (node (lf 15637749927) (lf 9002920916466635718676) (lf 15637749927) (lf 15637749927)) (lf 7315693605) (lf 3178857) (lf 117653516124204))) (node (node (node (lf 13221568645) (lf 1004384090159480844) (lf 13221568645) (lf 13221568645)) (node (lf 2072733) (lf 13153894448) (lf 2072733) (lf 2072733)) (lf 8389599349) (lf 107214866546746)) (node (node (lf 14161191059) (lf 6272559592575707807752) (lf 14161191059) (lf 14161191059)) (lf 133605361361107) (lf 1056891) (lf 981880382318559256)) (node (node (lf 188431) (lf 107761535320076) (lf 188431) (lf 188431)) (lf 68725987057693) (lf 3359035) (lf 954855485616783400)) (node (node (lf 59926403964965) (lf 11408850980) (lf 59926403964965) (lf 59926403964965)) (lf 16577781959) (lf 3375485) (lf 1117009263874179116))) (node (node (node (lf 1122313) (lf 1099000914557960212) (lf 1122313) (lf 1122313)) (node (lf 97926681115943859833552900) (lf 1098999263142838320) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8121147479) (lf 136352529055820)) (node (node (lf 1237015) (lf 8560036922513145774088) (lf 1237015) (lf 1237015)) (lf 12544308438262509764628) (lf 3219847) (lf 119852807847960)) (node (node (lf 1368227) (lf 8707854071681992327180) (lf 1368227) (lf 1368227)) (lf 778331) (lf 3260747) (lf 1116985074618269736)) (node (node (lf 130853629116558) (lf 11945787428) (lf 130853629116558) (lf 130853629116558)) (lf 1117020816129425576) (lf 119859854393368) (lf 95662612480046))) (node (node (node (lf 9597722763) (lf 1826864) (lf 9597722763) (lf 9597722763)) (node (lf 40136939708425) (lf 9002920942854914785348) (lf 40136939708425) (lf 40136939708425)) (lf 1693423836756623476) (lf 85764859985944)) (node (node (lf 3959660571) (lf 129751499767816) (lf 3959660571) (lf 3959660571)) (lf 12618104422856248573974) (lf 3375389) (lf 85767141818396)) (node (node (lf 8486322024707362447522) (lf 882786895388868628) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1876131) (lf 3424599) (lf 100060390408236)) (node (node (lf 1499191) (lf 990902974870536228) (lf 1499191) (lf 1499191)) (lf 68726792233005) (lf 92369916067880) (lf 981884780768084022))))))
set_option maxRecDepth 524288 in
private def p15406 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24da58fc46f09a52c761448a4f881a0ab2218c43109a528f652782a5053e28f2527ca410536293a58dc0ff092208a258cc3ef03612c5e0d48228962b15fc17f4b1386e22c3407c441583b2077c20a81b4962303fc0918aeb892e16341b54ae78a2e1552189c49305120c4a56bc0a1055d2b1e252831e95170c7c18e82bb06b1253e1bd81ec8b9b161427f45c5892e142a283c5070b89172e02881808b57135c19d83ff0b5517261dc81808b8f043418e45c3814e07722e0c0a7161512fe25f8af08b7b03fc09145bb8246140457845b5892e13da2d6c3a504c116ae57884af0b53166c2c645098a421422027c0e301e90136026804f029d10de26b833f15e1076e20981da818b031421b81ee82fb057c0be411f82a6047a1b6c4d906d916761508a8a8b2b0a9c5754589805a253a2b6c24915cd0d7e1af8ad687eb09541fa454987362b1a139c24b04e5081e122820682e705640b9417182b205c20e8c24703a108261228208840709141014201848a0802112c2430449074e12381d284bf092412f42b7849e0ada189c35f06250ab61b182ac8a7b152429e452b8a9214aa282c5950a09151e2ca856c8a2f151c28b44f38a8e13ca002c589000913c62c484f08aeb16242ba456b8b5615aa2acc5ab0ab115ee2da857a8a6716d4299457f8b6a15fa2cdc5c30b81161e2e185868af3170c2bc45638b86158a2a0c5c30a8114c62e185308a1b172428644e78b92139a2c2c5c90b0915f62e4857c8acb17242b2453f8b9214fa29ac5c90a6904162d481048abb16b42ae452d8b7a14b21bac5bb06e9136e2dd84da8adf16ec2b744c78b9a131a2ccc5cb098d14362e384c686eb16641ba45098b3a0dd227ec59b06e90506286814089cf14240a0410589fa0412002c4e70009138e271800489b7136c0024aff8b9214fc0fb82268447090c11142278486089a114c24304510bf61b082fc85ff0d8417f42af86c60aba146c24d05190ae612782b895e30d741b6436986ba0da21b5c35d06d5099e128826695d3057c578402984a200a256dc3e715d1021612a808495b310dc56d4ad384862b4a56ac25515b1099612882649173094445c4a2b86ca2b521a6c34d145506be0b081ae836705840d941b182c206c218bc365062d098e128826284d30944134426184a20982148c25505210a3e12a828e8307057c0c1417f82be05fa0c2c15f030906d60b081b483d3058c0f441ed82c607b2164c25705910b1612b82c486170d9c185430986ce0c22183c367060d07c60b181f083d7058c0f541ef82c607ba13dc25304f509e6129827884eb094c13a427784a609da149c25505250a5612a8294858f095c163430586ce0c1218fc365063d0c6e1b2831a86330d9418c431d86ca0c72560c25315fd0b0e12b82c2928305844a04abd86ce2af2021c0431581156e0af855a8ae701142b94b0f81ea2c362c784f98b6a13e20bec17d03060ef40ee4b0b88260772584c4370429142e2858140960f00dc12e45838b2a160a29cc5b50a712c1602a814e9607104c20f4b01880a101c1c84aff80ba0f0c13d425d84920972540ca8105aa0b444c74a8193420b745404afd814e037257dc4d906722a340a985978b2e0484283c5490a0d0dc61ae837084cf00fc1334af987720f7a57bc411081e0e42559c58f0b6716d42d94a8d86ba054c19c836c92a70a641538952935726ac54682d315652bd612b825105e914862a3852095e7280c16689e895e301440c142c386ca0d9c1614aef87820ef42694aed8b4613b62c484ec92bf057c1dc817e92a30dd40b984e90b3925061fc808b03690f3e26a843f095906ae1cc83ce80ef056c03b81aa927b24f4542828114ed24f6141827f152d240e481893d12820a644af493d920624f414b8942929f0a0c1cc825c927b0a74481c951129e0a8c49e48e191c223b40c8890295170a7c14d8a8a95d700cc5734ae982b601f40d54ae7873a097a2a9c5890aa52b961d384b708a52b8e1bc837b094d2b8628e850e95bf12542694add8912134a56dc0c505910816122820489d713ac2a64085810a0a42293c36701d2008c083814e86df1724293411f86ba0dbc08f85018b1a125e2e18500892b125c24a83908303057c0c04ad9810a0a4a1fac3f505260a3c00d849d07212b5e080831295ab127415f831a8b2716542c94ad38926040c1134265808a0992568c0a701612b3e033851109d716f42754acd8082034a24dc49b09a52b2e2be85c909e92b260cc816a8b4f153c270c4e10b4e1002563c197036e05aa562c231029d2b0e2d685a6957b11dc07783069173010c13244fb89f616542dc40dd8826077a06bc0dd0016035a2d0c5a1038a070c45c45a1916a071c46c40bb84aa02ea2adc3b9033e083402c81828a3702e4069440387c60a7420140bb87f2022c14940b9817602e40a744e989d2146a2abc5bb0ab5137626e85568ae7094455e451d8b761472272c4e50ae5137e26f85a095830e9455fc25104c92af61d582ef04d114662dd851881d303a4076802281cf03ac073802294571264086831a88b701bc038802288ab116c1bd8454925324c449481c9145524c60e281c3036e24c255dca09139e071c49148f584fa0a0c47a416b82ae05aa01ac05500b2053a014c04304d1009e0148035004e00ac4834035805222ec01888b2805300a401780351169) (q (ReplayFast.packedGroup 6 0xb34146889f06ca207440f8327096e2082146c5771132227444682cd054a0a343d5421f867220a2019c03310b501e6187842480ef137c1e54033915222ac16582ef05ce01e443a889b07ce00cc447830f057215842af852109ca10944408395043e01dc0de886480670f9c14f83990066097c2a585550aae145c15c88690a9221f21cac42d017a07ba03cc2e705de0b2c46088ad112222a412485950a9e2b0c2aa84f30a96155c153803311560e5403c889a851b0724433407980f20f8c15c828d08060724434440380f2100a460c3a7096e056245fc4b906a115b655984828aa32c3c578400385320f8c2b884e50aba154414680030ad922f61b2813106a50b8e171857685cb0ddc5bb40bf85ca02fa05bc365011602da1aac4b906a922ee2d9848291670d9c1b28574908b0ca436f46ef8dde10fc376482786ce0d944118327104d19560a683a915ce22e405845998926166456945a786ce22ac41d82830502224444b827704ea001c1bb8abe8b4b07cc42240bf86ce0d9405f457788560b0a05fc0bf058915d612b8ad88a7b0d9428fc3ed051d147602982768a2b1ed43d883270f5d144e26b84b0873b0f8c1ce85a68a1328f449a44e9867611fc5598af086db0d7419b843d06da1006559847e87cb0ee447842fb88c214f215cc079053e2dfa15bc3b704f1082e10581e883e30ac419081f0849f126418b41f1862e0c3c14f881c82bb0c3c40e415987de10220abc3ed052502de1fc8294816b13840b5409586f60de41c98377004a002c0048007049e0ac45c580b502b202544898907122a055c21080b70a1e14740ae829312220f8c1ba83af121e09ec0fa890d056e242456d8abd043e07c215bc37b001608ac55e81f082bb071448540b783320dec1c981f502d624340df80b71211025604a89a6816f08ac0f7409586f60de41c98377012a25bc0cc81c902d6144426f851315860a4c0ae88e9016d05761f182a1080102de158899504f62af40f6409586f20e4c1bb80950a1e02dc0cc8b80816f02dc149896c816f0a84403828104f225aa04ac37906ee093c2b7809512ea259c210815d016e109415b830d05f60a5413d896d12d601e402484da812b0e4c1bc81c9033205ac28a84f1131615bc2128095061a0a544ce4159849e231445d88c7116610840ab837b072607d446081ed03de082c10f822b117a22fc1d883e50a12238a05ac00b0012001c46d80b503f2235205ac37b0726056405a81f9141207dc1bc82b905420a4c4ee42b986ee201c140827913b502d61bb81f909d2061c0c980b511e226ea05ac421016a0dec1bc839306ee253c0f781930aee093c48d851f0aea0adc15c82fb061a09ec14a86548aef0a0440382a10526082c4da44e986ee0e4c0fc8421016a0dec1bc824f03da07bc27485770b4a0adc15c82fb061a09ec14a865511d30ebc14083cc8cab087c4fc89f3041608ac15089b3137a19541d881c116f113a60ff852109d223a448dc20b043e26ec471822b135d238e1f281c100ed0566210824f02b2238a478c20b030523a61d88b3a82b307e40f681ef124e07fc105822b122e24640ac83b10326011c1f2895091c707dc0fc891a91b7257455c837b072600940058b8911b607240f988f1171a07bc471821f0456063457088e897130e4c0128a0b039206640b5851509e22e2404ac079054202525c4c79d05022a9c5c48a9a971b082c0f64b8b934a2adc0fc8a0695c30f940b58ae100ed2d5623b8b5497130de41bb827900220a4a5c3c01901392e160c4816a884b02dc21282b88b4f169c12f4b83897610225c0c1c902d52dfe187828c8807025c199840296fb019c576caed07992dee1d783cc89d700b412e84eb00cd2de61f3850915b52dde1c0840881ab04bc06a4b7589f603d25b9c3ed15a901a6024806896e30e1c2294269801609a22c1c58305fd138627085128a57014c13d407d80fa0f9c14644c78a56131a5b7c083035d2db61d5848c84e70a041d7804904e506ae13e83af03552b9e01f8abe8a1b090c248850c886b2b9c0b54431886a10c25b5c491095d2da61d588b896cf2acc2424a4f8142293a5b2c4cd083d2d8e0aa8b6181ea13e42c783708b53135c2d44b5f88ca03941034b5d847210525adc0e308be0bf22a1c5390a8516662a0859896b30c9c4154b5782a6040419485ba8a0b054c2824abb95762d5c0e481c512712d5e52b81c312b52d56077830a96a7055407c4b5188be11fa5a7c0e101c61e1a5a6c0e1168d2aa6481859d14f60a9c5544b4b892216aa552caa512b60a6c543468f8d1e0cec19f86888d1f1b9419e868e969319f40488690968f1364589c15516252d16003801101392d0e581819f07bd2cb60728b2c9683020c59fc3ef0365141607f8493065208a42828122967b0e9c2294b3b808e05ca59cc3f703692cde064815102412cd624784ae8b2315ac2c84ad383ce2b4a599c33702aa16a21b0c0e506c12cc60fd853109ed2cbe07783088b532bc42d484ac86c30d84121846503ce14f6102853d098d0bde16482f68633095c12a8318965b11941024b158026034a2dac5b50239151658a85688a0b14142a24b2b89f20502594c4df0a992c9e01e804d00452c962d48af0964700fc1314b21877e09ea084c57d0b160dc2083c1070212008a49dc5870acd24de1b88b0d01f524d649d8935052e) (ReplayFast.packedGroup 6 0x130448445458a8a0aba2b5c26d05fe270c2c081390ad60aba4e1c0e305fe2b2c07c49bb9416070c4ae49b784d613aa17fc0e305fd047e09d811e936b038426f45bd82a616f24b8c0c90b690bfe136845f05fd24de1648970859f0b3c49b45b582a216d407a45bb82a60cf42dd499184b60d0c065899091fb24f447e49b385060a044f249af8192049205cc0b901e126b606480ff134f2cac07a40c38186053a497c7a30436085c35187a511c61dfa495c02b07ce0a040248ace89f703e427d847e916f22dc4958281125d2666064845a8ab3156424248a38b66228a4cac547055d263627a84c10a6a081a4c4c9a503e629c24bac44d091923fe47f8a8704fe2a62093c8e906390096012816a824b049409a8126826f13642bb40fb81f604dc07b496d887e2d9c1b8496b81a22bea4b3c0ff15f5258609d812092a30cec39d494f83ce28c2280c53909bd116e19f84370a02049a087c10f08b5242e02c818283b3242c0ec493793f625ac0fb89da818b031410a493593de071c48e49218d2a032437a491b838e27e248bc9bb038e245a159c2b3021124662af8aba922b0a0448f4913822a08da3d5c7ab140227bc14b8a0c922301740c048c99192064446b489980b22262452c8a511a9243e50481bb137d21d648788750376270414089bc83b3270c0dc8926815302a40ec490f91b224360dd88ca9217071c0dd891891fb23f447a88f2921315f441c48e9822a043412041ef845a07ba471c15508c2038426c83710b1e231e27c85390b66231a46dc49106c1231e26f80f503ee11fa462c93d11f907f6067844103f9230626a843f08fd22fe275821c917b002400880729173281c0c889b68ab7156c0a748b189b2229e0aa8370914b063c4db48a3887e121244ec00710f92266106818290ff017413c487d810204a404e4875941e21d446c45b791aa27a413f89f48ab315642db4877846206d243ac28113f1208e26c882290a713440f681eb045a03040a74843825e035a41ec1531045076604181d8907309b417f4249819e09220a4c149016120be3e0843f0f7d208e2b683708e03033c380448388c2120a3d5c7ab13d60a744f347ab85320a8c4ff472f80a60ada396cab306e11c9639289e705422472392c2a7053224820a2c14501611c7e5478aad053625822d3c05304f116562d7847e8b1309345bc457782aa24da1b6c4d506d90e7614c839c8a9b135c59942678652099a017c399005d14f60508b1c8627040c18943e780560f9a10fc343043d10de0a98436849309242c4434d86ca0d3214ac315052913ae23b8b2e86970e94573431b86960c6a26fc461040901fe041807f03b910b65788591055d0c6e15d810d063510ae1dd8278879b13341b380ed06120bbe02b814e85c702940a742cf859e07d40f98998859f26240fc8a6885930b2453a81f913190b260fa81f313590b1621881ee83f7079c0fd429188220612138c0830369099e08081228497054c090412382a6048a099c4d916a1042626c815502122d6a04bc1f903ee218a017c27d160d009e1ca824b028e0d941e3802705c6099c42688a1006600bc063828d026622a408d8269058a226c05b82910a7a21d403a88ad02b6070415480970e421c6c13884ee858b0c3c14f872085870d9c1b2833d0652208a134c36706ca1c7c39683250e5d099e5b48027878e009c275403786ce0d9421582c8804f224401383950aaa0e6401b825d0a9a137c1d883cd10d6065c43f4029885a114a013c0270052224416e88ae805300a416582ee8053009c1698890804f0e5401482cb06f60b0c1d582cf117a2c8c013402980520b2c133402985960e541b383650aee00a401382690589009e013883905aa0a3441e4027818e009c435828107620e6c0cc80cf15da01a2167c2cf11620b5445142cf85b60b3c4534577859616542bb88a905b622ba2cac8a9059e22822b9c19d15d115861c3837b0811157e04181b289d7216c019884d0083010409584ea8a3b0d9c28e415d859a0a5c0ae4557875222e2275c4eb0139155613e88908a9f210c05b88488a4322cc43e4517913e0c3c45244f385c215da1d8c3b1075e0e52275c01901a5100e0e481bd10ed00ce019853d0805139609780bd01a511f6018839b0386065c0b5440389a2107a019c403115a00cc42d8365025e12ec1ab44259652097203bc0770a99100e26883fb083d05c61d88047032605c21f3c39b15910d56097836505da0d52196c3ef03690ad60e38852851b0d9417488be817f12e422c40338066216a027c725065220ba019c03311520a3444d804f017e133c246829f06ca2284187882a809f22a4019828d11360a7c05f88ab06ce0d94457847d11420c3c15a832d10460dc41b2832d0b1e13e402786de865b055436f42b586ca20a2138c2b504e2136a146c891006622a44558399051a22bc19683e71076064c02385a709d50f9e01e886b03ea221c45980bd05e20362196c32d11550f2e43f81c310d50cb61ca8871065a20ec1e5819b10fd0f2e024827d073213aa1cac36710e22b0444b432d807a067415cc05100e50a3616b88ae83e307d444340338066216c2b988a9051a132c15c81f105dd087e1b2832d043d0bbe2bb88a083e30b340f842b9853e15dc2658365111e0c3c0f88829066e20b425b88930f5e0724432428d8aee226444e888d054a))) (q (q (ReplayFast.packedGroup 6 0x1e42226c11f004a120c10d8219096207843b487670ed611343a744b18f821ed43e8878f089b0cd42264483804a047c1bb840b05be0f9c1d687c10f6a1f4c3e887bb066a055426c80a106d610b42c7826d0b661f1c27584830f1d0f9e3d38815102e07843b0821711c61fda08fc41b023d0cbe197890e823f0f9c2668975082600941f38419096211f41d6811e882b05540708414823f1f8c3f387e502aa08fc08f870a896313243f487eb02aa08fc11d844f0e1a1f7425e80c901fe0c844f5447d8eee1dcc3bd8155047e08ec37b876f08030cf406489ee87cf009420983e7075a1002226c0cf02aa03844ed44158192276a200c7e30fbe1f843f38155066a08fc11d836b0e161f6c2c68091092e16f21f3c7770ee61dec3ba8155047e08ec19a836b0dee1c043b7858d01fe092e24b824a840b028407283e683231504285412784721b4a079c43f1371009607980250952104c264821b042e064410286e70d821bb437086c70dde13541ff846108fe12a42dc85b10a8e166c527853d09620a1c09386e8840b0094079821b0322085c200833b07fe135c1b4858f0b1a16cc2cd8205075a1b6a200c4d706ba102c36286e308c210fc23f85b90b5e164c28684370d9a08e434443cd812226ba0c8c37906f6104c012841901e6086c10b83ad0321081621f89e2832310040c8881310121fcc26a83ff087e141c38b8239036207ac4a78800832305540b583ff0b56130c26b841502aa135c1b8858f0a7210fc3fa80e1040a07dc5b0416b9016238c3f740f381e60094209816b03c20eb435b416b81e600941d6869481e700940b5841b0832104c1bb821902fe0f340f0840100ca03cc3f483ff02ca238405789170322283a079c4a902aa0b8407087d501e608e438444018fc61f7c0aa85ab09221f6c11c85130e150f361d683cc87cf09b42328544879b1d743a981550b5612443a882390a261bd20b5c413004a05ac1d6c41b0832104c1bc837705be2aec2af80af072721d4197c1b7038a28ca0b5c16b0ebe07843f2416b865e07843f1816b0fbd0cbe3ae875302d710fc2744025804a05ac25484130436085c3bc86b10f9e1e3426b815501c2279c5b0823901921c1a110c1b3010e02c20b5c40b0726104c012816b08360ddc26682210d221a7435286b1043205fc34f816f091a0eac22686a904b62862184c0e105c108862058393082600940b5841b06ee133416f832f04422db410e42df8b4e09d413c800700ae0c241e64221883610641d6843b08160e4c209802502d60dec1bb832f043a05fc110844d00ca0f9c056885305be135c2bb88b9018e065c4c442df8f620b7c3de43e78b6e0ece0cb818911bd0cbe10c84eb0e8e1f3c3e2806501c60b82184c87d01610b8626b8b12850b12a428a832f06761f22110c40b0e661cf414280a113fe0882142c9510e8908863a2873f09ae05542bd842c82d71a8c3d187710c1e1e6c3d287990e720d7426b81550676091c050821915e210b43bf858f0b1603840b7853906de159427382070402074c15682210766118c2c44025850a061c0f1852d0a220f6c21f802507562adc505847d07ce25740578900804b12a423d828507b6061c0f1852d0a2210644978217087e0094200837702d60c24170819d10fe2312184c3770ab20b861bb840b099a0eb40d282e100be169c182856a82d7061c0f1852d0a220f6c1c98309140e05ac542430987b61064254847b030e078c2968511125e00941bc8377081613342ac81a500be02bc2d383090ad71eac27487b70ad61f0a3d5c7a90ad61eb2184c309060a037c15d8b47051e1ec43d5847d120515660ce887f11ea24f44794025830e11541d6839304c60094505440189aa1a94357869f067611842008368850b1064209840b083625b414284d50d221abc351833b0792228c1b4428589aa22fc1d68259087e13a43a287a300ca0f242ac83c9050922fe26a847b087613a43a287770f6e1e8c05080650ad60f243e18485117e16e4135899489d3135419d81550b52130c274496d89aa1cec3d887990d4a05541e4896c9147228c2c749b989aa105619d81550829239e0cb8a0a8af3066c0c78195137115360db88e685bf033c1a0825b01f60b7c2bc84f686db05541b6843d098615324ffc4cd12e915ee0aa84d706e2163c2bd80cf066e110c2bb827f05bd253e0d4894e93f7054406487d996ea11fa283c0910192141a241cb4d0502120a08fc091067a047a2ccc4610b311f5e26a843f0a0f0ffc1a381250a0e12c23eac7d50fb22d2c3eb49f989b20dc22cac50d0b29089629a822493e71efc3cb833913df03fc4f5c59706d50bee26a87b70f2a1e2c1b1849103ce038417d49e793ce1e5c3e987b30f1a12440f384d706760384578858f0b1614e4112c53f0402073c11249e791c61e3c3c0877d087e0cec24885a893b72c3c1b5411f8192136408f8b6082d700e40b5493181de08520ecc93103b124de248815509ae0cec2bb8371162616a42c5813b15fd03ce0648437067e163c2c684f9092e03cc09d824a8893112424645138192024422d4415964a144a093c321024d02a605484148e0303243804599848a16622dac0ff0b690b26164893713b628424f2c0e312e1278e25584c308fd277626c85bb812203fc2dd49db83ee07e44f149ab887e1f42484c441135516065a98b1309ea) (ReplayFast.packedGroup 6 0x65c11f823b0cfe1a840a980ff12d61aa4352833d15e2162c2b2853d149e1ab414383490579065e06586b30d5e1ac41d686a48197104c06587790f9e091c1ae81550f7202840cb878d01c2092c3e9823f04761c1c4d687968497032c3e781970f1a03840fe87bf09ae055420987790992102c07a870704721e5c0f3849106c208943e2858b06362bc419387ca83fb135c288419781961f3c01286230c422bdc0cb823f04761c1c0fe844702aa132420c84bd06422bac26041fd81921f3c0aa89f2832f032c10b87470f9e1f4c07a870704721e5c3d287b300ca24da07ac4d701920c4a065c41301961ddc12387b706c6028407a878b01c2065c11f823b0e0a1e540a880ff03ce14040a041978eee091c3e884d50f161184070840b13560bec11c89fb0e0903d601280cb0c3e187457b84130eee065c11d80f5088e132420c84bd06420b7a07ac0cb032e08fc38282170e8a1ef406b84410f7a009407a87a304c21ec41e78990832f032c4d587d1042e1d1420884130816106c3d187b10792019445f8a11120a06242e58a1e81eb106c22440cb81ea032a08ec60b0c122bda065c4d90992032c08e823f0472141a08ec8e30496142c37c40cb89b2102c065823f04720afa065c1550e022d84070878501961be207ac2170822103c0aa89f90b1a125c2c585650b1e13e401284d90826132420580f5023a08fc0cb81fd0ef61eec3a4826715ae1204135844d0f8d07f60aa89f90b1e16cc21f84e903fa04cc18d87ac84cf1894313839083fb0a14091419782aa27e42c785b30a66115413383e7078e065c224873e832f07f41b681970e91047610b815513f2162c2b284d90826102c26686f30dee1bfc24080a1055e1c0c1358b2e81eb104410b81550826032426080f501f60cf409d805f023a023c05880a5083606042bc873a89ff13540a984fe8a23055406783370aa1142e19e87808a0f05541b888e30b1e1e3c28385b3087e0c6c09987868a0f1e3c3be8789087e124419385a886270cfc28142bf82aa0c4c3e082bf0f1d0c4e1ae843f06da1e141898792857f038415f450587e6157a281c15115e2163c2c684f9092e258407a44ff867e10fc068c0d115e113060aa80c9024204ec4ed44bf8e9208fc37940cb82aa03240658339151a04ec2cb42bf88c20afa183c0ef16122d52182c00f003a027215fc0cf08821f6215ec2bf062d03b615e8307060a03b413c44b18ba2174c1c844858c42188c1c844838c3a187c1c842b1807601ca072c46501ca1324266857f0a720ac2240c45f01c605541b88b130b1e066c45d447f83ee277a065c15501962c3c546410981c604245a882d516c1113e4fb827f13d9113615e8b54887305840af81da85fb22e40cb844c85630bf459682b103ca10e2226c189143911264738ab687cf12142608480879f12e422a430b89ae0c2a1d6c33b024710fc26c812286bf09b40728582862711842ca430b86760da216fc3490615099e220882e83c3136441e412381a20da208fc8e9046d03462c7858d0b66166c23f84c3079d009601280d10832132422784bd06920c8408f8413081608ec09186e70d821b8437486d101420a24189893b0559048e012841909920344227823b097a0d3c1a4832106be047c209840b0246078416f821b042e0f9c13386eb0d162774367426786ba099c3468683075a1a12133c15304cd0f9e1ae86e30d8a1b3436f83ad89b2166216fc6970cfa1a4c34c8b4903521412091c6bb0d721a0435f86b50122040418985cd024503461af811f01a20eb436c40d1804a08ec11f835f023e104c16f81e1075a1b5c34386cb0d2a034407f821b15f61b6a16fc6bd0d021ad406880ff05bd00961af811f004a0eb436e435f823e009420984c90d661a74353840707ce113c35786a5097a0c841a4834f0d5a19fc29e828902a6159c2b285870b1612fc1af43e7823e009435983cd8d5208fc11d867f0d42034407f86af05bf054c19c89ea857702445ab426786d61634048849704cd021e04381b282d7205c220881082872464197411f899a106c224897502d6047c1bb837b082611240a1823f04761064264844f097a0d2416f81e106f20a3c19081b107ce0aec10b83ad0eb90aee0f583cd0e521c4438a82bb0e610f360a880c9079a140c27f84f90b0a03d407087fd0fda0c4c3ff43e782d6047c1bb8449028608fc11d84190992113c25e834905be0eb4404416b82aa047c1bb8449028608fc11d84190992113c25e834905be0784190836b0b1615941d6816b042e1d4c3aa853d0eb50b7e19082df06171edc3d887950f920bfe189893b0a790b7e190815506d6163c2c584f90afe1614185824b042e0b7c27582ff00ca03ec5a980c901c61c0a17fc73d0e8e0bfc3a0424b8496032438388e30df10c2e3cc87910f360c4c3d04143823e009422483e7075a050a15dc1a903ce0a2451641438992102c26687b50fa61f443dd84d902aa0dc42c7858b0afe159417f853d15ae293c3e387cd04d60a1c15d831f02860c2a224c41b099a11342248482849705544ed836b027603842c6824b0df1120e20d844d047e08ec1bb82df0906104c1bc823b03621064197416b82aa0dac2c6849702d612c41e68718896305541b5858d092e238c1e6870e8907035c3808483134a265c13e8281131e2c8c46144838f4a1e743d186fb12ce)) (q (ReplayFast.packedGroup 6 0x9c40488442826b1ac42098405096a1b8c13884d301222102093c5c115fa029c0ce819f01622c0c2028270824b05b422e820f0d92079c11185430405045637886ed022a049424886d3047210dc34641258826029c0ee81a70de21bb435884370d1a071c2df853f0ace04d41148126822b1bb4378858d0b36045434681250d62071e37884d7040e156425741258922049a08ac58d0b36162c29f858f0a72104c05381dd034e1bc437684d7067e2c6c36986b1040e2cd425786eb022a04940e3420787fe1b8a0e3c413014e077c0b684c3091e1bac1b2814f01be08240e341258de2104c05386b10dda0cfc2c681df09ae0494261848f0dd60d940a780df0b1e14e40b68207038f083436441258b36125c25784ad038e07dc09245678b561b8a2adc30101e1156619d86e2852b0be414a82f48aa307dc4eb4481896a12022a6c4b509a5105e05381db03ba053c20b890a8047176c2ec8022817302e40a7454787160dfc20445458a2229940f989928933126453b45418826134a29dcaf7083d081620682048a6b1c74410833f103d126654d82d115250db60c7836c8277079c2308491027616bc460413b8a6a14fc09d43ab8756098218fc499063d128608a8ac6893b127425083908a670e845c241d181420742236c46d09a50f0e22e84cd040e05b40ef40dd814e037402ec05d078514b61ec83d5072100d601a81848a530e241be84088a2314440fc81f5130d145649f894704fa2562227c159075223f2224c4491366113a1e1c3c304f1112646b88d104fa234a17ec2fd0891144e1198b388a2325a40fb89d88a170e041bc83de83d710c40f544438e4a249a0b5c16b088610fc40744338ab60372217c433085e134a283c3eb0811140e1d48abe88530ee40c144278852109c2694467833e2be2062c46908ce0e42036c477018901ae235848c800301b4000806a8a0323ac52a8283147d13de1df84d289bf23f42ff41d1881a293c26f81d0898f0d8c123840d098e0742205c40b147d13a6308861300450b5e16b8a4114be0b744c14045808a098a240c4c90982107a062c0ef09d62af424080c489bf151c29444c187ae0f6c24a44bf804e22aa258c28116f9120e52d8a4904fa2902183c477060d12061e1891087e30fc456a447d9506255c14d8aa288cb002c009807288b7003400a807288ab014c215444d8a12201a224c9cf14aa063450b433187522b9a16dc05108890b66198833d10690b5e16c898505ae25fa16cc2db05b22912189c31308910ece1de817e86370ecc18d4313862626fc0e08922889328cc4ad81bd1411111e0aa89da876715e41d988c8888b0ef40c0440f944a06fc52b440b94b20b744c043cf80162e1a1e6c8ed075b23340df88e486e30b441ce436f91d6285c1b6c18b139d0d865238a3f04fe23aa1afca4711d60a0452a431b91d6064e52a8193142d0206040809c862706fc49440478092011c50a4311923a09fc48f42fb9486292c13f88ec85bf291c51f827d14a90b3e4e98a29037e2982160c1d900490afe51081bf13910af64e581bf1445092e194881c8037003400d809c82bb294c51f8a4d02ba2942113c257001e094401080d305e50446088824a8267136439681328277137c09d822682e7240c554859d05520a9453e404b809605ca156c20d034908b6268822d160a0612032c4d900c90a4621f83e6822f0c5c08b41ef84fa0b3a089c4d1099a08540a781ef0187134406080c2821f044c087426b867a0324281424b863e0c741608358845b01641484201950623ec13f8a9483fb134407680871589079611681e880af015c13c41d38a9a23620cbc3f30365050e0a9845a8283009420784130832050a090c4d506762bc208fc15113310476064815109aa10fc0cb40d1887e136406840f792c606ec4b940ed87e606c2072c0910fad033e0e281b712f1032e0708461118d01964fc845f0ad90096065821b0822103c0658413004a1334072806504321edc3bb84830e8a1e8c3c580ed02de1f0c5af846506be14ea032c0e50d5e03940658413023a1e8c3de80650432132420587b70eee1e2c05080cf01c205bc07b84f509ee0dbc29a849703a608040d381e503ce1e5411c823704761c1407e87d102a20d14090411d8e8a0396208840f0196104c012840b099a047c072869d09621a9c35180ed04321aac102869e81cb032c10c80cb082600940fe811d01c209140aa835d0822103c20584cd049605bc17d879b04d6028422280ed0f3e03942b4858f02820ab41b580fd06420c4451587a084d7184c3088390849707f43b880650635047620884cd0efe1e0c08e806501da2d3c2c0878683fb104420584cd0bee17ec39c873504d6092c3a0411f8196104c264840b03fa1a7434886a70d5202841e682190d661a7c26b8337088605bc1b4858f0b16163429c836f0b36074c25681a70986124424782030d421ab40f2811e83fb104c20882bd02fe106c18981fd0af20c6c15f80e102de0b7a15fc155057e1e0218dc76d061211f20fec1550e6a033c07089db03fa0ce425f43138e7e1dd43ce878502de0bee03280e105bf2c4c4c68b52857f033c19a80fb161a0daa15ec21901950a1613683710b222b5a135c733040a1cf2133c19511b9092e0768af6832f038423087d88197104c01284c901961a742e885d30d621abc57b84d90d4e) (ReplayFast.packedGroup 6 0x7433a80fb0be20ca40fb8217082a18f20fbc003002e0df41c2800f07be01cc21a40fb847e05c2011c141083d00761a4824e800705c411f8227000605c40108017003a003c1a783490b9e178401185df09b20aec0cc400382e200840078003069e034c25c8af4800700b402f825104ae0bc4179843b0006031c59880fa82e305c40cc41bd92c625dc0fa897a835728bc0fa8a3482e305c400e838908ee06cc1be800f08120274189412182aa04820b8c38d06fa114c128825705ea04bc1784169881a0a120b3c25504ae110a06cc25304ae18e45aa8662817f017c01640b586fa00741c484770366102403c819880fb01dc4e74079865e103c4e7407780ee24b40e18a2480ef06dc0de8938805f051c2694003805e000c23d838d06fa12e4229402f800611ec0cc838d00420df400e838904a2003c12b845308ae0bcc069823d036a2b940958312800706641c6837d04a2094c001816702ca05a40f981f5005e01dc05a84b9131e265c0ff84530916269413e8425035501de010800f00ee26a2017c00303e600bc128825504ae263c179899d1342268c18782cd040100be0cc80030042003c12b80d3025601e401789550386294203cc00f0042034c095819904aa25340e18a4c805f003c01080d30332000c0958251005e24fc0e18a3e805f094412a81990006059c0b4800f0042034c095817101b20b2c12f854b0ade01e44ab81c314a5000e010800f000600bc50581f712de01de09780d2805f02fc12989f504a227a41c6837d016a12e44b784530916281c1148399075e01dc0174003817e095c501825513fa21ac12889e9071a00745028267052e01e4100857100060bc42ae8a0900fa2b944df8487167e144c2a040b585da02d2114c9f504fa281a100c669049e0c6419b866e833300b4057819883ff0e341be82cb08b2125a0ccc61506fa0e24128825502e22e0c025419584a2095414d8a8880972a940258a79054224fa0b8c47d03fe29e414f893e81ab036424b40bf80420944007825705962bcc11480db025e281205ac021001e0352025c299009500b60b88649005a02fc128825311fa107454380b5038a27a205ac25104aa00b453c825311fa107454383e3032a061c0b888f313d200ac1cf80b4832b094401688f3017e06640ca89e88333180c0b8c02d04a2095453c825306c223f420e88ff054224fc0b8820102620c12016c199005a0d8623b862d017e008400b837d003a0e2400784e903660cbc20484bb0476093c328864b0c7e0c9432742a586fa0e245c18aba84cf095412b89fd061e280a0ffc297054a25320ccc02d0c91012e153894c805b00b4129825111fa02fc2db819903fe0624133827f11ba012c28c850f0a66071420e88fe84cf07fc1298a1b04aa2a4412885b70742066447e80bf083a23fc0e283e30532138429941ff8332094412985b711fa02fc1be825504ae119c245841d11fe07140ff827f152212641ce41ff84aa095c47c88f706e22402016c25304a20e340ff802103da16dc01688ef04aa23dc0cc88fd017e0df40fa8267120100b6129827f071a07fc01081ed14ce0954548802d04a223f405f837d03ea2a6c133c48b08ae107416588ff038a0e720ccc02d0072235205fc9cf11d60944129836103320954526825714a20e341be826706da28dc0f98981042e18dc0f38437061e294c17680be86db0e34010821703d9099e12b8a5104a228fc0078a5905a207d40fc864d146e260427282f08333005c1be83850c02273c1b68199142e295457c88f1091628dc0fa8a58831322940c482668537257414d8aa6876b08fc1a8404b876a012a24bc25104ae123e5408a8913520b4c5584325864a0bfa18fc25504ae0c7a23bc477091e029c209849703bd123e053841303be003c15c848e892f0674247c30515a111de00e8389047206d42e04449841e060a122c0e1048a171459b44438bbe12842eb443784aa095c31f84a10c9d10d61c6837d071209441c28253090a181432981650891093e12a8257049d0cde19b8345067e19aa19bc5eb066e17ba1f4c25104ae2abc54182d115690c660868318877f0d04195867687570c9432b438386ee0e0c1ea853a874b12cc26942c7885e0b1a029c05302820efc1d283ab04390efe0a0872f083d0eae1df84770a550e9628e83ab074a0ddc2d343ab8a3a0ba21d2c54d081108263e787d10f2a04ec3c5405380a610ac28e872f041209e420f84d306f712d417240458a22011218ac4b708110ba61f483eb09a50b56050840d0859088e1d0822284e326a44b781f51315098e1f483ef0b8509861bc8b7084bb144c269422993d2280c169896e844700e421a825c84130efc235827a822304441ab4207814e077a101c3ef04e10776012841e838f11dc4984095947607cc4c240458a8a27c2005c2a714c60aa4005898b008a0bac537400b855229bc00582e913be07e4539400b812a002c1314095840e071c0ee805f018e0fec04785ad04c20eac131809514d9071e10182a10552071a103c20305420aa40e38a6d05aa0eac53941c794d6071c537420386f609820eecb2311dd071e18a82c682f706644954171852e0a745434135839e05c2093c4bf084d04961b38b1e822b1ac408a8413047e1a3457e85c10476069c4a086d301fe0494093869b043a05940bd8135083e2d0c1bc83a50dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x2400c80d30416025a032c2430142064458b404f844e05ec06c80270642132c1e3841d00ca12f4225804e826b211434440cb847e009c1b28135019608b40e78228845b086c116419b91360c3c45040cb804e13641b2824b042e08fc413819b08be0554065858f1161032e2d980cb11821fea125c24b004e0d9411f822884970d94013823f039e04d2116cb59106508a63b383270ec5087e05b80850625073e0b2886a82670554099417b804e0d940bd883110520ccc391417b82f61c9c193872083770ad442e419b8dca0c9c36f417b86520cfc416415b83e621aa09ac7af064e1ed204bc09710be21440fa8854812f025c44481f310dd0366013836501b204d419c824a826b1c84191871c8093009c1b2881910360ca438d402780920d94013828f113501261b28027051e0a7414b8049083a08a4021889280930a5c14f84d1083e22ac32a884710ca21e4057883703360ec41cd802b026a21cc5a080dd111601242584135805606dc2a4817b0a1e04d41ca402783760fb444d829f109a06ec32a8026826b146409a4027852e06ec20e88ab029a0fbc5858381070e0e2c0c983e110e621e40ad8297049a0ec41b38275111602bc41b82810336087c0e78027112a0e5c5bd859f06ea1084211888f1166220210fc7e306761f9a0ddc21f045206ec116889f052e224a116c2a3053a22320ddc37907160e1c02181ba845308a4427829f113d08a6154829d1091087e1b28085115a0aa442640d986ca0364395872306561cc206cc365043e036440f4227858609a2014c3a3091600a2016c23f047200b2100c5d10c42238c304416382c603244c2897d03ea2592016c625005a18220d9c05b05dd022e04583f9036507fe0b68aef077212fa0fecb45016107ee1e9837307a107de1dd84f68007000c1c141ef800612020dec003093906ee001853a820f000c083419980061302062c0030189043e001810e832b000c593419380062c020c7c00315bd05c6001852682cf000c24a40e78006039a074c00301d1054e0018390825b070c0e28942821315444e340fb8106144a06dc3f303f903661a182d881ab15e40c940bf877a08b2039c073047e151c0b08078816b122c22940738c3a00540b1815f00e6071c304816f017e02d2039c073016a00540b1815f0c1205bc05fc1e7142501ce03980b584721832039c23f002a0e3c1bf86250c36135c24882190ba21884229861702aa038c22f843f014213ec263818b13ad00b6310813b0c19005621c8607016a18a42ea80150c6601cc016862b03ce04ec4da86350a6e08fc29885e7019207ea00ac015043617f200ac0bf030e005205fc187043a02d6039802d0c560e3c0b1837f02be05840e3862f0432085c31985fd08be02d431a84530922135446085b10b3612ac3038165138a06ec4eb40b58c0e17540b1815f038e18bc10b85fd01c600b4315801f02c200340b2823f0bce034c064896312ca06e42da4073816a18d421f86330436181c00ac5fd02ca00b43158163002a057c00682190c52079c4d889c7031e01cc46740b5816a08fc2f340b58baa046421d8163003e058400680c901a606f405a860712ca06e400d8906816b05840b1843b037a07d430381b712f900b611c823b0c0e058400d85470625008613685650afa0abc2628838803b0ee40d08ae8802f000c24f84a30a59003e02281ef0591000e007821b0005003e00b800f00e600b2001c01d0006195c001838d00420df4007845701a9007605a800301b202fc05a80db003a000c1c6837d04a2095412b80fb08a204241a883590942191c21e8199154229fc4a982d3025a267a07dc0bf016a0074001838d06fa094412a845701f6110453f40fb816a02fc1be838d0006115c084825504ae054c55082dd133603ec4a582a709762a7a0a9c25104aa0b44169899f01f612ec0ca410984a2095412b8a7b153a0b4455540fb825a0c1205fc0b5000602fc06cc32103ee093c07d40bf81b6095412b80bf0942190c06c825704aa12841a6831f016a03f406d81ff0bd1036600e80db04ae095405f84a1016a000c1c6837d08a2191c21e8170817f036c05f85dd0512059a05fc01d02a613641b4858f0b6602d405f810905120acc06c410982aa007426c80b504a6095c31d8b55021219c20a9c6730512199205fc01d017e2d3207dc0fb0682054c2f941ff92d600720fbc335065619ca05ac003016a19bc06d823b0c8102d625480b4833309542948aac832b1c7c4a98a7f054225120b8c3e906b20654096849682a70c8418c83be81f703ec1a383430cdd03ee33083450cad036e05a80db04ae0d3418280db049e0a940cc40db803a036c33981990cb213642dd823f0bd9036e07d801d000613640a98171003a000c1c6802106fa09440078257047e0d4c22b80db121105c632b86190b7608fc2f5415386460eaa07dc0030cd611dc318865d06560bfc332401d81f619e4001866d0cbe0cd412a8257003a19d4250834d0c8a19ec26b830b0b1a166c5b580fb04ae007433a834d0cf6197c1c6837d07120e141ff8484803b03ec001830d076a199c32f8003003a19b207dc65f000619b407d83530cea199c00ec01d0ca503ee12a82570942191407d86790be2054c001866d0cbe0cd458840fb8be2197c0488198803b094412a832b0512096c53d4003800619e40b880030bc6) (ReplayFast.packedGroup 6 0x26c09480bd0156155c11c823f05ca151c0738029063623f434a875d0ea61d840e08750817b0124094809b007202640d2815f0156045407382ad02ee0b92048c2170069012601c816b0092107c048814901b60b02048c41f007214145a2814b088a10ac06a8393024a2484067404982d600e40a18145083202c405280a3167e055c04884bb096a08ec18e804f02b606cc0248033863600ca048c03904820b9405e8279063606b437a87530eba1d84048811f0d29050e0b580391682050c25d84b7096a101c202823b00362d141e784190aae056c027812f11fa03dc0d9831b0dea1d4c3a5875d0e9a1d4419e81e7035206ac4f04143807205ac0478b4505ca060418d855704f223f43b086f50eba24840a141b582b60dec13c41ad889e01220b5c02302d6051401c81a502be085c01a82e503de05b20b5c023168a00e40d2817d096a05ac084417d834a0b9410b818482f3070c48d4177896a21f40b6416b896a05aa0b6c097006905ae1078141009d052e0e981c5121904560558036809301240e181b9036a045414088ca826703dc0274127814e076c568817d0266001c0948080824b0f3c56640398072046a00ac413039a0054062804e822b247c0dc89bc807300e42e04049916e06dc0da8915116900e620981cd002a00e408a8b0307de101c25a84b7009e03dc11d823f029e0cb400c804901ad0456209841f07de00e4209841f0812085c1bb80e4822305ac4dd40e58ae62bf206bc27102ca11fc50540598596052c24740398826073400a81a502f205d40bb841f007207bc09240398826107c01c823904062b4201cc413083e0fbc034805b034a075401b816d0436049c0bb8175030e0724120804f035a016401c80d705f20a5417a81110ab5035e209841f00b600dc027805907de01a406f80c701720c04178832111fa035c38b88151012039440940d7888e045409186dc8073035c47e816b15122a6c5058901135200e455b4125847604940c941c9896a08cc12041c1892205542d5415b82b609e207bc47508e2054a067c0cf01ed04b60968934837f121c02741bd8a2a070c0ddca0713d209f44fa4125824a075402d832d006e006407841b5938206e4492407780ee248c0dc89be824f049c572405b84620224196405980b60162040c081028906ce1e0844881cf00dc07380348307060c08380e7006d01a61d48408807300e41cd8b7b0b4613b42a9824900d1066e0ce85ca817b06041e080bd05c9042604b8184812b02540844195837a0c5a04ac1f90129064615e8a4a831f274451381bf14b902de05b81ec802f005c027416584e207e40f98a7280b30c0c5904009809e0024215405580b2015401b403d807a014208dc413014e2bf40b28037023622640c6c41f06ee05ee1c08097096a10220b2c5c1082608c40448135065a06d458184890a15002600481b282b700240fb414f801207aa0a6c00905d1052e00482c6828f00241d241358012097205cc009017104ce0048416825f0024162411b801210ca081c009085d04060048426806b002401a40d9801211b2065c00905c502f6004849a816f002421840b580120652026c0090099025e0048aee810b002456e40658012063a028c0090a35013e00484d2806f00240a740338eaa1d4c3a5875d0ea20c943ad4029801206cc13c402780a206842e44009810a221c014885b017a0024454812f006e20ec4358843012e2b3416582eb109a224401980650196225c438804f0316009a01bc085001222a4014888710b602f40978048805300a445781f910d500a64358029115600dc05b80b511220a0c41d40b5816a224201bc037016e224201bc0291156096405a8555006d02d601484bf1156063405a80d9001222a427988a105a6009e01382228053002445484b9010a00a444340d9801222a41aa885a8197067c1f2408582b6021205bc009051a22a205ac009115212e41b2813106ad0216042885a812f001c58a4085801222a41aa886b03ea22ba032c367076e09ea027c83b04fe2242024c03d01a500de28e8896804f0f2c426400986ca0d9c01b8575009e009c00488290f6202d40428517012e0714290830f10f500de02480270012206c1b3882500ca00dc009880904ee09b444b4065809e0d94013800910521ec403280b5816a032c05b840310da070443040cb8a2e072404b406580ca0d9401380091052021404b80cb061e221409581f310b1032e441812b03e6215a05ac84f1082212c0df830f0a9d01960048027009e1ec41b280b5043e019205ac009004e1c8c06c804f0f620b9c01b83cf019602d442040cb823606ea05ac5a5107d01961b28027001220a439181010f62013c1b388250a2e025c0e489e50dc1013e013800900ca0e9c02780cb026602d41c38314816b196c05a81030ff104ce2658147047a056411b40b5874e132c0a584cf042a05b40ff84bf032602d2081c7b1100a079c431816515ca086c3b240cb80ca12dc0bd409790ce0c3c43440658092013e013800906ca147c41483670aea066a024c86b03e222ba004c321004e032c06c817b044e0d9409a80090e42032407184cb06ca012425e823b083a200c01980ff12e1012621d844b026620aa004c027019601240bd8365026a089c19486fd02aa038c268814d06b608ec38984930206013c20f84b700ca1c3458581df065a)) (q (ReplayFast.packedGroup 6 0x3400e4021830e046c00182fc803f1ec435287b506121e02001c15f02fe0ddc0bd8002803b061c50b89cf14b2062c0fa81f911d628dc4c088bd08ca079405a400d803e000400685d100e617940698162803313640aa8168802f00bc08580ec802b038c07c802109e9002634786ae800300240008547002a0024000802b0a8d002600e80010012101400b84b70075002600e8219002e000400c800905ca008c0148419023600cc0bf831b00d609d41af86f50d2a1d8407a875c8053008c00082e5003a086400b8019001208e420c811b006605fc18d802900d60d7c3b0874b0e9a1d543a8875d0eb2135c20688da8053015c01481290161008e000856105ca007410c80170032002407280230482106405780ad066222f423285a7006600f459f8157016e045c1ab82d70a12010403582f6808314d4241880680470004172801d0432039411c8b19015e008a019c3a7009206fa00ac001096a007420c80d9080e101400a80170032013c234846b018a05fc13a800d0636140c26f402b8002101425b801d002e006422d803a803b000400e83a90092010c20c800107522afc0068557009e03dc1f78022803b006408d801d0086005c000841900660c6c107820d0056013a019c00107f60064004803305ca011447e82790052001c02040458ea61d7434a875f01e61d82019c405080e12d402780f70a0217fa015c04906ee06040198007004621f408a401d815e000420c80ad003222f401583790086008c000801d167e144c01b8afd0426013a021c019043900ae000801908b60124027802b080a03dc10e402b82b2008a00bc41d000301dc10c807708f600640048abb015e005c581841f082214141f883b300b60b3c18d80790322011c14087530eba07ec2cf85a309ba13b4139800100ce038c01580cd088e275414e89cc802f01fc55d80af0032010c03b83d5001201f402c85c10836122c2448017025604a4098840b022a063c17c80c10fc21fc440688070eae01140b7829703a101fe55d80770836021203cc079085501f615b8079913a00a203bc07900ee2d9455d80190236020a03bcabb00f20064285811b0abd016e00483cc80b300240c882fb00b609fc1d64051880a101c0b38132809312d4283404190fa051200cc21b003100ee20380768073042444e816c8033012402c81a502be00e400c85c1001202ac020855708322dcc01d82e500a22d140be403b82be12ec25a8405080e00ec04b8153020606540ae405b80120afa02cc019083a01e2028c0990252026c0734049815e00e2020c01900f100ee0af84b7097612d42028407009e025c07b81930092040c17840398032008e004807c803300240d3802307f6016c00c808f168203ec0e58afd02ea148c29285390b2602bc0cf85570826029c08a80dd009e037c47e83c30d861fcc45887f48033008c00c8ad10292033a00cc02300de01c40d1819d15fa0fbc043808b167e00640198b1902c2002420c8331036a013c06780bd05be03c423784730602054c0c984a1074e08e4028835700b20bd422640238046104c57e819f083d008e10b8abb0a0a2dbc11c823b024a00ea005c933001628e200ec08910ed0026004841d1576002401180410072029c05f823b00fe02a410c80cb03ae007409340cb8b86021607d8084807310e405380990252026c01c8b5c817f01040048023168a0494120807f0916086421481db0456035a03fc14100fe029c0a0821d03be170c1078134814704a404d80cb0305020e041850502690106004841d0081005e1ea83d90036005c0328240808301e4011800901f6157c28280850a1500e61dc80550305008e0208009034602c405180a5028a085c01c821b028202fc1eb83db083a0adc13280db0626008c1c383f9026a00cc0d78479047608e4545835702e603544044041808200e206dc009028202fc0d18221062502fe56881a1040d00e601c8009083a2aea046c14f01b501361d1810108a500e610d8141042e013411f8239029e00e405f80d680730504004819f040e013411c8038809b050410b804d029e090404680db896e035a046c1410012067c1038b6f065d0136004841d0476002410d8141033e081c10b807900770f3c05b855f04c2035a011c0230b4100e65b78078804704b413f8179025a09fc18881c51291002601c80090076008c158887d009900e60048023117a00e404681d9032e107a067cb3f00b6028c01b408d8046002401c88bd019d01de062848c8047002405781410046036c20f40238046050c120821b02820024038806f007202b42818547036a043c01b81bd023e03a404683a700ee022c0198a8b009e0d5c18082f10221047e0a0811f0011050e01c807704722c62046c40902b20fb4046411f80de00e403b8033167e013c00c821101e100ce1fb80328183030405b4117894a244a076c14d094d036e01c823b163201da05fc101167902f602d8087006600dc108804e80932afc0d280070211004e2028407009e03dc04b816d0326061408180110026055c08b403585ca0fac20481a5006a08d44748ae2806708cc0d84009801202f455d4009817a01240948115026200e405f841f04721334264841101da0fc400485c711320e4c01940bf834a0ab405f841e81ab1fbc36a88e3101502f601c80bd0162028c067cb3f00ed02f602480390132) (ReplayFast.packedGroup 5 0x8c0aa8455002a1d0407783070225002e02f80030002085c39986910e921cec39e874509ae028420682e102aa0cec071842d136e1d02004c05f0002005c05780ad0032003c0128419001208fc11d801f005200ac3c587b100161e52015c02b0f1a1be4064813680572d343d9800b0f2d00a634f86a50d42002e0f3800a803f030c0f4401d8d461e943bf88e30f450026038806f00be000400e82410012007c01487cf0f161c1408e87d0803f037c07080370c12043a004c6b30d5e1ac40048122803b08e40168021020e00dc06f80290411003e056800f083e007401e823b0119007611f800f883e005c056805f00020cc42a382e50ac2169c59e801f007a0904087803701be0304007801c803f158459e82e50b4e151c19880ad015e01c4037805f0006000411c814f003d00a65a382e10fa5008634f86b30d6204ec350401f820e00dc06f801d02320b7c28a81bb03c600c40b2852f017213c40b880750125007635187a5168e1e8a00cc21b002f017c00180010d221cd4070873b0e8a05541708b530e9213e411f858f0de60cf41b54003830e005c00c80030826007422280a5047e07f2001c187003a007c00183b90042046c0c04021800e21f402a401f803a00640c3814500060ee408d80550301000e00e815f002e000c20f8051096a025a00ec021003302bc00f8187023600640cd8027031900660018017030e0074232823b025e046c45e800105fa071c1a5841d0a160a4c02587b30f621a943b987a90f3200643d64023883e101c0288331080a055c07b83c5028e014c28440178046005c20984110006061c20d802b063600a4222402b802e106c0118413030e02c405284450635008e00b801f8826061c16d841b05f9005e00f80170006061c08d802300420ee42e4802980222d12011c017030e046c00f80b1014a1724010c18906dd007e00b8187003e046c013401f830e005c00e834b00be0f1c0018001083a02bc45e84650a160a4c02587b30f321ec43d486a502aa270c41187ad08ba071c00f804e802f107c01180210006061c10782e50236005c0c040238636008600e8003030e000405788bd05fa0ae402e803f004200a42e583810526008a014c2fd0042061c15c803f00ba007405780030002170405d802380961ecc3cc83c909d6012c54b87a904da1eb2010c18705ca046c2e5401f845e04ba00ec219000500460af8011014a03ac05180b0802f029400880070ac20154058809d021a005a006c3b302fe0b9420f4003830e08740c380010236000c010848907b20f5420e841b009e0fd4006818900be02bc1a5845b0096059c00f400d8042122c0c3811b0006))) (q (q (ReplayFast.packedGroup 4 0x2400283dd078e2bf4000841b009a003c357878b0fa21f3c09d811d0f2a08e4382400f801e005c3e980f50e0e08e40a78014802f055445888230b1e11842d982910f1d00563c687790f661f4c3cb80e106760c2c0f38491088e162c11280c70129003e35986b1004213fc11c867e800b002457e800300021ccc3488247000a003c11f823b0de61cf439b8151019203fc1b180a1134e038c0368740801f00040018691078e1d240078747087e0f9c2dc85930e8a000c00081210e75003e10c80058002000c2fb821d09120f641ea841b00ca0012004c009001e085c00180010d221cec3a28219047e1d1c37984d904d5003e00482170006000434887490e761d140aa800b8676086406887468013002457e800b001e069400180010de60004001869102a21cd40708733048e032411d87370e7a03fc1b180a1134d003e11f800b80122bf40018001034a001639985f50bf21a4439a87490e8a1cf439d8739048e038426b835d02aa229c050840d040a0cec1708b630b1616343a082d500c2018c2b284e70ac609fc137853d149e03f40598743050e01ec145800509b6138c277800b023203fc54584a50e6d002e08280930a1a0aac23183fd09f9002657e80090016085c05680af00be2bf400180010e6617dc348873b0e7a1ce445e87450142) (ReplayFast.packedGroup 3 0x17400382e5006a024401c814480130014001819f033a0174131806911f9001e0ee835e8007001400183b902361724013895f000e015400880808007000400187450d22055439d8009047e08ec37984010e6d002608d800100061d140aa873b000a00340058748800b2bf400480050346003c10b823f07ba0f1c000841b002e027c09c813d027e02c4047801b0332013c22e80150d5e25c43824015904600544b88706802f08ec00c801708ba013c10081ee80331abc3bb878b0e0a1e543db824701c2054406480ff06c6269a00bc35d002a0554411878d0f661c1c3cb833d01fe091200ac6b103c219fa007c005042e)) (q (ReplayFast.packedGroup 1 0x2b441018b02800f08ec11f805d02be001c20c84bb0025002600080050006067c10b821b003a002c0048b028017000c10d8001000a067c0ce8217003a) (ReplayFast.packedGroup 0 0x50006067c0ce815f0002085c10d801d001207bc11d80070b82)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15406 : (runProg 6 (evenMask 217) (s15406,get4 s15406 0) p15406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h72 h76 h82 h86 h88 h90 h94 h96 h102 h104 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u72 Z792 72) 79) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u72 Z2066 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s15406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5668 u100 100) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1362 u28 28),(R Z7270 u82 82),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2776 u56 56),(R Z4216 u100 100)⟩,⟨⟨(R u65 Z225 65),Z6412,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1828,(R (R Z7754 u44 44) u108 108),Z1828,Z1828⟩,(R (R Z3095 u28 28) u44 44),(R Z4906 u76 76)⟩,⟨⟨(R u15 Z622 15),(R (R Z6877 u44 44) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2231,Z3452,(R Z5081 u86 86)⟩,⟨⟨Z966,(R (R (R Z7090 u44 44) u88 88) u108 108),Z966,Z966⟩,(R u113 Z2530 113),Z3721,(R (R Z5343 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5801 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1464,(R Z7401 u88 88),Z1464,Z1464⟩,(R u49 Z2920 49),(R Z4306 u86 86)⟩,⟨⟨(R u15 Z320 15),(R (R Z6656 u44 44) u108 108),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1934,Z7807,Z1934,Z1934⟩,(R u127 Z3164 127),(R (R Z4940 u76 76) u86 86)⟩,⟨⟨(R Z694 u30 30),(R Z6909 u82 82),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2348,Z3525,(R Z5160 u102 102)⟩,⟨⟨Z1006,(R (R Z7158 u44 44) u108 108),Z1006,Z1006⟩,(R u49 Z2551 49),Z3794,(R (R Z5377 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6036 u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z7527 u88 88),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,(R u26 Z2981 26),Z4488⟩,⟨⟨(R u65 Z446 65),Z6735,(R u65 Z446 65),(R u65 Z446 65)⟩,Z2116,(R u63 Z3233 63),(R (R Z4962 u76 76) u112 112)⟩,⟨⟨(R u15 Z741 15),Z6997,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2365,Z3591,(R Z5202 u86 86)⟩,⟨⟨Z1086,(R Z7199 u82 82),Z1086,Z1086⟩,(R u113 Z2635 113),Z3874,(R Z5402 u86 86)⟩⟩,⟨⟨⟨Z150,(R Z6176 u82 82),Z150,Z150⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7564 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u63 Z3025 63),(R Z4620 u102 102)⟩,⟨⟨(R u15 Z518 15),Z6777,(R u15 Z518 15),(R u15 Z518 15)⟩,Z2168,Z3322,(R (R (R Z5025 u76 76) u102 102) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7036,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u63 (R u15 Z2420 15) 63),Z3670,(R Z5276 u100 100)⟩,⟨⟨Z1183,(R Z7223 u82 82),Z1183,Z1183⟩,Z2700,(R (R Z4108 u76 76) u112 112),(R Z5466 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5757 u100 100) u102 102) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1367,(R (R (R Z7285 u44 44) u82 82) u108 108),Z1367,Z1367⟩,(R (R Z2804 u86 86) u102 102),(R Z4262 u86 86)⟩,⟨⟨(R u65 Z237 65),Z6448,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1873,(R (R Z7762 u44 44) u108 108),Z1873,Z1873⟩,(R u92 Z3106 92),(R (R Z4912 u76 76) u102 102)⟩,⟨⟨(R u79 Z646 79),Z6886,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2240 u108 108),Z3460,Z5089⟩,⟨⟨Z971,Z7098,Z971,Z971⟩,(R u113 Z2535 113),Z3756,(R Z5347 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5807 u102 102) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1471 u30 30),(R Z7408 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u113 Z2943 113),Z4318⟩,⟨⟨(R u79 Z340 79),(R (R Z6676 u44 44) u108 108),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1944,Z7813,Z1944,Z1944⟩,Z3177,(R (R Z4945 u76 76) u86 86)⟩,⟨⟨(R u94 Z705 94),(R Z6932 u88 88),(R u94 Z705 94),(R u94 Z705 94)⟩,Z2352,Z3542,(R (R Z5168 u103 103) u112 112)⟩,⟨⟨Z1025,(R (R Z7166 u44 44) u108 108),Z1025,Z1025⟩,(R u113 Z2573 113),Z3823,(R (R (R Z5382 u86 86) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6072,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7535 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3002,(R (R Z4556 u100 100) u102 102)⟩,⟨⟨(R u26 Z471 26),(R Z6748 u82 82),(R u26 Z471 26),(R u26 Z471 26)⟩,Z2135,(R u127 Z3254 127),(R Z4989 u76 76)⟩,⟨⟨(R u79 Z751 79),Z7007,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2380,Z3620,(R Z5207 u86 86)⟩,⟨⟨Z1095,(R (R Z7205 u82 82) u88 88),Z1095,Z1095⟩,Z2667,Z3881,(R (R Z5408 u86 86) u112 112)⟩⟩,⟨⟨⟨Z165,(R Z6212 u82 82),Z165,Z165⟩,⟨(R Z1763 u102 102),Z7604,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z3049 127),Z4656⟩,⟨⟨(R u79 Z551 79),Z6792,(R u79 Z551 79),(R u79 Z551 79)⟩,Z2179,Z3328,(R (R Z5047 u76 76) u112 112)⟩,⟨⟨(R u26 Z882 26),(R Z7043 u82 82),(R u26 Z882 26),(R u26 Z882 26)⟩,(R (R Z2475 u40 40) u44 44),Z3683,Z5297⟩,⟨⟨(R Z1282 u90 90),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2727 113),Z4144,(R (R Z5477 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5773 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1377 92),(R Z7291 u82 82),(R u92 Z1377 92),(R u92 Z1377 92)⟩,(R u127 (R u120 Z2837 120) 127),(R (R Z4274 u86 86) u100 100)⟩,⟨⟨Z267,(R (R Z6552 u44 44) u108 108),Z267,Z267⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z7771 u44 44) u108 108),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R u63 Z3128 63),(R (R Z4921 u76 76) u86 86)⟩,⟨⟨(R u79 Z657 79),Z6893,(R u79 Z657 79),(R u79 Z657 79)⟩,Z2304,Z3489,(R Z5123 u112 112)⟩,⟨⟨Z977,Z7133,Z977,Z977⟩,(R u113 Z2540 113),Z3761,(R (R Z5353 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5813 u102 102) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z1481 94),Z7421,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u113 Z2953 113),(R Z4356 u112 112)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z6700,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z2083,(R (R Z7836 u44 44) u108 108),Z2083,Z2083⟩,(R Z3203 u30 30),(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R u94 Z717 94),Z6944,(R u94 Z717 94),(R u94 Z717 94)⟩,Z2357,Z3564,(R Z5183 u112 112)⟩,⟨⟨(R Z1071 u86 86),(R Z7175 u82 82),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u49 Z2598 49),Z3859,(R (R (R Z5386 u86 86) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6104 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3012,(R (R Z4576 u100 100) u112 112)⟩,⟨⟨(R u26 Z478 26),(R Z6754 u82 82),(R u26 Z478 26),(R u26 Z478 26)⟩,Z2144,(R u127 Z3260 127),(R (R Z4998 u76 76) u112 112)⟩,⟨⟨(R u15 Z759 15),Z7014,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R Z2395 u102 102) u112 112),Z3637,(R Z5248 u100 100)⟩,⟨⟨Z1154,(R (R Z7211 u82 82) u88 88),Z1154,Z1154⟩,(R Z2672 u56 56),(R (R Z4058 u76 76) u86 86),(R (R Z5414 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z6276 u44 44) u108 108),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1783,(R (R Z7624 u44 44) u108 108),Z1783,Z1783⟩,(R u127 Z3057 127),Z4676⟩,⟨⟨(R Z562 u76 76),Z6817,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z2183 u108 108),Z3378,(R Z5056 u76 76)⟩,⟨⟨Z940,(R Z7050 u82 82),Z940,Z940⟩,(R (R Z2479 u40 40) u44 44),Z3701,(R (R Z5317 u86 86) u100 100)⟩,⟨⟨Z1287,(R Z7256 u82 82),Z1287,Z1287⟩,(R u113 Z2738 113),Z4184,(R Z5610 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5791 u102 102) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z7357 u44 44) u108 108),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,(R u120 (R u104 Z2888 104) 120),(R Z4288 u86 86)⟩,⟨⟨(R u72 Z275 72),Z6608,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1930,(R (R Z7789 u44 44) u108 108),Z1930,Z1930⟩,(R u127 Z3153 127),(R Z4932 u76 76)⟩,⟨⟨Z671,(R Z6902 u82 82),Z671,Z671⟩,Z2343,Z3498,(R Z5155 u100 100)⟩,⟨⟨Z986,Z7144,Z986,Z986⟩,(R u49 Z2544 49),Z3765,(R (R (R Z5373 u86 86) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z7499 u88 88),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,Z2961,(R Z4440 u103 103)⟩,⟨⟨(R u65 Z434 65),Z6729,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2108,(R (R Z7848 u44 44) u108 108),Z2108,Z2108⟩,(R u94 Z3222 94),(R (R Z4957 u76 76) u102 102)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2361,Z3575,(R (R Z5198 u86 86) u100 100)⟩,⟨⟨Z1079,(R Z7185 u82 82),Z1079,Z1079⟩,(R u113 Z2624 113),Z3863,(R (R Z5395 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6148,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1712,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1712,Z1712⟩,(R Z3016 u90 90),(R Z4604 u102 102)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6762 u82 82),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z2154,(R u63 Z3270 63),(R (R (R Z5017 u76 76) u100 100) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7028 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2400 u102 102) u112 112),Z3656,(R Z5271 u100 100)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z7217 u82 82),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u120 Z2684 120),(R (R Z4086 u76 76) u102 102),Z5442⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6364 u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7743 u44 44) u108 108),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3068,(R Z4716 u112 112)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z6869 u44 44) u108 108),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z2188 u108 108),Z3434,(R Z5075 u86 86)⟩,⟨⟨Z950,Z7080,Z950,Z950⟩,(R u113 Z2526 113),Z3708,(R Z5325 u86 86)⟩,⟨⟨(R u26 Z1308 26),(R Z7263 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2745 113),(R Z4191 u86 86),(R (R Z5621 u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5675 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z7278 u44 44) u82 82) u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2778,(R Z4220 u102 102)⟩,⟨⟨(R u65 Z226 65),Z6420,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1834,(R (R Z7759 u44 44) u108 108),Z1834,Z1834⟩,(R (R Z3096 u28 28) u44 44),(R Z4908 u76 76)⟩,⟨⟨(R u15 Z634 15),Z6881,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2235,Z3454,(R Z5082 u86 86)⟩,⟨⟨Z967,(R Z7091 u88 88),Z967,Z967⟩,(R u113 Z2531 113),Z3722,(R (R Z5344 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5802 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1468 u30 30),(R Z7402 u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u49 Z2921 49),(R Z4308 u86 86)⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z6660,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1941,(R (R Z7808 u44 44) u108 108),Z1941,Z1941⟩,(R u127 Z3165 127),(R (R (R Z4942 u76 76) u86 86) u100 100)⟩,⟨⟨(R Z695 u30 30),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2349,Z3530,(R (R Z5161 u102 102) u112 112)⟩,⟨⟨(R u92 Z1016 92),(R (R Z7163 u44 44) u108 108),(R u92 Z1016 92),(R u92 Z1016 92)⟩,(R u113 Z2569 113),Z3799,(R (R (R Z5378 u86 86) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7529 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u26 Z2984 26),(R Z4500 u112 112)⟩,⟨⟨(R u65 Z449 65),(R (R Z6743 u44 44) u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2130,(R u63 Z3237 63),(R (R Z4981 u76 76) u100 100)⟩,⟨⟨(R u79 Z747 79),Z6999,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2366,Z3593,(R Z5203 u86 86)⟩,⟨⟨Z1088,(R Z7200 u82 82),Z1088,Z1088⟩,(R u113 Z2636 113),Z3875,(R (R Z5404 u86 86) u112 112)⟩⟩,⟨⟨⟨Z156,(R Z6184 u82 82),Z156,Z156⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7592 u44 44) u108 108),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u63 Z3031 63),(R Z4628 u103 103)⟩,⟨⟨(R u15 Z519 15),Z6778,(R u15 Z519 15),(R u15 Z519 15)⟩,Z2170,Z3323,(R (R Z5027 u76 76) u102 102)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7038 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u63 (R u15 Z2421 15) 63),Z3672,(R Z5280 u102 102)⟩,⟨⟨(R (R (R Z1208 u8 8) u32 32) u56 56),(R Z7224 u82 82),(R (R (R Z1208 u8 8) u32 32) u56 56),(R (R (R Z1208 u8 8) u32 32) u56 56)⟩,(R u49 Z2706 49),(R Z4116 u76 76),(R (R Z5469 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5759 u100 100) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1369 92),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2806,(R Z4264 u86 86)⟩,⟨⟨(R u65 Z239 65),Z6536,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1874,Z7764,Z1874,Z1874⟩,(R u92 Z3112 92),(R Z4916 u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z6887 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2241,Z3462,(R Z5092 u100 100)⟩,⟨⟨Z973,(R (R Z7102 u44 44) u108 108),Z973,Z973⟩,(R u113 Z2536 113),Z3758,(R (R Z5348 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5809 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1478 94),(R Z7409 u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u113 Z2946 113),Z4322⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z6680 u44 44) u108 108),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R Z1950 u40 40),Z7814,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z3199 u30 30),(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R u94 Z714 94),Z6937,(R u94 Z714 94),(R u94 Z714 94)⟩,Z2353,Z3543,(R Z5174 u112 112)⟩,⟨⟨Z1048,Z7169,Z1048,Z1048⟩,(R u113 Z2575 113),Z3830,(R (R Z5383 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6080,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7537 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3003,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z472,(R Z6749 u82 82),Z472,Z472⟩,Z2136,(R u127 Z3255 127),(R (R Z4992 u76 76) u100 100)⟩,⟨⟨(R u79 Z753 79),Z7010,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2381,Z3632,(R Z5212 u100 100)⟩,⟨⟨(R Z1100 u30 30),(R (R Z7206 u82 82) u88 88),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z2668 u56 56),Z3882,(R Z5410 u86 86)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1765,(R (R Z7607 u44 44) u108 108),Z1765,Z1765⟩,(R u127 Z3050 127),(R Z4660 u112 112)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2180,Z3352,(R Z5049 u76 76)⟩,⟨⟨Z887,(R Z7044 u82 82),Z887,Z887⟩,(R (R Z2476 u40 40) u44 44),Z3684,(R Z5309 u112 112)⟩,⟨⟨(R Z1283 u90 90),(R Z7253 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2731 113),Z4164,(R Z5480 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5784 u100 100) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1387,(R Z7307 u88 88),Z1387,Z1387⟩,(R u127 (R u120 Z2841 120) 127),(R (R Z4276 u86 86) u100 100)⟩,⟨⟨(R Z268 u8 8),Z6564,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z7782 u44 44) u108 108),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u63 Z3140 63),(R Z4925 u76 76)⟩,⟨⟨(R u79 Z658 79),Z6899,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2319,Z3491,(R Z5129 u102 102)⟩,⟨⟨Z980,Z7136,Z980,Z980⟩,Z2541,Z3762,(R Z5356 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5816 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1482 94),(R (R Z7481 u44 44) u108 108),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u113 Z2955 113),Z4362⟩,⟨⟨(R u1 Z411 1),Z6713,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z2084,Z7839,Z2084,Z2084⟩,Z3211,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R Z719 u80 80),(R Z6946 u88 88),(R Z719 u80 80),(R Z719 u80 80)⟩,Z2358,Z3566,(R Z5193 u86 86)⟩,⟨⟨(R Z1072 u86 86),(R Z7179 u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u49 Z2608 49),Z3860,(R (R Z5388 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6116 u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3013 u90 90),(R Z4584 u100 100)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6755 u82 82),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z2145,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z5000 u76 76)⟩,⟨⟨(R u15 Z762 15),Z7015,(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R Z2396 u102 102) u112 112),Z3639,(R (R Z5268 u100 100) u102 102)⟩,⟨⟨Z1155,(R (R Z7212 u82 82) u88 88),Z1155,Z1155⟩,(R Z2673 u56 56),(R (R Z4060 u76 76) u86 86),(R Z5417 u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6312,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1789,(R (R Z7626 u44 44) u108 108),Z1789,Z1789⟩,(R u127 Z3061 127),(R Z4696 u112 112)⟩,⟨⟨(R Z587 u44 44),(R (R Z6843 u44 44) u108 108),(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z2184 u108 108),Z3380,(R Z5057 u86 86)⟩,⟨⟨Z941,(R Z7051 u82 82),Z941,Z941⟩,(R u49 Z2509 49),Z3703,(R (R Z5318 u86 86) u102 102)⟩,⟨⟨(R u26 Z1296 26),(R Z7257 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2739 113),Z4188,(R (R Z5613 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5792 u102 102) u103 103) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R (R Z7365 u44 44) u108 108),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,(R u120 (R u104 Z2891 104) 120),(R Z4290 u86 86)⟩,⟨⟨(R u72 Z284 72),(R (R Z6612 u44 44) u108 108),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1931,(R (R Z7790 u44 44) u108 108),Z1931,Z1931⟩,(R u127 Z3154 127),(R Z4935 u76 76)⟩,⟨⟨Z689,(R Z6904 u82 82),Z689,Z689⟩,Z2344,Z3506,(R (R Z5157 u102 102) u103 103)⟩,⟨⟨Z989,Z7146,Z989,Z989⟩,(R u49 Z2545 49),Z3773,(R (R (R Z5374 u86 86) u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6012 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z7500 u88 88),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,Z2965,Z4452⟩,⟨⟨(R u65 Z437 65),(R Z6731 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2110,(R u94 Z3223 94),(R (R Z4958 u76 76) u103 103)⟩,⟨⟨(R u15 Z731 15),(R Z6955 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2362,Z3578,(R (R Z5199 u86 86) u102 102)⟩,⟨⟨Z1080,(R Z7186 u82 82),Z1080,Z1080⟩,(R u113 Z2632 113),Z3866,(R (R Z5396 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6152 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1723,(R Z7561 u88 88),Z1723,Z1723⟩,(R Z3017 u90 90),(R (R Z4606 u102 102) u112 112)⟩,⟨⟨(R Z510 u90 90),(R Z6763 u82 82),(R Z510 u90 90),(R Z510 u90 90)⟩,Z2155,Z3317,(R (R Z5019 u76 76) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7029 u44 44) u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2401,Z3661,(R Z5272 u100 100)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z7218 u82 82),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u120 Z2686 120),(R (R Z4088 u76 76) u102 102),(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6372 u88 88),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1817 u103 103),Z7744,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3071,Z4732⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z6874 u44 44) u108 108),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z2189,Z3437,(R (R Z5078 u86 86) u100 100)⟩,⟨⟨Z961,Z7081,Z961,Z961⟩,(R u113 Z2527 113),Z3710,(R Z5326 u86 86)⟩,⟨⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z7264 u82 82),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,Z2753,(R Z4192 u86 86),(R Z5624 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5676 u102 102) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u120 Z2781 120),Z4248⟩,⟨⟨(R u65 Z227 65),Z6428,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z7760 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R (R Z3097 u28 28) u44 44),(R Z4909 u76 76)⟩,⟨⟨Z643,Z6882,Z643,Z643⟩,(R Z2236 u108 108),Z3456,(R (R Z5084 u86 86) u112 112)⟩,⟨⟨Z969,(R Z7094 u88 88),Z969,Z969⟩,(R u113 Z2532 113),Z3733,(R Z5345 u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z5803 u102 102) u112 112),Z35,Z35⟩,⟨(R Z1469 u30 30),(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u49 Z2932 49),(R Z4310 u86 86)⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z6668,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1942,(R (R Z7810 u44 44) u108 108),Z1942,Z1942⟩,(R u127 Z3166 127),(R (R (R Z4943 u76 76) u86 86) u102 102)⟩,⟨⟨(R Z696 u30 30),(R Z6914 u82 82),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2350,Z3533,(R Z5163 u102 102)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z7164 u44 44) u108 108),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u113 Z2570 113),Z3800,(R (R Z5380 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6052,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7530 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2994,Z4508⟩,⟨⟨(R u65 Z452 65),Z6746,(R u65 Z452 65),(R u65 Z452 65)⟩,Z2131,(R u63 Z3241 63),(R (R Z4982 u76 76) u102 102)⟩,⟨⟨(R u79 Z748 79),Z7000,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2367,Z3595,(R (R Z5204 u86 86) u112 112)⟩,⟨⟨Z1089,(R Z7201 u82 82),Z1089,Z1089⟩,Z2645,Z3879,(R Z5406 u86 86)⟩⟩,⟨⟨⟨Z161,(R Z6196 u82 82),Z161,Z161⟩,⟨(R (R Z1761 u100 100) u102 102),Z7596,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z3037 63),(R (R Z4636 u103 103) u112 112)⟩,⟨⟨(R u15 Z531 15),(R Z6779 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2171,Z3324,(R (R Z5028 u76 76) u102 102)⟩,⟨⟨(R u26 Z875 26),(R (R Z7039 u82 82) u88 88),(R u26 Z875 26),(R u26 Z875 26)⟩,(R u127 (R u79 Z2443 79) 127),Z3680,(R (R Z5281 u102 102) u112 112)⟩,⟨⟨Z1235,(R Z7248 u82 82),Z1235,Z1235⟩,(R u49 Z2707 49),(R Z4126 u86 86),(R Z5471 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5761 u100 100) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1375 92),(R Z7288 u82 82),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u63 Z2826 63),(R Z4266 u86 86)⟩,⟨⟨Z244,Z6540,Z244,Z244⟩,⟨Z1896,Z7765,Z1896,Z1896⟩,(R (R Z3118 u108 108) u128 128),(R Z4919 u76 76)⟩,⟨⟨(R u79 Z648 79),Z6888,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2295,Z3463,(R Z5093 u102 102)⟩,⟨⟨Z974,Z7104,Z974,Z974⟩,(R u113 Z2537 113),Z3759,(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5810 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1479 94),Z7415,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u113 Z2947 113),(R Z4332 u100 100)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z6684 u44 44) u108 108),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z2001 u40 40),Z7817,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3200 u30 30),(R (R Z4947 u76 76) u86 86)⟩,⟨⟨Z715,(R (R Z6941 u44 44) u108 108),Z715,Z715⟩,Z2355,Z3546,Z5178⟩,⟨⟨Z1063,Z7171,Z1063,Z1063⟩,(R Z2593 u82 82),Z3854,(R (R Z5384 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6084 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3005,(R Z4564 u100 100)⟩,⟨⟨(R u26 Z473 26),(R (R Z6750 u82 82) u88 88),(R u26 Z473 26),(R u26 Z473 26)⟩,Z2141,(R u127 Z3257 127),(R (R Z4993 u76 76) u102 102)⟩,⟨⟨(R u79 Z755 79),(R (R Z7011 u44 44) u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2384,Z3633,(R Z5237 u100 100)⟩,⟨⟨Z1129,(R (R Z7207 u82 82) u88 88),Z1129,Z1129⟩,(R Z2670 u56 56),Z3886,(R Z5411 u86 86)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6228 u82 82),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1770,(R (R Z7618 u44 44) u108 108),Z1770,Z1770⟩,(R u127 Z3051 127),Z4668⟩,⟨⟨(R u79 Z556 79),(R Z6804 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2181,Z3357,(R (R Z5052 u76 76) u112 112)⟩,⟨⟨Z917,(R Z7045 u82 82),Z917,Z917⟩,(R Z2477 u44 44),Z3686,(R Z5314 u86 86)⟩,⟨⟨(R Z1285 u90 90),(R Z7254 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2732 113),Z4172,(R Z5594 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5785 u100 100) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1393 u95 95),(R Z7311 u88 88),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u127 Z2847 127),(R (R Z4280 u86 86) u102 102)⟩,⟨⟨(R Z270 u8 8),Z6568,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1922 u102 102),(R (R Z7787 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3151 127),(R (R Z4927 u76 76) u100 100)⟩,⟨⟨(R u79 Z660 79),Z6900,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2326,Z3495,(R Z5134 u112 112)⟩,⟨⟨Z982,Z7137,Z982,Z982⟩,(R u49 Z2542 49),Z3763,(R (R Z5359 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5843 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1483 94),Z7485,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u113 Z2956 113),Z4366⟩,⟨⟨(R u1 Z415 1),(R Z6714 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2096,(R (R Z7845 u44 44) u108 108),Z2096,Z2096⟩,(R u94 Z3212 94),(R Z4954 u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z6949 u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2359,Z3572,(R Z5195 u86 86)⟩,⟨⟨(R Z1074 u86 86),(R Z7180 u82 82),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2610 49),Z3861,(R (R Z5389 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3014 u90 90),(R Z4593 u102 102)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z507 u76 76),(R Z507 u76 76)⟩,Z2146,(R u63 Z3265 63),(R (R (R Z5012 u76 76) u100 100) u102 102)⟩,⟨⟨(R u15 Z765 15),(R (R Z7022 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2397 u112 112),Z3641,(R (R Z5269 u100 100) u103 103)⟩,⟨⟨Z1167,(R (R Z7213 u82 82) u88 88),Z1167,Z1167⟩,(R u120 Z2678 120),(R Z4062 u76 76),Z5431⟩⟩,⟨⟨⟨Z194,(R (R Z6332 u44 44) u108 108),Z194,Z194⟩,⟨(R (R Z1812 u100 100) u103 103),Z7631,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u127 Z3062 127),Z4704⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z6851 u44 44) u108 108),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z2186 u108 108),Z3432,(R Z5063 u100 100)⟩,⟨⟨Z948,(R Z7052 u82 82),Z948,Z948⟩,(R u49 Z2524 49),Z3704,(R Z5320 u86 86)⟩,⟨⟨(R u26 Z1297 26),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u113 Z2743 113),(R Z4189 u86 86),(R Z5615 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5797 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),(R (R Z7389 u44 44) u108 108),(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,(R u120 (R u104 Z2897 104) 120),(R (R Z4298 u86 86) u112 112)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z6616,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1932,Z7804,Z1932,Z1932⟩,(R u127 Z3162 127),(R (R Z4937 u76 76) u86 86)⟩,⟨⟨(R Z692 u30 30),(R Z6907 u82 82),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2345,Z3517,(R Z5158 u102 102)⟩,⟨⟨(R u92 Z1004 92),(R (R Z7147 u44 44) u108 108),(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R u49 Z2547 49),Z3774,(R (R Z5375 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6028,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1536 94),(R Z7523 u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2977,Z4464⟩,⟨⟨(R u65 Z440 65),Z6732,(R u65 Z440 65),(R u65 Z440 65)⟩,Z2112,(R Z3224 u128 128),(R Z4959 u76 76)⟩,⟨⟨(R u15 Z732 15),Z6993,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2363,Z3579,(R (R Z5200 u86 86) u103 103)⟩,⟨⟨Z1082,(R Z7193 u82 82),Z1082,Z1082⟩,(R u113 Z2633 113),Z3868,(R (R Z5399 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6164,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1736,(R Z7562 u88 88),Z1736,Z1736⟩,Z3018,(R (R Z4608 u102 102) u112 112)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z6774 u44 44) u108 108),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,Z2156,Z3318,(R (R Z5020 u76 76) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7030 u44 44) u108 108),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u63 (R u15 Z2411 15) 63),Z3665,(R (R Z5273 u100 100) u112 112)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z7219 u82 82),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u120 Z2691 120),(R (R Z4092 u76 76) u103 103),(R Z5445 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6380 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1821,Z7746,Z1821,Z1821⟩,Z3082,(R Z4904 u76 76)⟩,⟨⟨Z618,(R (R Z6875 u44 44) u108 108),Z618,Z618⟩,(R Z2212 u44 44),Z3446,(R (R Z5079 u86 86) u102 102)⟩,⟨⟨Z964,(R Z7082 u88 88),Z964,Z964⟩,(R u113 Z2528 113),Z3716,(R Z5340 u86 86)⟩,⟨⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R Z7267 u44 44) u82 82) u108 108),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,Z2770,Z4194,(R (R Z5628 u103 103) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5754 u100 100) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z7284 u44 44) u82 82) u108 108),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u120 Z2790 120),(R Z4254 u86 86)⟩,⟨⟨(R u65 Z232 65),(R (R Z6432 u44 44) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1871,(R (R Z7761 u44 44) u108 108),Z1871,Z1871⟩,(R u92 Z3101 92),(R (R Z4911 u76 76) u100 100)⟩,⟨⟨(R u79 Z645 79),(R Z6884 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z2238 u108 108),Z3458,(R Z5086 u86 86)⟩,⟨⟨Z970,Z7097,Z970,Z970⟩,(R u113 Z2534 113),Z3735,(R Z5346 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5806 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1470 u30 30),(R Z7407 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2940 113),(R Z4312 u86 86)⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z6672,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1943,(R (R Z7811 u44 44) u108 108),Z1943,Z1943⟩,Z3175,(R (R (R Z4944 u76 76) u86 86) u103 103)⟩,⟨⟨(R Z697 u30 30),(R Z6915 u82 82),(R Z697 u30 30),(R Z697 u30 30)⟩,Z2351,Z3536,(R Z5164 u102 102)⟩,⟨⟨Z1023,(R (R Z7165 u44 44) u108 108),Z1023,Z1023⟩,(R u113 Z2572 113),Z3813,(R (R Z5381 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6064,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2997,Z4512⟩,⟨⟨Z459,Z6747,Z459,Z459⟩,Z2134,(R u63 Z3247 63),(R (R Z4987 u76 76) u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R Z7004 u44 44) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2368,Z3613,(R Z5206 u86 86)⟩,⟨⟨Z1092,(R (R Z7202 u82 82) u88 88),Z1092,Z1092⟩,Z2647,Z3880,(R Z5407 u86 86)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6204 u82 82),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1762 u100 100),(R (R Z7600 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u127 Z3045 127),(R Z4644 u103 103)⟩,⟨⟨(R u79 Z550 79),Z6791,(R u79 Z550 79),(R u79 Z550 79)⟩,Z2172,Z3325,(R (R (R Z5032 u76 76) u103 103) u112 112)⟩,⟨⟨(R u26 Z881 26),(R Z7040 u82 82),(R u26 Z881 26),(R u26 Z881 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3682,(R Z5284 u102 102)⟩,⟨⟨(R u26 Z1236 26),(R Z7249 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u49 Z2719 49),Z4130,(R Z5472 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5772 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1376 92),(R Z7290 u82 82),(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R u127 (R u120 Z2834 120) 127),(R (R Z4273 u86 86) u100 100)⟩,⟨⟨Z247,Z6548,Z247,Z247⟩,⟨(R (R Z1918 u102 102) u103 103),Z7768,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,(R u63 Z3127 63),(R Z4920 u76 76)⟩,⟨⟨(R u79 Z656 79),Z6892,(R u79 Z656 79),(R u79 Z656 79)⟩,Z2300,Z3488,(R Z5117 u100 100)⟩,⟨⟨Z976,(R (R Z7132 u44 44) u108 108),Z976,Z976⟩,(R u113 Z2538 113),Z3760,(R Z5351 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5812 u102 102) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1480 94),Z7419,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u113 Z2952 113),Z4346⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z6688 u44 44) u108 108),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z2002 u40 40),(R (R Z7833 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z3201 u30 30),(R (R (R Z4948 u76 76) u86 86) u112 112)⟩,⟨⟨(R u94 Z716 94),Z6943,(R u94 Z716 94),(R u94 Z716 94)⟩,Z2356,Z3550,(R Z5179 u112 112)⟩,⟨⟨(R Z1070 u86 86),(R Z7173 u82 82),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u49 Z2597 49),Z3858,(R (R Z5385 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6096,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7542 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3008,(R Z4572 u100 100)⟩,⟨⟨(R u26 Z475 26),(R Z6751 u82 82),(R u26 Z475 26),(R u26 Z475 26)⟩,Z2143,(R u127 Z3258 127),(R Z4997 u76 76)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z7012,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,Z2393,Z3635,Z5246⟩,⟨⟨Z1130,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z1130,Z1130⟩,Z2671,(R Z4052 u76 76),(R (R Z5413 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z6232 u82 82),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1771,(R (R Z7623 u44 44) u108 108),Z1771,Z1771⟩,(R u127 Z3056 127),Z4672⟩,⟨⟨(R u79 Z557 79),(R (R Z6813 u44 44) u108 108),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2182,Z3372,(R (R Z5053 u76 76) u112 112)⟩,⟨⟨Z922,(R (R (R Z7048 u44 44) u82 82) u108 108),Z922,Z922⟩,(R Z2478 u40 40),Z3697,(R Z5315 u86 86)⟩,⟨⟨(R Z1286 u90 90),(R Z7255 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2733 113),(R Z4176 u112 112),(R (R Z5608 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5788 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,(R u127 Z2850 127),(R (R Z4282 u86 86) u103 103)⟩,⟨⟨Z272,(R (R Z6584 u44 44) u108 108),Z272,Z272⟩,⟨Z1929,(R (R Z7788 u44 44) u108 108),Z1929,Z1929⟩,(R u127 Z3152 127),(R (R Z4928 u76 76) u102 102)⟩,⟨⟨Z669,(R Z6901 u82 82),Z669,Z669⟩,Z2342,Z3496,(R (R Z5153 u100 100) u112 112)⟩,⟨⟨Z983,(R (R Z7140 u44 44) u108 108),Z983,Z983⟩,(R u49 Z2543 49),Z3764,(R Z5361 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5992,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1499 u95 95),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2958 113),(R Z4432 u100 100)⟩,⟨⟨(R u1 Z426 1),Z6716,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2107,(R (R Z7847 u44 44) u108 108),Z2107,Z2107⟩,(R u94 Z3221 94),(R (R Z4956 u76 76) u100 100)⟩,⟨⟨(R u15 Z727 15),(R Z6951 u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2360,Z3574,(R Z5196 u86 86)⟩,⟨⟨Z1077,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1077,Z1077⟩,(R u113 Z2623 113),Z3862,(R (R (R Z5393 u86 86) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6140,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3015 u90 90),(R Z4596 u102 102)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6761 u82 82),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,Z2153,(R u63 Z3267 63),(R (R Z5014 u76 76) u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7027 u44 44) u108 108),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R Z2398 u102 102) u112 112),Z3642,(R Z5270 u100 100)⟩,⟨⟨Z1168,(R (R Z7214 u82 82) u88 88),Z1168,Z1168⟩,(R u120 Z2680 120),(R Z4076 u76 76),(R Z5434 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6344,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7736 u44 44) u108 108),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u127 Z3063 127),Z4708⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z6858 u44 44) u108 108),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z2187,Z3433,(R Z5073 u86 86)⟩,⟨⟨Z949,Z7069,Z949,Z949⟩,(R u113 Z2525 113),Z3706,(R (R Z5323 u86 86) u112 112)⟩,⟨⟨(R u26 Z1298 26),(R Z7262 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2744 113),(R Z4190 u86 86),(R Z5616 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5798 u102 102) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1447,Z7396,Z1447,Z1447⟩,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R Z4300 u86 86) u112 112)⟩,⟨⟨Z300,Z6624,Z300,Z300⟩,⟨Z1933,Z7806,Z1933,Z1933⟩,(R u127 Z3163 127),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z693,(R Z6908 u82 82),Z693,Z693⟩,Z2347,Z3524,(R Z5159 u102 102)⟩,⟨⟨(R u92 Z1005 92),Z7151,(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R u49 Z2548 49),Z3793,(R (R Z5376 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6032,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R u26 Z2978 26),(R Z4476 u100 100)⟩,⟨⟨(R u65 Z441 65),Z6733,(R u65 Z441 65),(R u65 Z441 65)⟩,Z2115,(R u63 Z3232 63),(R Z4961 u76 76)⟩,⟨⟨(R u15 Z735 15),(R (R Z6996 u44 44) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2364,Z3589,(R Z5201 u86 86)⟩,⟨⟨Z1083,(R (R (R Z7197 u44 44) u82 82) u108 108),Z1083,Z1083⟩,(R u113 Z2634 113),Z3873,(R Z5401 u86 86)⟩⟩,⟨⟨⟨Z141,Z6168,Z141,Z141⟩,⟨Z1737,(R Z7563 u88 88),Z1737,Z1737⟩,(R u63 Z3024 63),(R Z4616 u102 102)⟩,⟨⟨Z512,Z6776,Z512,Z512⟩,(R Z2162 u44 44),Z3320,(R (R Z5024 u76 76) u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7032,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u63 (R u15 Z2417 15) 63),Z3666,(R Z5275 u100 100)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R Z2697 u100 100),(R Z4104 u76 76),(R (R Z5464 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1822,Z7747,Z1822,Z1822⟩,(R (R Z3094 u28 28) u44 44),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R u15 Z621 15),(R (R Z6876 u44 44) u108 108),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2214 u44 44),Z3451,(R (R Z5080 u86 86) u103 103)⟩,⟨⟨Z965,(R Z7085 u88 88),Z965,Z965⟩,(R u113 Z2529 113),Z3719,(R (R Z5342 u86 86) u100 100)⟩,⟨⟨Z1341,(R Z7268 u82 82),Z1341,Z1341⟩,Z2773,(R Z4214 u100 100),(R Z5643 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15406 ok15406)
