import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s29983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 97867675353126) (lf 57349)) (node (lf 96218610196615) (lf 138551552344148) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081278475) (lf 963864884700430380) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 1004410481391730744) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 138551552344080) (lf 115462277578826) (lf 1138699)) (node (lf 846771849111306380) (lf 5637734416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192721) (lf 138546787221568) (lf 62128917192721) (lf 62128917192721)) (node (lf 2039929) (lf 6567788562548890320904) (lf 2039929) (lf 2039929))) (node (node (lf 5704425491) (lf 981891932693938220) (lf 8117477227315245695044) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 85768350007324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 1004392885984198664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 114358605185036) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 1135009371618508858) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429847708) (lf 1116985074618269736) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564517) (lf 1004418176631062564) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 8560117993903508357140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3424633) (lf 9002857875967457067046) (lf 1335443)) (node (lf 57727112241161) (lf 136352529055840) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 100062001102902) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194345) (lf 1004423675799896124) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957921293) (lf 981874339434151964) (lf 9002839868166017318962) (lf 24740957921293)) (node (lf 3959873587) (lf 138546787287056) (lf 3959873587) (lf 3959873587)) (node (lf 1089990970954113218) (lf 136347495530568) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114409) (lf 120955406614536) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429905047) (lf 927848737299611694) (lf 9003002008747719229510) (lf 14429905047)) (node (lf 16711622825) (lf 8043744272225569259548) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 860268902083624972) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 7748515293456293724172) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 136350381572160) (lf 270351) (lf 270351)) (node (lf 565315) (lf 1134999473396285480) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 8560280123490093989908) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 13086752803) (lf 114361155321906) (lf 13221568645)) (node (lf 1044936279962468516) (lf 92363272028176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912858300615) (lf 102260219052090) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 1004417079669555274) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 107213658587176) (lf 8117450199120411656248) (lf 1171471)) (node (lf 7852236851) (lf 6420241642551826022428) (lf 7852236851) (lf 7852236851)) (node (lf 12544308438262509764628) (lf 981897974504865868) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980598971) (lf 7674728314962298044424) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302433935496) (lf 878304194132918326) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010609527555859234970) (lf 8043555127638289121320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 1099000914021089292) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 8560027921910960783380) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 136350381572168) (lf 1564815) (lf 1564815)) (node (lf 13222035588) (lf 837764094328520748) (lf 13222035588) (lf 13222035588)) (node (lf 136904835915945) (lf 14966816828) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342667) (lf 114360215797796) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 13086818320) (lf 115461338054716) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 1116987273641295888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523155985) (lf 9298239979323086733370) (lf 44535523155985) (lf 44535523155985)) (node (lf 16913441010) (lf 6789032397843495747592) (lf 16913441010) (lf 16913441010))) (node (node (lf 10035389081661512712200) (lf 1135014319756378152) (lf 7674728343549600366652) (lf 10035389081661512712200)) (node (lf 30239992635415) (lf 837755296893321244) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1117024657037197388) (lf 1794139) (lf 1794139)) (node (lf 16980599005) (lf 7748299120674179547148) (lf 16980599005) (lf 16980599005))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575901) (lf 837761894768394280) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 1004423673115541524) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 120956211920916) (lf 3326229) (lf 3326229))) (node (node (lf 1400995) (lf 138551552344140) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 94563637723180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 860290894866645042) (lf 16846250187) (lf 16846250187)) (node (lf 3473751) (lf 7674692301558441803812) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 114360350015526) (lf 1106053)) (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 9150666019036560490540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 1004418177973239864) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 819744752848519196) (lf 115462680232016) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 138546787188752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16107839694) (lf 138546787287104) (lf 16107839694) (lf 16107839694)) (node (lf 13872528070710259515496) (lf 8560036922513145774088) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537312389) (lf 1116987276527599660) (lf 9002947964452679057476) (lf 10537312389)) (node (lf 3825655849) (lf 927827290380402716) (lf 3825655849) (lf 3825655849)) (node (lf 53332555817045) (lf 860285394489851912) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 134149814779916) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 13086851136) (lf 103914386137229) (lf 103914386137229)) (node (lf 516155) (lf 981877083783921704) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1099000915631702052) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 8560136008302017871892) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3187075) (lf 9002956955159259398182) (lf 872488965)) (node (lf 57728185999369) (lf 1135039058432458864) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140365) (lf 100061195862070) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248952529) (lf 1004413780731969604) (lf 17248952529) (lf 17248952529))) (node (node (lf 81000834017446539126980612) (lf 1080953531236483100) (lf 9002893911361545863218) (lf 81000834017446539126980612)) (node (lf 133603213598867) (lf 136347495694352) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 119852807913544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956185273) (lf 7231952413996934955016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416376969) (lf 963877534318641198) (lf 9002956974950468698186) (lf 12416376969)) (node (lf 33539064487963) (lf 1080949679992864796) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718556749) (lf 14966423564) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034785) (lf 8117477196528920117260) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 10939367496) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 1080956277062631464) (lf 1614019) (lf 1614019)) (node (lf 66527500754985) (lf 860285396771553322) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 6789149506826970382372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 107213658325008) (lf 107764488110136) (lf 11074183301)) (node (lf 1044936279962452104) (lf 92364614205456) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 113813078204559) (lf 1116994970222854202) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 1099000918181838922) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 92364614205475) (lf 7748524324844804292664) (lf 11745222795)) (node (lf 4094107685) (lf 774704902646890524) (lf 4094107685) (lf 4094107685)) (node (lf 12618104422856248672326) (lf 131948912214092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250171) (lf 8117459179931387346952) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 107214598111286) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 9297933724652820332584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 14966489108) (lf 778319) (lf 778319)) (node (lf 3482023) (lf 7231871355800711905300) (lf 3482023) (lf 3482023))) (node (node (lf 4362346525) (lf 10939433036) (lf 4362346525) (lf 4362346525)) (node (lf 47834058006599) (lf 9297996777246626889772) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033582760) (lf 13557555274) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359055) (lf 134151425392676) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 113262784528400) (lf 108864805060676) (lf 11208417415)) (node (lf 24741897609229) (lf 100060658843664) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 117653516124224) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 6567707497755597504520) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 837764099630121004) (lf 8117459208518689669180) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 119853210615892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050845) (lf 7674584201973245181964) (lf 17249050845) (lf 17249050845))) (node (node (lf 85835946946058649289785356) (lf 102265520750650) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 9297996775047603634216) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 12819136548) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 6936777493816350752788) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 113260637192270) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 1135001672419442732) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175161517) (lf 891817741525762098) (lf 16175161517) (lf 16175161517)) (node (lf 3473755) (lf 7305793448880598712356) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 6936777503711955402790) (lf 1597573)) (node (lf 8486322021408760414342) (lf 119859854442586) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 95662612480046) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 1098983324787834936) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 89620667170844) (lf 120960372670546) (lf 13624254603)) (node (lf 131403384971407) (lf 119852807847952) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618231379) (lf 136347495694400) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130805) (lf 97865662087176) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237139) (lf 878301994572759086) (lf 8560280149878373056580) (lf 1237139)) (node (lf 66524279136297) (lf 85768350040092) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294605) (lf 1004406080123928584) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023663) (lf 7674674273965792755724) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 117658683621440) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 1134999473396219944) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1004400584578973734) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 9002893894868871446548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 108863060230186) (lf 1409392645)) (node (lf 101716168335497) (lf 837755296490422288) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052440094493458444) (lf 981884780365316150) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7852679219) (lf 1044942878508122180) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049483) (lf 878296496611885096) (lf 7674692312553558081592) (lf 95118293049483)) (node (lf 1089973376418857106) (lf 756690503600504860) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 138546787287112) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 8560117987306438590472) (lf 2056315) (lf 2056315))) (node (node (lf 12416458901) (lf 107214061436974) (lf 8560280156475442823248) (lf 12416458901)) (node (lf 67623924949035) (lf 6420241649148895789096) (lf 67623924949035) (lf 67623924949035)) (node (lf 105181121517887267174711324) (lf 1004406080392364044) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8657838145) (lf 9002956940865608237068) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 10939433032) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 9298275998224501112872) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 1004418177033715754) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342661) (lf 93469494558756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 107214061027344) (lf 115461069619256) (lf 1006706695)) (node (lf 102816082665643) (lf 1134999473395925008) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 1135009369000837178) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389599349) (lf 1004423677276291154) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892968591) (lf 981877088682983464) (lf 8117504242315940200504) (lf 13892968591)) (node (lf 7852204069) (lf 7895981168451274506268) (lf 7852204069) (lf 7852204069)) (node (lf 16577650899) (lf 117654187327564) (lf 16577650899) (lf 16577650899)) (node (lf 68727329235005) (lf 8117513223126915891208) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 107214598209590) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026781) (lf 819747495453573160) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695248) (lf 1004403881905946644) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326217) (lf 97866467393556) (lf 3326217) (lf 3326217))) (node (node (lf 6510092321) (lf 119857706909772) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821732469624815622) (lf 94563637657644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 14966997074) (lf 7449960523) (lf 7449960523)) (node (lf 3490127) (lf 7674647265562168016932) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 119857706909712) (lf 120959433146436) (lf 1122313)) (node (lf 95119232770189) (lf 4832362512) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 138546787188800) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130775) (lf 90169080578056) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 94568939323436) (lf 8560226102284798001212) (lf 14161191059)) (node (lf 135802102669491) (lf 85767007764508) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1135026961187078234) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 8560036924712169029644) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663780156267462668) (lf 963877535123947578) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570745373) (lf 92365419708456) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 1004403882979688484) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 8560090972305744085012) (lf 3178789) (lf 3178789))) (node (node (lf 774711505958748292) (lf 1117005970372755534) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120437257) (lf 94564443062316) (lf 44535120437257) (lf 44535120437257)) (node (lf 138554573144236) (lf 990896933328093234) (lf 138554573144236) (lf 138554573144236)) (node (lf 3375457) (lf 7674737337554715590692) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 7674674288259443916838) (lf 1597575)) (node (lf 22542605918217) (lf 1135026965952036954) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 95663954690094) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 891817742196850748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624369291) (lf 107212853313564) (lf 134155183489116) (lf 13624369291)) (node (lf 1071961176664260750) (lf 138546787221520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 5637767240) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130745) (lf 108860778528776) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 95668450951214) (lf 8560226107782356140102) (lf 12282159251)) (node (lf 66524816023593) (lf 7896134290838605381660) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398229021) (lf 1004418174752014344) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958079) (lf 7674692288364302270476) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 10939531328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 9150512894450206359592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 1004411579695415334) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 8117504222524730900500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 7674692304856976687146) (lf 4630683653)) (node (lf 128105521160357) (lf 85767544340496) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556295) (lf 1116992771199762486) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 1004418178912763974) (lf 16846332147) (lf 16846332147))) (node (node (lf 94567463469188) (lf 878304193193394216) (lf 7305793459875714990136) (lf 94567463469188)) (node (lf 3825623061) (lf 756690505747988508) (lf 3825623061) (lf 3825623061)) (node (lf 51132995510293) (lf 136347495694408) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 7674692286165279014920) (lf 8255135803) (lf 8255135803))) (node (node (lf 1515669) (lf 1116999921649516590) (lf 9003056064037875679324) (lf 1515669)) (node (lf 138001394393267) (lf 774711499716657192) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297944732) (lf 1004417075508805644) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162371) (lf 6789140490831622602772) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 10939531336) (lf 1826971) (lf 1826971)) (node (lf 97926681079912863791333380) (lf 819749694476828716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 12819300408) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424585) (lf 103365099356196) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764917767) (lf 107214866432016) (lf 107764756545596) (lf 4764917767)) (node (lf 102816082649227) (lf 94563100622864) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 1135009369000869946) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 5460866824533992112136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907356971112272592904) (lf 1080956280485314600) (lf 9002956965054864048184) (lf 82209907356971112272592904)) (node (lf 7852236821) (lf 9150359765465805717532) (lf 7852236821) (lf 7852236821)) (node (lf 16577650839) (lf 1135026961187029068) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025499227422780) (lf 81373255860236) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698111115) (lf 107214598307894) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 819747497601056808) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450596896) (lf 1004411578487455764) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375377) (lf 108861583835156) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 131952334995532) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 1116987273641459756) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925323) (lf 15571083368) (lf 1925323) (lf 1925323)) (node (lf 3490133) (lf 7674674287159932289060) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205152083120300036) (lf 131952334995472) (lf 115462009143366) (lf 9740205152083120300036)) (node (lf 103915460010125) (lf 136347495432208) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418129) (lf 119852807848000) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577781975) (lf 7674584199774221926408) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 927848737165393964) (lf 8117459212916736180292) (lf 14161240211)) (node (lf 135801968320663) (lf 1116978477548437532) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855771) (lf 122608834625599) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 103363488743436) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 1080966176089964602) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905906333) (lf 927833887450136616) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852597349) (lf 1004411579561197604) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 7305739396888977145876) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 13087014996) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 981879282807242796) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1099000916571226162) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 9002947946860493013028) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 101166210285606) (lf 90117)) (node (lf 127005338443943) (lf 981902379597906006) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829174300683) (lf 981879283209945132) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194347) (lf 1004411580903374904) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 756694358065217564) (lf 120959835799626) (lf 2885787659)) (node (lf 1433647) (lf 6443040784) (lf 1433647) (lf 1433647)) (node (lf 16107839694) (lf 113256140750912) (lf 16107839694) (lf 16107839694)) (node (lf 66528440393833) (lf 6789149491433807593480) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5704491029) (lf 94568939520044) (lf 9002920942854914785348) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 1080949679992668188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1004393985495842824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 115458116829196) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 10939334720) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135011022429847708) (lf 1134999473396187176) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6778560549) (lf 1004423674189283364) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 9002839851673342902292) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7748515307749944885286) (lf 1597587)) (node (lf 31338833158153) (lf 138549404860512) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688525) (lf 1116992771199598646) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194321) (lf 1044940129527726140) (lf 16175194321) (lf 16175194321))) (node (node (lf 42333143965709) (lf 981891931620196380) (lf 7674692309255023198258) (lf 42333143965709)) (node (lf 102816619585683) (lf 119853210615824) (lf 102816619585683) (lf 102816619585683)) (node (lf 981902380672499858) (lf 138546787221576) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641238713) (lf 127552476479496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10134659209) (lf 95668451049518) (lf 7748569370736682729546) (lf 10134659209)) (node (lf 136351858475176) (lf 963856088607408156) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057741) (lf 1004392886252634124) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067553) (lf 8117450174931155845132) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 136352529055808) (lf 221207) (lf 221207)) (node (lf 581699) (lf 981877084186689576) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1044957720237375526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 9003001981259928535060) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 89620666875920) (lf 120958225186866) (lf 10000375941)) (node (lf 1044928033423917192) (lf 92363808899088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858300559) (lf 981886979388473402) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 1004418179181199434) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 92369916100648) (lf 8560172056890246201400) (lf 3154255887)) (node (lf 3422855189) (lf 6715389547731715719196) (lf 3422855189) (lf 3422855189)) (node (lf 1761367) (lf 113256140750924) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 8117450172732132589576) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 100066497396790) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 774711501327269928) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 1004392886789505044) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 9002749779680795328532) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 138551552344136) (lf 1826959) (lf 1826959)) (node (lf 13222035588) (lf 8043618180232095678508) (lf 13222035588) (lf 13222035588)) (node (lf 136905372803241) (lf 13154902084) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375437) (lf 115459727441956) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355786375) (lf 10939367440) (lf 120958896275516) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 1135001672419213328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 5100863552) (lf 53331750412361) (lf 53331750412361)) (node (lf 16913465589) (lf 8559919828922833928200) (lf 16913465589) (lf 16913465589))) (node (node (lf 1204243) (lf 783720904101576748) (lf 8117450201319434911804) (lf 1204243)) (node (lf 65424633258023) (lf 837755297698627612) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 1135043453861691468) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598973) (lf 9002677717688710758412) (lf 16980598973) (lf 16980598973))) (node (node (lf 51129237020685) (lf 102265520652346) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140541) (lf 837761895305265192) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1098983322371915796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 127553281785876) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 113262784577614) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 94564443029548) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250155) (lf 1004406082942500914) (lf 16846250155) (lf 16846250155)) (node (lf 3490135) (lf 8117414159328276348964) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 115459861659686) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1135024764781297750) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 9298276000423524368428) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 990896933730746424) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 878301993364799516) (lf 120960238452816) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 113254932774928) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16107839694) (lf 119853210615872) (lf 16107839694) (lf 16107839694)) (node (lf 13872528070710259515448) (lf 9002758780282980319240) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85771907383428) (lf 1116999921515298860) (lf 8117513256112264724548) (lf 85771907383428)) (node (lf 8120639543) (lf 85767544733724) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817037) (lf 1004400582565707784) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056431) (lf 6936804511016068513804) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 113260637044800) (lf 121506572181645) (lf 121506572181645)) (node (lf 516151) (lf 92365419806760) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 1004396186532397094) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 9002857866071852417044) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 101166478721066) (lf 1409359877)) (node (lf 101716168335525) (lf 1135043458626453624) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458639373) (lf 100062001168438) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011731804368) (lf 1004417079266902084) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 81000834017453136398098442) (lf 1134996726765027356) (lf 9002947954557074407474) (lf 81000834017453136398098442)) (node (lf 837769598262853778) (lf 138546787385360) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 6443139144) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018041) (lf 7305739390291907379208) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237129) (lf 981880387217866798) (lf 9003002010946742485066) (lf 1237129)) (node (lf 33539064422427) (lf 1134992876326617116) (lf 33539064422427) (lf 33539064422427)) (node (lf 51132995575837) (lf 860285394758287372) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034753) (lf 9002920912068589207564) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 13086851144) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 1116985074618466344) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 860288695306485802) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 6936723459416915230756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 94568939094032) (lf 108863999754296) (lf 13221666949)) (node (lf 1400875) (lf 92365419511824) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1135009369000771642) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 1004418179583852624) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 92369916166184) (lf 8560181064089500958776) (lf 13892706443)) (node (lf 4094107669) (lf 774704902915325980) (lf 4094107669) (lf 4094107669)) (node (lf 12618104422856248672278) (lf 136347495596108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 8560181037701221892104) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 100066497495094) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 783718698971414568) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 860285395295158292) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 7748380189865518874644) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 13086916684) (lf 6509830173) (lf 6509830173)) (node (lf 56630687948871) (lf 94562832351276) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355080093864) (lf 14966931530) (lf 136355080093864) (lf 136355080093864)) (node (lf 3408207) (lf 6789203550022498926628) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 13086916624) (lf 111063828348996) (lf 13355901063)) (node (lf 33538124898317) (lf 1116992771199516688) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412305) (lf 6443040832) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 6789068426640514777096) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 878304193461829676) (lf 8560181066288524214332) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 1117012562409111636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050813) (lf 9002749775282748817420) (lf 17249050813) (lf 17249050813))) (node (node (lf 85837127537679366701088780) (lf 107214866579514) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094009373) (lf 92363809095720) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 14966620196) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7231925398996240449556) (lf 3359007) (lf 3359007))) (node (node (lf 95119098552453) (lf 113262784675918) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 927836086473424940) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980467885) (lf 1004411580500721714) (lf 16980467885) (lf 16980467885)) (node (lf 3539291) (lf 7674728330355460833316) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 6936804525309719674918) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1080983768276009050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 95663149350958) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 1099000916973879352) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 107212853215260) (lf 127557442535506) (lf 11476787339)) (node (lf 131403384938639) (lf 6443073552) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757764691) (lf 138546787385408) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905775554745) (lf 101164197019656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237127) (lf 837765199141748782) (lf 9003002007648207601732) (lf 1237127)) (node (lf 4362543145) (lf 1080949679992700956) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 1004410478170505224) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 8117396131735627300876) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 117660831105088) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 927833887852838952) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 1004403883113906214) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 8117459186528457113620) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 114360618450986) (lf 2483134469)) (node (lf 128105521160359) (lf 85766202163216) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249052440094493409292) (lf 100062001201206) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8255332435) (lf 1098986074036666436) (lf 8255332435) (lf 8255332435))) (node (node (lf 95118293049477) (lf 819747502097350696) (lf 8117414170323392626744) (lf 95118293049477)) (node (lf 8929061901273685835922) (lf 756690504137375772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 117654187327560) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 9002839845076273135624) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319061) (lf 1080959579020197934) (lf 9003002014245277368400) (lf 1319061)) (node (lf 94905178124558541550665754) (lf 6715389554328785485864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 1004411577950584844) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 9003001976861882023948) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 13086916680) (lf 1269911) (lf 1269911)) (node (lf 46734412161093) (lf 783720897457799212) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487820872) (lf 1099000916034355242) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162439) (lf 7674611236765148987428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 100066497314832) (lf 120958627840056) (lf 1543577607)) (node (lf 96218878664843) (lf 837764092583575568) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 102260219150394) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131093) (lf 1099000918718709842) (lf 8121131093) (lf 8121131093))) (node (node (lf 927837190347636870) (lf 981891932425502760) (lf 8560226100085774745656) (lf 927837190347636870)) (node (lf 7852204053) (lf 8043555121041219354652) (lf 7852204053) (lf 7852204053)) (node (lf 14430134423) (lf 119853210615884) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227619420) (lf 8560280116893024223240) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627475) (lf 981884785264377910) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 819747495990444072) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600452128) (lf 860290892853379092) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178765) (lf 101165002326036) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 119859854393420) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 963864884029161516) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 14765514844) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 8560090981101837107236) (lf 3162451) (lf 3162451)))) (node (node (node (lf 40134926016521) (lf 119859854393360) (lf 127556503011396) (lf 40134926016521)) (node (lf 11611234469) (lf 5100797968) (lf 11611234469) (lf 11611234469)) (node (lf 44535388905489) (lf 113254932774976) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130743) (lf 6567779555349635563528) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 107213927022636) (lf 9002947960054632546364) (lf 12013723795)) (node (lf 101717107859607) (lf 85767544635420) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 122604673818632) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980353213) (lf 93467883945996) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663781805736230924) (lf 981891933633462330) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399599773) (lf 1116985074618204200) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990851) (lf 1004406082002976804) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 9002812830075578630164) (lf 3195173) (lf 3195173))) (node (node (lf 92370051022980) (lf 1135020368882270286) (lf 92370051022980) (lf 92370051022980)) (node (lf 57729259970569) (lf 1116987273641558060) (lf 57729259970569) (lf 57729259970569)) (node (lf 16108044460) (lf 1004423675128807474) (lf 16108044460) (lf 16108044460)) (node (lf 3408225) (lf 8560181053094384680996) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 8560118003799113007142) (lf 1204363)) (node (lf 57727112241189) (lf 131952334995552) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140427) (lf 100060390490166) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657395039200723048) (lf 1004411581171810364) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624500363) (lf 107212853379100) (lf 134155988795496) (lf 13624500363)) (node (lf 1071961176664227982) (lf 113256140750864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 119852807848008) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956283625) (lf 111059801817096) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 107214061240366) (lf 8117513257211776352326) (lf 14429642899)) (node (lf 12416639145) (lf 981870486714220572) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 1004423672310235144) (lf 68725718605853) (lf 68725718605853)) (node (lf 1827007) (lf 8117414146134136815628) (lf 1827007) (lf 1827007))) (node (node (lf 8117414157133615890572) (lf 13087014976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705601568) (lf 963862685006069800) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 1004413778718703654) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 9002947938064399990804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 8117504234619358806058) (lf 4630814725)) (node (lf 128104447385737) (lf 1116978477548142608) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 1116992771199860790) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 1004423676470984774) (lf 16443662547) (lf 16443662547))) (node (node (lf 94568470126730) (lf 92369916002344) (lf 7453367412465659838520) (lf 94568470126730)) (node (lf 7852204083) (lf 8855193845887406506012) (lf 7852204083) (lf 7852204083)) (node (lf 64327672045589) (lf 138546787385416) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 8117414143935113560072) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319049) (lf 1135002774548742190) (lf 1319049) (lf 1319049)) (node (lf 103916399583387) (lf 774711499985092648) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944732) (lf 945860934504169484) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 6936714443421567451156) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 13087014984) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 819749696624312364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205353373736) (lf 14966784056) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162443) (lf 107763145932836) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 10939269136) (lf 108864268189756) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 94563637493776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523156041) (lf 1135009369000935482) (lf 44535523156041) (lf 44535523156041)) (node (lf 138555110105330) (lf 6051162634893771505672) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10035389073414974177288) (lf 1080971124227833896) (lf 9003002001051137835064) (lf 10035389073414974177288)) (node (lf 7852040213) (lf 9297933718055750565916) (lf 7852040213) (lf 7852040213)) (node (lf 9076798001593970114710) (lf 131948912312396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824769596) (lf 6789068428839538032652) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698373275) (lf 1080963977066709046) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 9150404808059149271080) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 111060607123476) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 131954482479180) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 1135001672419377196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925291) (lf 16376127604) (lf 1925291) (lf 1925291)) (node (lf 3359063) (lf 8117396144929766834212) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342520455) (lf 136350381572112) (lf 127556637229126) (lf 11342520455)) (node (lf 12684992677) (lf 138546787123216) (lf 12684992677) (lf 12684992677)) (node (lf 62128917192777) (lf 6443073600) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 8560027915313891016712) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 107213927120940) (lf 8560181070686570725444) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 1134992876326354972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 122609103093823) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 107761535320076) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 1080971125435793466) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916332482716) (lf 92364614467624) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047258181) (lf 1004413778584485924) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 7674674278363839266836) (lf 3211559) (lf 3211559))) (node (node (lf 88859811084653856798556166) (lf 131952334995540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 94564443127852) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 860290895269298232) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 9003001990056021557284) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 103365233573926) (lf 548869)) (node (lf 100616656707719) (lf 117658683703382) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291179273090748661770) (lf 9298140892434703007788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 936853738202202168) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 774708756574732316) (lf 127556905664586) (lf 5033271307)) (node (lf 25841409253391) (lf 131948912115728) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712334) (lf 6443139136) (lf 1712334) (lf 1712334)) (node (lf 70926621122665) (lf 6936723444023752441864) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981046450943836164) (lf 107213927219244) (lf 8117504248913009967172) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1116978477548503068) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 12818907144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 120955675049996) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 13086818368) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150084252) (lf 927833887450169384) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892455) (lf 1044940127917113380) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 7674692292762348781588) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 9002893904764476096550) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 138551552344160) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132727140421) (lf 100060658991158) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248952553) (lf 1099000917242314812) (lf 17248952553) (lf 17248952553))) (node (node (lf 42334217707533) (lf 89620667432988) (lf 8560136024794692288562) (lf 42334217707533)) (node (lf 133603213631667) (lf 1135026961187029008) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089988771729391762) (lf 113255335444552) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114361) (lf 134149546344456) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416376981) (lf 107214061338670) (lf 8117504252211544850506) (lf 12416376981)) (node (lf 1531963) (lf 981870487116922908) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 1004393985764278284) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067521) (lf 9002893890470824935436) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 138549404860480) (lf 221199) (lf 221199)) (node (lf 614467) (lf 9150566937645734903848) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1099000915765919782) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 9003056024455457079316) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 107212852920336) (lf 134152364916786) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 92364077334544) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858267791) (lf 102261024358458) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 990902981514461258) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 107213658619944) (lf 9002893914660080746552) (lf 5301739535)) (node (lf 7852154917) (lf 6862963500321660567580) (lf 7852154917) (lf 7852154917)) (node (lf 65426781003847) (lf 119852807913548) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315707) (lf 8560172030501967134728) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 107214598045750) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 8855211866882985787432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 1004393986301149204) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 91269397528596) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 113260637044812) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13222035588) (lf 837764095133827116) (lf 13222035588) (lf 13222035588)) (node (lf 136355549880550) (lf 14966882372) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391821) (lf 120957285662756) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 13086851088) (lf 127555966140476) (lf 11208351879)) (node (lf 1417261) (lf 100059853537296) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 113254932742208) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 6051198663690790535176) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 819749701120606252) (lf 8560172059089269456956) (lf 3422724115)) (node (lf 65424633258007) (lf 837755298235498524) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626206978123) (lf 963883576398102606) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050869) (lf 90169349013516) (lf 17249050869) (lf 17249050869))) (node (node (lf 51131384569877) (lf 107214866481210) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 837761896110571560) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 134150351650836) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 963883583041880142) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1080958476085690412) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 8560136017098110894116) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 127554489745446) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1135024766928781398) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129206509461643) (lf 9297996778346138517550) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 1004423675531460664) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 837759151358033948) (lf 127557308317776) (lf 10403029131)) (node (lf 96218744414351) (lf 5637767184) (lf 96218744414351) (lf 96218744414351)) (node (lf 1966289) (lf 1135026961187029056) (lf 1966289) (lf 1966289)) (node (lf 13872528070710259417144) (lf 93467615510536) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 8560235113882099269700) (lf 1237015)) (node (lf 35737953558569) (lf 963856087936237596) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 1004403881100640264) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 7231952416195958210572) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 113262784528448) (lf 121508719730837) (lf 121508719730837)) (node (lf 516143) (lf 1080956277062467624) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 12819152934) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 7748515297854340235284) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 103365502009386) (lf 2483101701)) (node (lf 92919941079177) (lf 756690501989793808) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493458500) (lf 1116992771199664182) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1990771) (lf 1004418178778546244) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017453136196747268) (lf 1135014318951071772) (lf 9003056040948131495986) (lf 81000834017453136196747268)) (node (lf 1089973376620322978) (lf 6346436651858344083484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 131948912214088) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712016057) (lf 7674674271766769500168) (lf 16712016057) (lf 16712016057))) (node (node (lf 1515671) (lf 981891932828155950) (lf 8117513262709334491216) (lf 1515671)) (node (lf 67624059232299) (lf 9150666010240467468316) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556701) (lf 1004400582834143244) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969249) (lf 8117504218126684389388) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 113260637044808) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 1134999473396383784) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1004406082405629994) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 7674593222366639472676) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 107213926793232) (lf 111063023042616) (lf 13221798021)) (node (lf 32438747504683) (lf 1080956277062172688) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 102259682246714) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329415253) (lf 990906280049344592) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222791) (lf 107213658685480) (lf 9002902921859335503928) (lf 11745222791)) (node (lf 7852236857) (lf 7600833263271384809500) (lf 7852236857) (lf 7852236857)) (node (lf 12618104422856248573974) (lf 138546787287116) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 9002902895471056437256) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 107214598144054) (lf 10537361547) (lf 10537361547)) (node (lf 4362575931) (lf 9150368779262130241576) (lf 4362575931) (lf 4362575931)) (node (lf 1827031) (lf 1004400583371014164) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 9002758786880050085908) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 117658683621452) (lf 4362346513) (lf 4362346513)) (node (lf 47834057990151) (lf 94563100786732) (lf 47834057990151) (lf 47834057990151)) (node (lf 136355549880488) (lf 13960208464) (lf 136355549880488) (lf 136355549880488)) (node (lf 3440975) (lf 6936777502612443775012) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 117658683621392) (lf 114362363281476) (lf 13356032135)) (node (lf 33538124849165) (lf 102259682131984) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 131948912115776) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 9002677715489687502856) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 94568939257900) (lf 8117477222917199183932) (lf 10403094675)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 138546787385428) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549853) (lf 91268860657676) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663781805736280084) (lf 927843788759089210) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 92364077531176) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1004400584444756004) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 7305712375291212873748) (lf 3440927) (lf 3440927))) (node (node (lf 774711505958748292) (lf 1080977171206242382) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729259986953) (lf 94563637755948) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517037) (lf 945860937054306354) (lf 16980517037) (lf 16980517037)) (node (lf 3277149) (lf 8560172045895129923620) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 7231952430489609371686) (lf 1204359)) (node (lf 1384489) (lf 1080983770423492698) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 95663954657326) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 882810542942093372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 107212853280796) (lf 134154512400466) (lf 13624270987)) (node (lf 855780147877691534) (lf 131948912148496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63228026216531) (lf 1135043453861691456) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130793) (lf 103363220307976) (lf 16712130793) (lf 16712130793))) (node (node (lf 1499287) (lf 95668450885678) (lf 9002920943954426413126) (lf 1499287)) (node (lf 8120705081) (lf 1116978477548535836) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294557) (lf 891817738707189768) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 8560117989505461846028) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 119857706909760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806208975238779568160) (lf 927833888658145320) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 1004406082137194534) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 9002902902068126203924) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 127554758180906) (lf 4630618117)) (node (lf 128104447402121) (lf 85766739034128) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1116992771199696950) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 1099000917779185732) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907278172292) (lf 878301994170105896) (lf 8560136028093227171896) (lf 774704907278172292)) (node (lf 4094107699) (lf 756690504405811228) (lf 4094107699) (lf 4094107699)) (node (lf 64327135158293) (lf 119853210615880) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 7231970428395444469768) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416360585) (lf 1080971124630487086) (lf 8560280157574954451026) (lf 12416360585)) (node (lf 94905178124558541550600218) (lf 6862963506918730334248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16913244378) (lf 1004413776973873164) (lf 16913244378) (lf 16913244378)) (node (lf 17249050865) (lf 90169885884436) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 117660831105096) (lf 1269903) (lf 1269903)) (node (lf 55531042086981) (lf 783720898263105580) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807456308923179341512744) (lf 12819251250) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 97867541135396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 107214597963792) (lf 127555697705016) (lf 2617319431)) (node (lf 102815948431499) (lf 94562295316496) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125265038) (lf 981886979388571706) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566549) (lf 1099000919389798492) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361882121) (lf 92369916264488) (lf 9002947957855609290808) (lf 44531361882121)) (node (lf 4093943829) (lf 774704904257503260) (lf 4093943829) (lf 4093943829)) (node (lf 16577650887) (lf 1080983764853276748) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227619388) (lf 9003001974662858768392) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111123) (lf 981891933365026870) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 819747496258879528) (lf 4094124077) (lf 4094124077)) (node (lf 12987084341976450695200) (lf 1004406080929234964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 103364025614356) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 10939531340) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 981879282807078956) (lf 118211393151111) (lf 118211393151111)) (node (lf 1958123) (lf 14967079004) (lf 1958123) (lf 1958123)) (node (lf 3277139) (lf 9002812838871671652388) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79791760605864921497911300) (lf 10939531280) (lf 134153572876356) (lf 79791760605864921497911300)) (node (lf 12684992683) (lf 6442975248) (lf 12684992683) (lf 12684992683)) (node (lf 62128917192781) (lf 5637767232) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880279) (lf 6789140484234552836104) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 94568939356204) (lf 9003002003250161090620) (lf 14161207443)) (node (lf 135802102669479) (lf 85768349941788) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 122605479125012) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 7674611223571009454092) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86322065875085) (lf 102265520914490) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 1134999473396121640) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990819) (lf 882810541331480612) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 6936804515414115024916) (lf 3309861) (lf 3309861))) (node (node (lf 94569074278532) (lf 117660831105108) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 1135001672419475500) (lf 57729796874249) (lf 57729796874249)) (node (lf 16913350828) (lf 1044940128856637490) (lf 16913350828) (lf 16913350828)) (node (lf 3440993) (lf 8117504231320823922724) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 9002839861568947552294) (lf 1335435)) (node (lf 31338833174537) (lf 131954482479200) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921869) (lf 100060658925622) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657395039200723024) (lf 1004413780195098684) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1155085) (lf 963859940924637212) (lf 6936804531906789441586) (lf 1155085)) (node (lf 8781505959233624260750) (lf 119852807913488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 6443073608) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249018101) (lf 114358336749576) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159239) (lf 95668450983982) (lf 9002956972751445442630) (lf 12282159239)) (node (lf 136901614297257) (lf 85768350105628) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555767885) (lf 1098983321566609416) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445859000902036996286) (lf 7453367388276404027404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 131952334995520) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 92365419872296) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 1004417077253636134) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 8117513229723985657876) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 101167015591986) (lf 9463472261)) (node (lf 128105521160329) (lf 1134992876326060048) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 102259413745722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 1098987173548294214) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907278172292) (lf 107213658521640) (lf 7674728341350577111096) (lf 774704907278172292)) (node (lf 4094058533) (lf 9150341751067296202780) (lf 4094058533) (lf 4094058533)) (node (lf 64327135043605) (lf 1135043453861691464) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 8560136001704948105224) (lf 16980599019) (lf 16980599019))) (node (node (lf 1515681) (lf 1135014320159031342) (lf 1515681) (lf 1515681)) (node (lf 138001394393243) (lf 774711500521963560) (lf 138001394393243) (lf 138001394393243)) (node (lf 138553297944732) (lf 990896930777956364) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 131952334995528) (lf 1564823) (lf 1564823)) (node (lf 97926681115943859833552900) (lf 9150404810258172526636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803303) (lf 12819333180) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195211) (lf 108862657576996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 13086752784) (lf 111063291478076) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 981879282806915088) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750412365) (lf 9298140900131284402234) (lf 53331750412365) (lf 53331750412365)) (node (lf 138555110105330) (lf 6124949611188743929864) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10035389081661512728588) (lf 1116985077504344104) (lf 9003056044246666379320) (lf 10035389081661512728588)) (node (lf 1499191) (lf 783712102170083356) (lf 1499191) (lf 1499191)) (node (lf 2040023) (lf 136347495694412) (lf 2040023) (lf 2040023)) (node (lf 16980599029) (lf 7231790286609372577804) (lf 16980599029) (lf 16980599029))) (node (node (lf 1286173) (lf 1116992774085738550) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 837761893963087912) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 1004417076045676564) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 114359142055956) (lf 3490065) (lf 3490065))) (node (node (lf 1351843) (lf 136352529055820) (lf 1351843) (lf 1351843)) (node (lf 1035941177349128326) (lf 94563100852268) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 16376389748) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 8560118002699601379364) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11342520453) (lf 136352529055760) (lf 134153707094086) (lf 11342520453)) (node (lf 11611185293) (lf 5100863504) (lf 11611185293) (lf 11611185293)) (node (lf 53331750363153) (lf 131948912148544) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 9002749773083725561864) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 963877534184423468) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 85767007830044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1004379691844468744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 108861046964236) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 1116994973108994106) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198956) (lf 92365419773992) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047258149) (lf 936853736860024868) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 7748461254658811691028) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 131954482479188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174317131) (lf 1116987273641623596) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584210991) (lf 1004406083345154104) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 9003056033251550101540) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 107763280150566) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 117660831187030) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233316286277107722) (lf 1135001672419639340) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 1004417078461595704) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033385995) (lf 783715955829489692) (lf 134153975529546) (lf 5033385995)) (node (lf 61026049810471) (lf 136347495497744) (lf 61026049810471) (lf 61026049810471)) (node (lf 16107839694) (lf 136347495596096) (lf 16107839694) (lf 16107839694)) (node (lf 66528306077753) (lf 7674593206973476683784) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 1080958479508570156) (lf 8560226106682844512324) (lf 10537312403)) (node (lf 4362543159) (lf 1134992876326420508) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 14966390792) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 127552744914956) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 10939367488) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 92364614500392) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 1098983323445657636) (lf 7986815079) (lf 7986815079)) (node (lf 3408175) (lf 8117414150532183326740) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3539321) (lf 8560226090190170095654) (lf 1089541)) (node (lf 57727112224777) (lf 1117024662070427760) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 927841584031531062) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145169) (lf 1004411581708681284) (lf 16175145169) (lf 16175145169))) (node (node (lf 42334217805837) (lf 107212853477404) (lf 9002857882564526833714) (lf 42334217805837)) (node (lf 133602945163411) (lf 131948912312336) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089990970752647314) (lf 113256140750920) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249018089) (lf 9002812823478508863496) (lf 17249018089) (lf 17249018089))) (node (node (lf 1237141) (lf 963865988708352046) (lf 8560235117180634153034) (lf 1237141)) (node (lf 33539064487979) (lf 9298140883638609985564) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 12818939916) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 7674755338759085572108) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 138551552344128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 9298140890235679752232) (lf 680003) (lf 680003)) (node (lf 62129454243881) (lf 12819185706) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 92369915805712) (lf 103366441533496) (lf 13221601413)) (node (lf 1044936279962468488) (lf 927833887449874448) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 1080966172667019322) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 1004423676739420234) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 927848736896958504) (lf 7674737348549831868472) (lf 5301985295)) (node (lf 7852154901) (lf 774704902110019612) (lf 7852154901) (lf 7852154901)) (node (lf 47834326425623) (lf 6443139148) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 7674737322161552801800) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 100066497462326) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 9150359772062875484200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 12819005460) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 6936723450620822208532) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 113262784528460) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 14966898758) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457357) (lf 127554355527716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 113260637044752) (lf 134153036005436) (lf 13355835527)) (node (lf 33538124898341) (lf 100060390408208) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523123217) (lf 5637734464) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147479) (lf 81372987424776) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 878301994438541356) (lf 7674737350748855124028) (lf 5570207763)) (node (lf 65424633159703) (lf 837755299040804892) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 1117010363385823316) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719069) (lf 6567779557548658819084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 107214866546746) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 9150422822457658785832) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 1004393987374891044) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 6789203541226405904404) (lf 3490077) (lf 3490077))) (node (node (lf 3020234789) (lf 981897981551394894) (lf 3020234789) (lf 3020234789)) (node (lf 40136939708425) (lf 1116987273641525292) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980517099) (lf 1004410480989077554) (lf 16980517099) (lf 16980517099)) (node (lf 3391835) (lf 9002857874867945439268) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 134151559610406) (lf 1335429)) (node (lf 8486285992611741450374) (lf 119857706958938) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 95662343979054) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 1044940129259290680) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 134154378182736) (lf 11476770955)) (node (lf 131403384971431) (lf 117653516156944) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 131948912312384) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 7231889363602151653384) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 9002956971651933814852) (lf 5838921751)) (node (lf 66524816023607) (lf 981870486714155036) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 860290892048072712) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 7453313345080875483148) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 13086916672) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 1116985074618302504) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 14966636582) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 8117450179329202356244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 107763548586026) (lf 4630585349)) (node (lf 128104447402149) (lf 774704900767711248) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 100061195894838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679251) (lf 1004423676336767044) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017453136398098436) (lf 774711505823563816) (lf 7231970454783723536440) (lf 81000834017453136398098436)) (node (lf 1089971177395601554) (lf 6715371533333206204444) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 136347495596104) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812360888) (lf 7748461248061741924360) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805747849) (lf 95668451147822) (lf 9002956978249003581520) (lf 10805747849)) (node (lf 32439015923739) (lf 9298275991627431346204) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718491165) (lf 860288693293219852) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969217) (lf 9002947933666353479692) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 113262784528456) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 9150666016837537234984) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 1004413778987139114) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293509) (lf 8560036937906308562980) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 95668450738192) (lf 114361557975096) (lf 7231862348606289805445)) (node (lf 90068884532266470469812234) (lf 1116985074618007568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 102260219117626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 1098992671106433104) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 963877533915988008) (lf 8117477220718175928376) (lf 13892706439)) (node (lf 3825508373) (lf 774704903452196892) (lf 3825508373) (lf 3825508373)) (node (lf 14430134471) (lf 981902372551442508) (lf 14430134471) (lf 14430134471)) (node (lf 2072701) (lf 8560226073697495678984) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026797) (lf 6863008542915004121128) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 860288693830090772) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 93468420816916) (lf 3293449) (lf 3293449))) (node (node (lf 6509830161) (lf 117660831105100) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 927836086473326636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 14094426194) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 7231925407792333471780) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 117660831105040) (lf 115461874925636) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 1135009369000722448) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 136347495497792) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 107213926957100) (lf 8117504244514963456060) (lf 12013707411)) (node (lf 101717107957911) (lf 85766739329052) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 1117024657037197396) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549821) (lf 6789149493632830849036) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736280076) (lf 107214866645050) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 92364614402088) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 860288694903832612) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 7674647256766074994708) (lf 3490079) (lf 3490079))) (node (node (lf 94569275629730) (lf 1080977173353726030) (lf 94569275629730) (lf 94569275629730)) (node (lf 57729796874309) (lf 981879282807177260) (lf 57729796874309) (lf 57729796874309)) (node (lf 16913400042) (lf 1004418177570586674) (lf 16913400042) (lf 16913400042)) (node (lf 3318163) (lf 9002893903664964468772) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 7305739406784581795878) (lf 1335431)) (node (lf 31338833174565) (lf 1135026963804553306) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 981880382318805038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 1004410481660166204) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 89620667269148) (lf 127558113624156) (lf 11476885643)) (node (lf 1071961176664260774) (lf 136347495530512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618214931) (lf 113254932774984) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775456441) (lf 107761266884616) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1761431) (lf 107214061174830) (lf 8117504250012521594950) (lf 1761431)) (node (lf 8120639529) (lf 1134992876326453276) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605901) (lf 1004411577682149384) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958111) (lf 9002839847275296391180) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939724) (lf 119859854393408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705601592) (lf 8855364989270316662824) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 1004410480183771174) (lf 15638257831) (lf 15638257831)) (node (lf 3440955) (lf 7748569341049868779540) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 134151828045866) (lf 2483200005)) (node (lf 101716168319113) (lf 85767007469584) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523139655) (lf 927841585239539766) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 1004413780866187334) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771370446980) (lf 837761900606865448) (lf 9002857885863061717048) (lf 85771370446980)) (node (lf 3825623077) (lf 756690504942682140) (lf 3825623077) (lf 3825623077)) (node (lf 64327672045637) (lf 131948912312392) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266907) (lf 7305757404690416893960) (lf 8255266907) (lf 8255266907))) (node (node (lf 1220745) (lf 1116988376039227438) (lf 9003002015344788996178) (lf 1220745)) (node (lf 103916399648923) (lf 774711499179786280) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832844956) (lf 936853735249412108) (lf 14832844956) (lf 14832844956)) (node (lf 17249018097) (lf 6567779561946705330196) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 119859854393416) (lf 1564827) (lf 1564827)) (node (lf 97926090784102505085681668) (lf 783720899605282860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751456828358694338600) (lf 14966734898) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342663) (lf 101166076067876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 102265520603152) (lf 134152767569976) (lf 4764803079)) (node (lf 129205167038635) (lf 94562832187408) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 102261024456762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 1099005865245966440) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035172900632860393480) (lf 107213658783784) (lf 8560235107285029503032) (lf 10035172900632860393480)) (node (lf 7852236837) (lf 8855211860285916020764) (lf 7852236837) (lf 7852236837)) (node (lf 14430036119) (lf 1117012562409111628) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658288700) (lf 6051198665889813790732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 100066497658934) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 819747496795750440) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095471648) (lf 1004410478975811604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326221) (lf 107762072190996) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 13087014988) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 94564442964012) (lf 127007486173319) (lf 127007486173319)) (node (lf 2056427) (lf 15570821224) (lf 2056427) (lf 2056427)) (node (lf 3424597) (lf 6936804524210208047140) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205152082650513412) (lf 13087014928) (lf 114362497499206) (lf 9740205152082650513412)) (node (lf 11611234445) (lf 131948912050192) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395921) (lf 117653516156992) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880247) (lf 6936714436824497684488) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 107213927055404) (lf 7674737355146901635140) (lf 12013756563)) (node (lf 135801968418983) (lf 1080949679992602652) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 122606687084582) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 101164465455116) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186389) (lf 107214866743354) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 92364077596712) (lf 139100906021021) (lf 139100906021021)) (node (lf 1089999768120737954) (lf 1004410480049553444) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3326245) (lf 7231952420594004721684) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 119859854393428) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077023240) (lf 927836087681400876) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16913399980) (lf 1098983324385181746) (lf 16913399980) (lf 16913399980)) (node (lf 3473761) (lf 8560226089090658467876) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 8560136018197622521894) (lf 1597579)) (node (lf 57728185999399) (lf 136350381572192) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688581) (lf 100061195796534) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323209296) (lf 1004418178241675324) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 24740152582155) (lf 963877533110681628) (lf 7674674294856513683506) (lf 24740152582155)) (node (lf 1466419) (lf 6443139088) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 131948912148552) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283577) (lf 115457848393736) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 107214061273134) (lf 8560280150977884684358) (lf 14429642887)) (node (lf 16711622839) (lf 1134992876326518812) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057749) (lf 1099000913752653832) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 7674728317161321299980) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 131954482479168) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 1116985074618368040) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 9002956945263654748180) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 103366038880306) (lf 11074084997)) (node (lf 828755251310133384) (lf 774711497837576208) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929432590) (lf 102259682181178) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 1099000917913403462) (lf 16577880275) (lf 16577880275))) (node (node (lf 94568470126724) (lf 92369916067880) (lf 7748515317645549535288) (lf 94568470126724)) (node (lf 4094058517) (lf 9297915703657241051164) (lf 4094058517) (lf 4094058517)) (node (lf 12544308438262509879364) (lf 113255335444556) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599003) (lf 7305793433487435923464) (lf 16980599003) (lf 16980599003))) (node (node (lf 1515657) (lf 837769597188259894) (lf 1515657) (lf 1515657)) (node (lf 138001260109979) (lf 7895981175048344272936) (lf 138001260109979) (lf 138001260109979)) (node (lf 16913244316) (lf 1098983321835044876) (lf 16913244316) (lf 16913244316)) (node (lf 3219847) (lf 7674584206371291693076) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 131954482479176) (lf 1826967) (lf 1826967)) (node (lf 1614018) (lf 837764092986343468) (lf 1614018) (lf 1614018)) (node (lf 132506789404841) (lf 12617244732) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293515) (lf 111061680865316) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 10939334672) (lf 114361826410556) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 94564442800144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434573) (lf 1135009369001033786) (lf 62127843434573) (lf 62127843434573)) (node (lf 16645005554) (lf 76974940848136) (lf 16645005554) (lf 16645005554))) (node (node (lf 10035389081661512728584) (lf 1134999476013858856) (lf 7305793462074738245692) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 819740899189112860) (lf 31339772796967) (lf 31339772796967)) (node (lf 2031830) (lf 138546787385420) (lf 2031830) (lf 2031830)) (node (lf 139105067245789) (lf 7674512144379207122956) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129505521685) (lf 1135007172595253302) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362575917) (lf 837761894499958824) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 1004418175557320724) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 115458653700116) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 138549404860492) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 927836086473392172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1004403883919212594) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 9002839860469435924516) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92368171745412) (lf 138549404860432) (lf 114362765934666) (lf 92368171745412)) (node (lf 12684992653) (lf 113254932742160) (lf 12684992653) (lf 12684992653)) (node (lf 62127843385361) (lf 136347495530560) (lf 62127843385361) (lf 62127843385361)) (node (lf 9150697582724241866934) (lf 91268592222216) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 981879287706239020) (lf 7674755369545411149892) (lf 1220629)) (node (lf 9076653869361651925142) (lf 85767544700956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 1004384089891045384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 111060070252556) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 1116999922454822970) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150198940) (lf 1080956277062434856) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 1004417077119418404) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 8117396136133673811988) (lf 3326247) (lf 3326247))) (node (node (lf 100617059377319) (lf 136352529055828) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 1135001672419541036) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 882810542673657912) (lf 7449960527) (lf 7449960527)) (node (lf 3162467) (lf 93469628776486) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p29983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc0e2523980720eea3f1c7fb0fc51e3e411878ea46f053c0c84f4d841600240f94f499e923d3291ac0652456083a919c59f0b2e1aba918c5e70aed48be0ac916685271c7414981c4a45b01b42d083e0a4570334064802487770e841dd52298ad200641075227872219cc08a82fea44b150c3988554a4473d8483181611e09408e1a892229e971afc29986f4894b0ebc2524f499e923d2c25e90229e9312d42588f48a44714849015221807e02fa90fc4b52215443625e84b5221948763948547243212443f287e7106e20bc3f887dd0aaa067c265521b8e52148481481cb0ffa05b43b4c7a70ed1480e0e89202a433052435c849109d1485e36083428ab3150c2ac43c380820f0a90ac54d09bd484e2cb85caa42318143018576a41f0e4408a82faa41b072c29085430e521554344920b8fea20864118820a053150c0e585210aa92f1e7d19113096644da252c64709492bae5e38af915d60d3c56c5025829a02c40c84f4d9e9a40a42599024a413359472984b31c69481e83a8f6509664252252c0fb0949481639a918323e215da901c5430e6215548c5839a98930eb42f28576978f31245ec8351178d4806022827d017d0d161c78344a3ff06a40d98140a3fb06c40df8140878b01341e251fba3de47e60e981b3032947de07884a6a3eb018410851f38a96153425051f18b3e166c38e51ef83a60502624c35b06ca31228f6c3af01e212928f5c6c10689460e39a9182a3d30ebc25251e78b12015c2db91e580ee478e403874f8fde1d3a8f0c115060144261d5859507b943f687e9103086e44223ddc1df0b2e08323c2c7bb0f09477e061828a868f0e3c1a351dd871e1b041a351db829e065a8ecc5e5013609828ebc71f0ca21b5a14dc393053547562bd85b6a3a70a5c8e8c6110c1a15da1dbc3a1076d473e0ec8083049d473653e8afd01422f728e5c3f30af60eea880c429084e107488051c99d26035477b5007a00e08848394783874a174c3c191c4a38f0e3c31c863d068547160ec8089049d470e0ee827903e91ebe3f787aea38301340f941ed808a07b20fac04503e946fe377865ca37b1bc433151bb8f621d863cc8760a373013405f4ed59da23b542588ec297af16845eb51b7820605b28dac4810e5a46ce2fe8748a36317f41c680c3051146be3928398a35b150c39684810aad396e0588e5b00ca00928d5d1970e661c72354c3ab0a9e15341f046978d2e1aa438e51a983ba01240f951a78aee19642f751a581f612a2174c38b05d11d363a687aaa3130e1c8c451a3805e0ee28d0c2ed17ad467e0488410a33b20dc3c2519b9e6a08647a2416b8a86155c0b591998fe61d8e4178762a32f1af435d8576a32b3f0480482191d3907c62ee8614817f07740f840bb8176002c05f420f83be083a8c9c09108252f5e0ef8bd688a7153c0688452a323024420a518f8bb217ca8c6c54303a246242ab918b8f461fe63fd87f8a31307441ce51878d7205241995185871e1b248c1c6030e3946062a5838f0d961c728bfc64701f60aba0cdc6370aee19bc32f4199833206a40cd517d8b1e016c1e8482b8ee61d36415874ca2f7015c03b51798d821c728bbc22703d145d60c6853ca2e70cec0e251718cfa048417f516f8afe00e425e83bca2db1894310871ca2d7191436582b0a2d3182414d51678d7e14028b2c6950d4e1c723e3c3ad0bca026c20940ed8d920d0a075c0ed01d607123bcc7c70ef1114e309845285330e4c14c51558a9e184c22b4e5b82ea05fc05881c501d6077c05b802502ea05fc72d480d83c645523bfc54f08a51d1e3a3877e8fab1bf430f88350f7720dc40647b390521eea39dc73b0f651f1e41488028f7b204c3e3478190521e023dac7b50f791d0608b81c4800b1d043ea4001800a0004402c589079d1cfe39f8804a2c716dc2af86568f6b1cfc3da4783880a1d163a287828ef720ac3bd47bf84f63be214ac39305291d163a287be87830ea41e0516183ba07d28afc58b0b6d4576070915b8fee1d6e409875a8233047408c8024a2b3044c088802498871afc0a885009847030c06f4bd780da08421cdc38707352f562fe84750e5a15140e785570e931fdc3a488110c392f1607782ae96b72f1418a830706262d6a5e2cbc518460c245b94bc586160c5c5a84bc397aa0d7c1a68bc3178a14245e04bd5a2ae310c1aa8bd50a122f5a621cc450a12310a8abcbd106aa31028aac0ef0c7a0aba867c1ab0366065a85dd0bb2182108486750bb884610ac85d5153829a054420a5151a2a2454c84f82c121a9454e16682b52155454685190b1057643ca8a7c1ad036a065a7edd0db05ae3f6a0f4c1d503d1452e0ef8567054a084a8a2d14b229e45128a0d14122a20ad41648fd0a2a3428c15b8fe0a29f453c7f382b7214d452e8a582cd056a0b247ea5147a28e0b341648fc8a29f0aec1688fcca29b3ee4162903ea28b45148a5d14b05820b5c7e5514b9fbe0af485051479f6e0b5c82b51459fae427416290b6a28745148a19147229332742408a7ca28f11ec2328cc2a28b451466d8a9508fa327a8a2ca9b150b32dc23b8a84953711bc239845b1535450e238847508be329a8a0d09f1fb20af4858513f8e0e1c1489ec0651cb701a40e24e598086042a014ce5b1cb200a40168ed69cb3396c73280331cb1396e0158031006e396a89dc1d10731) (ReplayFast.packedGroup 6 0x4be62fd92f8a5f7074c0c852f9818a472a97bc11709b54bd61518024a5e709448ee52f18296053401252ef8e5a1d242ab52ed869e4aaa3e5c7e70f954bae0a791dca5d3041c0ca52e78d6a0d4c36c52e58e4a0d9c95552e39e0a3bec20f8efea5c31f2421e52df849a40b296ec22f23514b6e0e991daa5b319d438e52d787f64b56300843ca5a71b141a292d18c821c72144c60105114b3e0249160a59b16dc965c73f0ee54b268a98456a58f00d405652c5a58a10ac211906aa58b41c42109082a5871b241a351b38e5a46cc2ac52c184a24a140da91dca57f030c2fe91caa46b071c958835d24694af63ad87f70aa54aee06180dca5731e443fc8552a56f1d0c95ac7f10aa54ace0248140a563149c3918556a55f176c12e52ad83a21cc42ac47418a9a1d0293cc72524f14aae0e680a524cd4aa6392839b0d66479a953c109020e0092952c7df09994a8e14a829b0c1a0982950c16f0ec61fcc2a9529f8eee1ec294ed15b0ab14a6e8ce8758a53306ec0a052978d720fec275529582320c02949c0c7087d4a463658504a51f0f24335810f099948d635a85270e4648d2946c11505fd4a2e0619266a513010c05b52678736499c06e52878d8a054c1548348a50717f4941528584a20a62941d26f24ae1872940c6d90ed31da4419527f82921ae419a527d8e620744936527ba46a155a93cc39b23cf479c3ce52778b2e083a93ac1510a0549ce2fd843ca4e316841ef5251a4a21872937c1c924d149b6932926b8f461fe42ac52698e5e0e6a933c75d0f454996398839aa33346640b752638e620e6c930d18b0aad497e408861ea4bb41c42138f04a4b705bc8cc8556a4b317ec1e4843ea4af1e9440b52558e721ea2929c03f03e549469258558a49f1ad436c43f787920fda926c05f00fd13a60a386b3092213a2925c7f9102949263048298a48f184c14c428b8c020a2a922c5950b95490e06f875f0c3d1d963ad8764800b00143d652358db2487640d87f2a433456c06f520584423f1a8f3c81b0db147863d187f924491db63d7876ca2bb073c23b80a522ba155a02fc05d00be07128efc0070ed9474e0d38800a397037430e875f8ebe205a8d7c0c501bd468e303862aa31b12c47ab51838c120a5a8b1c0fb0c8e0ac289dc009002a042a72dc1df2409308e0218e5a85270e4c1494bd58af2458a41fc50b17a920f6333921c90770e448f048398726474a41bc3ed23cd05ae0e5816a905f077c91a482d870e4632414c5452431208e01791ca8d7b1af48c1478381121e0a409c38d23bd20161c391ae8ff70e848d147ef874620121cec38707390a261c68288849f07641274409874a10223ecc1cd1845155e2a1855687a30e8c1e842eb87160baa0fec1d703f907ee0eb81fa85170e341454405874a10123d3c38722750e661c38398872f0e1c1cb4395870e0e521dcc3a107710ef61d083bc89330e9c24c43cf87460f3a275c54509d510f62a4843c8f4b1e9c3d2475f8f4e1d7a0d3c7fb034d1f463fd87d88ecf1fec3b347998ff61f423aec7fb0eb91dde3cc87768eaf1e643ab47518f321d42003c7ef000d1d563f787549023204c40847cf90261f3a3c4c8130f111f5e41187d68fbf208c3ef47b990461ee240dc82f10591f9e41787e68f8b20bc3e24795905e1e523b7c8370edd1d0e41b87428fcb20dc3f247db906e1f6a3e4c8370f911e4e41b87928f1b20dc3c6480b9016206a3f6c80b0fd9158e41485628e7320a439c47d390521f4a37ec83d0df920d641c86fc900320fc37e47ff90761bf23b7c8350df9158e3ff85628edb20042b141a78ede069a3b5c76d034d1d0e3b581a6800f1d0c003473d8e7a001a39cc739000d0cce1c48332866b0e2419a44e98a8a13a2264c5470991132e2a384ca899b151c266443b8a9210ea21fc549087d101e1d2840689370e9c24d45558a8615522a8c5430aa1154e2a18552a45f152c917522583a24892920c22d2441485e1c7921687870ea41e151678a96459a8fac1df23e90f161d483c49893078462451eb871e47aa8fbc3af23ed46862d091a083eb07740fa41ed83ba07b28d6c1cf235946263989188a38b174c8e2519f875a467a8d2c647234946461d69190a2df0e848b7516b83c645aa8c3c389230d464e1d69192a2fb0e8c8be5169872645a2076c38f01d9310e2998c42852f0e4c14b429d87260a720f9c1dd03e507be0ee81ee88af153c22b425b83c2096a12fc1e104bd09760f0825c89fb152c27e43bf87520efa20bc3ad082d10461d68410881f0eb42074bc583c62f12228c54f08a1113e2a7844e88ab153c22a42fd87220bf2180c39106010c0e1c8830289430ebc2504349871e0d221a1c38f06850d061c783408423077c108420d83be0832109c1df042509860f082608557078c15542af83c60aba254c3af0951128e1d784a28417077c10543df87560f7a26dc54d09b50bee1c882fa85ff0e4417f42b383c60aca156c1e305590ac60f182b084c7078413143e187560f821eec3ab07b90f661d583d887b70eac1ed4413875a104a20ac3ad0829129e1d784a68a0b152c28245018a96140227fc54b09fd140e2a58502a2a70eb48a9522d875648b2913c31f244d47ce1d791f2a3b307848ec51c183ba47028bfc1e322fd45c61c89170808f011c1e0404b80960f0291fc6090c5548f628f9202a477)) (q (ReplayFast.packedGroup 6 0x347614085db04c5345631385c487fb0efc6c68d1d07fa47b41158db887fb077c1c8839307fa3d32684c229005e4f821fecd751c164fb41fe8d0904f60ad468743fd9c164fb49e983fd1bd209ec15a8e1887fb4fb46da8dc31bea35d46eb82151c16076c13e802f27a6345469d83b907764acc1fe8d3e9a7700bc9f243fd80ae162401783a127de1a0432f862d0c7601dc69d874b09561cec2b183cf07fa10d472253ef805e20da69fcd3f27331a1c41b52b380ae162401793d31a2a4acc8ea85b50d021a1c30b80770e961d4439d87b1079e0ee421a845f0856108472284891c9d39161c883930cbe198c2b3856d0426004c20986ed1c894ace017874f100d47b60ef839107263d3272bc781049d34561f283f31a2938f695991609c1735d47054e338aca17d2705ce0b045638c68b081bd035e4aca705c3910726082c00480be9beb382c6fa4e1584e64ef2705c1df07220e4c1158f4c9beb382c718857f1cae0e3c70793ed1bea0ad4711827b2739382e2bd8dc29aeb08b49cc4d1d877e3474705857d0af635d2705ce310b06361268ec3bf1a3a36326fdc5650bdd37de32d856d0bdd1e169cb8785102537b62ec91929bcb1bb432d4dab8d4a4eba6d4c56d0cb934769f68d1d1aea37949f782bd056e38cc70a8dff0dde37ea68ecd1d1ad1354e31d91ec9a3b0e3c01d93f31b520af416182b71a3a37b46fb8d5306fa099413a827f03d21dd43aa838f06fa09941bf815d1a8e063409c8e0b1b5634bc21593b49bf70e441c986610cc6159c190820c9bef1bbc6a9cdfb0272354a6f6cd630272384268ec3910726085410693990ace37b472b82271a3937b66f68e231be31bbc3304ded844e34126d4d3ed27a637dc71e8df51b52085411393991a1136a66d4803b1bda07a26d4c38f04ca4ef46d48267273a37826f6c3e50eea1dcc3d7873f07764e9c340865f0cc618ec3768ded095637c29f9d3ed27e30b146da53ef9aea0b146f253d5871e0e441c9820b041a00549ea53ed871e0e441c993eb855a0aac2b38015042538f61c783911bd24ee471e53e98d02197a9f3d3e107711d3e02b874ea7cb015c9f053e38bca026c13153e18f621d4403b53df994e07a23a7c74f00ed4f762e98404a7b700341e053d989c62c3a9ebc39107261eec1198db8a7ab159c1594ca7905601da3b8c7710e761fba53fca7f1536329c2308a82a7a70e441c993d18b4201b410953cf8bb246429e6c013016d4f2e04287750eaa02b29e4c4ed23214f1e03183de880f02242e98406a78b18ec32d53c3871e0e449e0c0fb0c8e0aca9dfc5d90bdd4eae1c7839327554ef61c78393255d4eee0de81af02814ee631e82aca76f09f40fa53b5810602b29d9c27b22c14ec60c58e58a75f1bb433153ad8de60dfa9d5c08f04b54ea602b83d0a74f0f942c491d4a74b04dc11f53a3899e4e862ca83dea73f00340f9539d8dde0df29cdd15b26fd4e661c8839300c2082a9cbc5fd0c394e561b18804a7270e2435a876ea7230d641b18c3ca71f0d4c087866b05420c1c17488050f1a1e6a933c1cd24cd4a7e94f81e8a71b159c1ee849ea71707840ef8296893f127c26d52d18c8a4b429c4cf7b21aa0b6c7ec5323804a48ac99153878146071c0b752d58bfa11fc30f47e1818e4b523edc0c50fc21f6c3e787f1087e1bdc9bf43b780aa00bc03b874d076d4e160ad86cb0a014cc63919330a3bb0dd48ee53838a160fec22e9124a7031cc49bf513f8e0644fc14d52ff839e11ac97f537f839e11f42ac42eb8cd6043c17547978f1e1e5a9bec52f25014dee83d83e720e54de61118fc6a5030d7494053779d2641541138fb6a6eb146c28a8ceca33346642aa53738a1a149c56953718242136a93dc6b324f503e6333868a81eb03e407a81c4a6df148c292850b164d4db629185250a3a2c7a9b5c009002602f29b4c38f029e07129b3c14f068d4d9636286c90aed4c5612f860b26294d8e30980d108a94d861348d68a6bf3ee477c826920594ca60879328a6bb0d3c93fc24d24fd4d6e9999144a4cb09341a786b9029249949acc33526af1e543ce5355811e4d4e2ed825ea5d70ddc975535183a24992554ca97155233742398cb8952f29fc54b847d194129fe22e847708de29fa9a7c14f23d529ae1838a6aa69b18f432f51b1839a46c4397919d0f360e729a5c0a3257d4d2605181c708ee4d1e9589345a2b60372979c14f25e54be639681cf25f14d0e066820905354a760e7929d01bd4ce699c815505554d0602a81fca65b184c996533f852a06ec1815339a2fe4ce4156533d8d661b6299dc2c51d494ce63228500a66f1f3c3fb53358542461a999c0ef05554cc62aa921d0dad49ee391927aa65f48ac14d44ff875e0eb427f532d81a20a6a995c63d237d4ca633582e8a54b19540818fa28f9b4a943e6532782aa07123b4c76902dd4a060a286b5250205ba992c7690dad4c8e1298298a64306d4281531f83fe0a5c14a871103760c0298ec1f90612400a923c0d1248d02a6054931b8eae1ec298cc73f0f554b4e1c792d2a62f48742aa53158bca1dfa989c06b09ae16741ef53118ec605ba931c1d124c54c3e2b6865ea5eb095497a530d807e4582743c7df0fe939e67678e7904363a1a985c5572613456c95d530783a6065a982c7e70fe54c0e1cd816f26031d9c3d152ff818a037297ec5db0be5) (ReplayFast.packedGroup 6 0xbc67b85870ab6157c2a0942f0cc6518c25980e707761ea43d887d30ec21d4424c849b020a051c0288215044e169c2d485d119de17b40f7405180f201dc0e3805300a21dac26654838b12162c0df854d0e26153c2d28e21290651b4a1a91e11a92174415b8deb245a0c04a40c80d1b2150d6038945ea63316242c58585263252047108deb059e0f142e84deb8b12162c2d2805923c2352469285d1056e0b246f594351c35520e2d282d105a651faa40cdf30b0a4c642c4858b290651b4352865f0c7a37ac1619480a90716242c582db290317446cc822b238133e625e84b328da50bca314cf78a9a153c67c922d19ed51fe8f085d0a8fb36649fbc23100c24fdaa3cce1b245a3652a3bcdeb245a3642a31c54d0a9e367c9168e38a8bf03fc8fe51f5845a47d298cc54d0a9e0f62681c54d0a9e345c9168d029c4315342a78e03245a364a692c54d0a9e3492653c02d194d38362b685f49be704e46a445d18a9a153c2e84ca9995235aa6f7c08f04bd35ae8f08d6a995335246549319289e04e470682b7059237cca1a8e209953352402c8d291bde32a42a593cf1b9537bea1581391c120adc1648def1c3e50d607781891cb150b61138d069953138c2a58ca9196a147464d4ddf9bbe0adc1648de29bbf37f415e8dde8f6f1d443db54098956107ca04531b8096352298cc0591a51478602c93b71a51391e98c91d480b3508c02c4d5d8906357202cc0591c8e35228bbc54b284d391ea2794589af3120c7154d61886e517a684c3bd263602b267ac3f30ff533962c58055044207ea667c57d22ed2c662be81e88eaf06342a594448d0b0fcc68446838cd21dba318c5db04c117462c5858909cb359c9168d788993074439891e107390ffe98d83b8879f152ca30946283b71bcca1640599bb2391ca3b8d611ab6333c6b28d611aae02740d881b9032601646b28d611aae12dc211854b19890166a3d84b70af200d4a1a87ad10161ec43ab87a90e76108c04283a519ea15342a0854b09c613946af83af234a35340ed863128f21a0c34285630ba20ffc40087e31632132426583e500b20f3a58cc54d0a9e33942878b18a8f715342a7858b0b1235149168d58a8f318c432b86cf0da2146c6aa80ad04ca0e12667c4230a9a152c2a794571abe138ca3c8d59199e33041e48c9aa8f315342a79432a8ef391ca2c43cd892e0f3439c529d88d6031494e54758a9a153c2c5858928e7365c9168e26a8db15342a78da5245a38faa2cc7050e265162a35c273259d502e2a6854f0b1616246d0922d1c75391ea35804b1baa391c386946d281651c2a34c54b0a2a51a2a38d42f1ba1502e255940aa8db108ca17809d0e1a06c40dc854b1c5a138ca058cd30a3e148466c946d161d51be2ed85f09c8f50bc04e8e431c8e38a421584ab036206e42a58cc5198e14342878ccd161651b63778196a8d750bc04e81b10372152c6b08d5b0326357c271946b163612ac6ab945587865152a35cd5b1ac250bc6af84e308461c34a05854b28d3148466940e989c603a2a33c63d28cb03bc15847ff90421ffaa31c047036206e42a5804b285951863788534a8bf016c2c783cea8bb153c242520ba4161a323b5c7df0ed5516e03186a8a8b304e43579214a8af152c2a693dba7b6128aa2ad1fd28a71a9490a54518a9a153ca0e544f8dda512aa26c567055d512e2a58534a893152c2a7809b0bca105aa23c63d05615116378853aa88720341a254418a96153c208800b078150fe37b8556a87b2084346543ba84a4edc0c954398a9a152ca14543780764a7c1de543588560ef2144c0c7051146ee8dd8104a4bf497c1ce524ba496187a92fd25f0f4150ce1ed8009078150c63768534a85715342a5942aa85f18ec8f9542d832214daa15c0f1094550a61d791a4a84f1bcc8ba4d3384f607ba692cd33245a3492a12c27b259d508e2a5854f28431764207541f8a961bcc29a541d80c60f6a36dc7230db5506e58f850d16355066365815b068d4b8e96292e29eb73b647ad84211ead505e0ef81dd048149c60369270a82b482c34551798e6a45e2a09c31b0601504698c85b49ce70bb48a582ae9ccb39cc16282c71cc939ce73482db1ce5345631385ef0aca175c2ea86971a29502e24785072815503e3799406a81b1afc27e540b89fa138c2118cc4a813138c66254078bb609d42fa54058bb2104aa01c5e50829500609e812d03894ffe29a81510a7d4ff629a853f27f7054428253f98b120fb402b83cea7ef0bb410853f58ef61cf29f9c2ed055d4dc633e93709a97010c0858d2b803602f2002c0050779348600d80b88c6b352c6b48de90c6a34ac1618d20a6071a948de52b38d42197a6b1c1c9260518d66da92b3058a0b0c6b140e981d218d424d4d4b9b7a35a46f48d4aa7df17642fa4d4b85aa0af46a553ed80aa01da9ebc6a50cbd209e3d28826a7a70da45e452b3871e1bbc9594f4d8e8e1ec26f4cde91e9a35a29dcc44109094ace13f837ca3db09c49d54f4da76e349a6f4ce0b1bd2351a722c013017138661c783912771382e1c78391266537d6006801b016d37a61c7839105b60ab431e8dda9b1b01d48f185b48f6b16242da44058f6a10126bac63b23d11eee1c783931a390ff66c683fd27ae0e441c987bb045e35a415b93ed1b691d368bd874d077534fe01783bb0e9a01d269dc6270919))) (q (q (ReplayFast.packedGroup 6 0xf942d28ca9092b00bc02983e50af600dc3a643d18b4a33f468082cf00b104160ea94710806014c1f2857b076201442d291e10abe00dc01c80e707761ec43d587610ea21cfc8bd85b719fa1a048de84e502c604120eac09f076208a41e8809f044a51c4201805307ca15ec2d28d2300b200c401b80e707761ec43b08101820a152c0ae944503a9027e6dd81391a9200dc01c805307ca15ec1dd87b10ec251c407386a50202027c10a8105027e100c8de942d1a6607521e7c26f0531075669181631b050406a388dbb0272352407380370d4a027c10a840300a60f941d885a7007215ec1dd87b10ec204146e08161057e34b204fcdbb079e0ec435281391a920b54161809f020234449958d0a813f0f3c01d857b00a60f9409c8d49006e0eec3d8877703d21ea4a3880e703aa100c1d180571a7e1ce404f8d28879f100c02983e50af60ec42d283cf1a4647842af803700721d3467e43cf87620f3c6b884950abe343224ac5a5286a01621e7c05307ca15ec2d28059006200dc1dd87b10ea2125409f83ce892b014c1f280510af6169402c8031006e0eec3d5873f0b6e16d43d887510f5251c4073864b07620e8c2af822b22f633cc24a87270a9a15042a78b93173617ec26287ff01f112563e9863309361adc46485628927120c7254403a8e2014c1f285a51952014c1f293b70806124ca278d828927152c9e785871af5100e9db8403092650b2080c1011b6d124e1128dbb07621a940808494880700e402983e50af600dc1dd87ab0e7e1eb43f683b100a2152c2db85b50d02185c9e785d1080618f432e86cf0dda124c16782d527ca37f40808d10892735ec6c1849309c6107c29845d1a37e1bbc13f856d0be112561618db68927360c0b28d728807100c6b682d51bc5100e16182bf1ae50f462af8d06879f45ec68043b18b4a0ec46a491e11ace0f3c6d282d10272364a1e7c1bf0e2604e46c98301056e52021d8c4931b4a0f3c31693e90806365c2bd803700a60f941e784931b4a16941d883bb0f561cfc1e88d9f0a9a152c9d385d119ce125467545d1837e1c4c3528d9306020c2461443cf806e014c2018d9707ca16941d8857b07761ea43e983cf07a2367c24d87b10ec2152c082815d0ba21f4429c8da08fa300dc02984031b2e0f942d283b10af60eec3d487d3079e0f446cf849b092636942e886ed1b41174601b850f0a32331a249c03700a6100c6cb83e50b4a0ec42bd83bb0f521f4c1e88d9f079e18bc24d82db05b2124c6b38d950ba2366c27186f31b41124e1e88d9f0806124c6cb45d1806e014c2018d9707ca16941d8857b07761ea41d180510a96153ca248d8b03b2158c2e7827b082e002c8b044938a9614d46d094090925161e2a584e3083e326a249d4231b35100e01b80530a9e51746ce83e92882366c21b8ca487a315342a583af234a3644a1782c71b490f3e2a6854b01ce03946cf94291b210ec601c803b23c2359a080c2310b4d00de029810107620f3c16a82cf07a2380409f803687a350bc25c84b31ca2387c9818e08806f50bc01b857d1c5a344c70b84af044e20dc717868123790f3e0808dc50762040407f854d0a9612f490483af234a0b0c6fc43b182020ec41e783d11aee12f46c443d181fe15342a583d1092612f490484031b49124e2a6854b1b2e38b4201c22b273e128a1e8c0ff037e1534389854b0806365c1e88e2c880703fc0df854d0e26152c25e92091b4a0f461d791a523e647f417f856723e90f3e1d88101285e38b46c08d9f079e157ca2f43cfa85e12e46d58e508763040425984af096a35dc6cb8e351c5e157c6d5945e82030f0c029854d0a960f142c3804727b6040468c84b5079e347a080c0ff005251041d881011b0212d4a2a8d888203015c1f68507074601440ea857d044e45ec41b874b0ea21a0439d880927f20f442da86670e4e0b6c16a82cf02021a2c39c88250fa212fc2498563080639248de8e1c8b0f515c07f94550b0e395425a8e508b0f12ec2578e5289cb346c071c02b22f501e61158d3280a7169403c84e523c2014c1e28cf90ba1014e03c84e5078a17441d080e31a06208c3d5873f0f621d846778d990b4a01e427291e100a600ac07f91fd020a08ac67b946d05b234cc2c34cf78b4a01e427291e119ee07cc0228d2502c2058c2c391bd1c7533de0718d0307e6014434086a523aa08a47104cef8a9e15349168d8e89cb15342a784e480f301e4a3685a528b216a616d8d4880f3169403c80591a92349409c85a91c4101e667782c300f133be1678e210d4a0b5499585868ed70ddc37a45d18a9a153ca3945a980860b2415b858700f20624077810a80a7039c072805328c6191c03c45a785da0c8a2c3c54d0a9e51e2071d4511b8d014e2a6854b01c6039c254946280a316142c5858900a2340ca2d85871a92169c03c8053027238822d3c5850b1616240288d0328b6161c2d38deb1c41169ea2d947c8b0f162c2c480511a0616146cc85870abe17422c3c2c3059e01e49fb8e208abf08b492940538b4a0adc15c947e80a3520c6f985890b16014ca36931928ea0fcc0178cf70b0e156c2af85410a9612f416383bb0f521ec43d687d30ec21d4440580792872518c0738499020a126c0ae814700a216a432b86cf0a3614eca0540798a9a153ca3b40538b12162ca41813928f61a9498c947507e6) (ReplayFast.packedGroup 6 0x522e0d98348a913077c0f182fca90f177c6f748358fce20d2a42c5910b8d520e2c885c4a90317542f945d18c1e1742a3fc36f158d51f6329810301463b8a9bcc20100dd23f6183937891cf0ebc1d588fd26e2239a485c1e3075e191c2bb49099212242c2bb4905920624142bb547b8b5616c45a253958c76197a930c1d10e62148c9308313272951d63919474a8f305440c94d3f81de34faa3bc0d30389505639486530a3a50529f2c1d106c24f92055c66901560a84346881f033e1e3468d54758a461542a39c6530ca22e82a38c1f91e9151b628e851f17e951a6049825e9c5f32f43298cb08f9738843e58e2e887f031c087843ea8c711742378c64a62f4c5c927468b9042206c328868a887f0f24335843ea8bf0d8c92c545997be51645fb845b17e151662379458a8b7434c86383e521792f7e5f18bdf08ba2f72a0ad4150aa151662318beaa8af0ecc21954558a6649d2a27c7290ab151160518ac8a883119c2398bea824304841814d8b88ee362a9c6c52501463cb27f6c10f0995023e04792a29cfb01c41214b9b8e522eba5c9cb93271a3fb47fe46f997363fe479f82c71fa105ce0b98e7c8d171b5437c868a8db7206c36d4fed858e0b6c7e947cd87c63fb221fc7cd087d50f66548ff6a86b149c1b49258a85b04fc357541b861e02aa7f5c3b30a563c8a654cca91fd5504e0d98302a817140c27e815523d14fde1af91e2a7cb14949f253e98e624f9693087a6a7b71cb42ac53a78e5a15429c6cb931e814de61b091e2823f047c109528ba51607129bac46323c54d5602b80750f694c9e396924b0ab14c8e5ff852317d93a9e1b092589d1f0484180476980761da2736c02d00763a3a06cd15b01b1399615783449b370da44024769a53e366a0cec1470ed24cf20b9c1e51cca39b41618ea682e305c40ce8172a437040c90d531b81462cea98ccce500da184c6734a658616299297cc06904214bce04880b8a5af08dc91052b182b60d22672c06d041d0bce03482f2811f032404747798b1633943bc85b49cfb399473e528b836a4a2c14a52a580d6135c1ef52978e3e1944345527b8ef207f25ded27b177a0c1c5ec4f4d9e9a0f42179c2f304214a2e19d809725454a0e1cc943d0f3d49ee18583151771023e0478294a3c707448f15259a44a462c3d351e38e6249ac3d34075a3c601d25fecbff0ca22ff2916c18f0175482e07a84a88d1b482c2ac40af83fe36aa055c6690d19000e0578003015547d60319108a3e71ab42e651d5968a2d1c2d58b38979347541b1834d179147565df835917b5469659b8b4906a62cd28bcc18b1a95302e32a8653181544fe07982aea23300f405c510796920d8c59b50fb80c60f7287bd411077142b65ba837115613fc602480be9fd32d245568369166d308e0ef8c229f4b4e2c99144958a121252767c50d24f51f6e23387da8f0b17f43c24ecb88da4be2760c72f25053afe0e6928a9cab14b49524ceb8b2233aa3f6c0f70fd91d360e5874c8b4f073c2d3416f8a1e05ba1e8c57b07a139461c791789c97143c9ba4e3b819a44fa717c0c725ad38860a492969c1f073495d4df388ca4962274c51509d1366e2c18d9a9a4b08d46924c37823a30da6f5c36524dd333e0168cce9b8f14aca344dab822a504a24fc675093d368e1ba92f29b43072c95848238742208a3d3c7310f4d33e601f8cf89b3f09dc9aa4d9d81fe4782621c54b18850ec61d88da29b3700ec1dc4d999b32366c4c083511155366e1a98369111936664b189a506ba22426cbc3e907de3fa26c9c37d070a363e0a7834899eb15ec67a4d8b970a11ac5c54d8389da10526b3d2a304b534fe024818d021534b6075810a9a4b1a849094d238b22164c38e4d1b8cd20ba2681c25128313406047808b053133f62ab9337087d33e611d80be99ef05442804cf380d60f6a0d5c1b30356064a677c01502364e32675c5d50aed339e2cc83dc9537019c0e24a8b95362a2c549846719852a2e23e846315152a56673847d08f611bc54a4ce799ce2a9c2388a9299cf11fc2398cda986f08141804b2384524de2590cc3708ce30aa21dc0c508d610ea464cce711922c8c1f68b209193339c4648ec107d23b12673cceb1646339c5904ceb91923afa673cb2307ea43da590cb21220d2c8e1f88b2299530f941f78ff097372e6c16182db21552e6e7cd82c51edd2e4e5c990ad05b63dc25c9c2c505863e92591c3f307ce4462590c3f507d643ea464c8c91d9e0f9476348c987de0f8c765482d8476494a412c3fd0436085c70747ff87fa086468247ed837206dc3e8d2d105611d860ef83ab0b42465a3a6c50f0aa91ade2f2809b0a661052319cf991fea0b6c89945d18c1615da2d3c0c309024d148d645878e6220b2298c08f04c113962a5932682df051c0b7449590524c142a9416f839605ba201c2db058e35b21e8c3e5247107562a6854b161a2c842858b22820318f432e405980b2371498d80ff28a9027ea0d8b1c80b31694201809f0202075411283d11ae6348c165805887a308a41d885a507a247820eac101013e0ec42d281d523c212541e8c55f059634420eac101013e100c2d281d500b2348c1648d3083ab0b3c082c2cb1ae5040604f840303aa041427283d10a62041404f94710806014c1f2857b006e00e407383bb0f621d8416781008a6304dc6a444e580a6)) (q (ReplayFast.packedGroup 6 0x103a0d1c79f0f361e3c3c981a305d154363958c8f83a2323aa85c1150605542614487e10f321e2a02cc0591bb1541e2e195058e6e18aaa81c5950b9153760b181671ea9516e5588b7506ba2d72842cf0704d240d2839d0731e0e10848425455a8b6537486183e3219549960e89264907b142441e52938c024a4a677c67519dd3a3e35f945499cb19f4747449f8b42339208dc11b093d4d3e1bb934e879b0e8c1e64b55a0aa41241f2904a86232d54a81831118fd540e186831918690c461888c1caa0320ec6165491a01a085c7e34c2da92230b4188831918354c662cd9318985b30b41868c6ea9ff18842c854fd8436400aa7dc42b084a3c42a7cc425083641aaa7bca09142a12444fe54f58bba103aa79cb7f16fa11d45bb54f180c6339a903c3e307de43aa8c6c06129d53c9e20f8f2699d314642928ce88e9311d43a4503984d240e2790c4b51e413ff67fe918d240d53be214842b20d953b6a768f65096e3d5aa76c4bb097241d29d3cfc1211a086c80447498e5a1d249d34b4f8b360832557cb4f06a22abaa48cb6b17020c3c5a953dd9f5e535a92bce9320aa0884801522f9796161c5f14e6396d6161c5be4e5d9cc6087c72e4b55971e2db41878b54a40b2dac59c83651565406e7d792689fbb415482483f31d253ebe92b94909f5302249ee4f7da45e50127a0cf4904323d02744cf771f0612c47be4e7b844639fa73acfa91d1239ec737821f1ce93a267d78225042e3a227d7d2051d613ea67d48229043a088c7d74fa9a0363ea41108fdca037089c10c901aa9d7166c107520584363a0a86cd205097a12cc86c5205a18a12d485f4e85a21a3a8c7428e70a21b44349028fa6a21b089c10c900ca03f3a8c1128e709ffb481c25a84bd20dd34ae0068d2a9d0b089c10d8e7e9cef3ff475e8e7704363a127fecffd1fca08847d54ffd8432089c80f4f419e9208847fe910d1e815396a72906d29d63a5aa72d4e529d60f8c74c54e5a9ca3a72a75c3eb07e241a2a74cb7908ba2df2950c1cb254151c6a388e9d211a0fcc8365471a8e20fbc1fa8e96a8e33a8c1f89072a6f74dec7518e9907ca3a5a9bdd37b07da0fcc83452f796ee2dfc22f8b78a04f4bdc26f48cb9196235445d8883204622da75aceb5045208748134eb5a1a6088480c4e79a1a640641108eac970b3ad473c446588ca2e127fbd0bd1d5a0fcc8694ce18b6216bc6704fad984a3264a388c109d6b3ad411082271f593ad67fb8219204d111e2238ebd1d6a0fbc75c4447888e0fd41f990e0888f43941f890f083e3111c0f854e781ce4fd253cc64714f153961f39076a9c725fc4bb894129c30c3c2c3526ba092412c1f38e92a0f75384935907307c641eaa70d06d20ee0f948464c6d98da538463d847b18c5538623a847118d5537e2878cc4a9bb516c1f783e9217149463969250a9b703d4251525188ea4942a6cc5ab0c3d3e767ce84b11f1d535e397839c8ed3160c3b454918e5e18728c6d18d1ebd49ae1f483ef20d1323e935918898fb1cb49284c6d98fa31b42378c8ea4db1cc4936461b8e5e186a8f5d217292247aaa60c1552981346e0f5807d04910cce68d81a383460cca92dc1cf24b54cc6327851f266153561ac8c3ea4b7028c92d4c6588d6319253dc1e103ba0a020fec36f14f5016e02d81fca9a70d5c1ac8afa94630d841a68a30906b00f405b48278a2220d207cc82701f14a5e16a8f9a903f207c94b544f839e513aa68c1d10ab1533e40d86d2a99b0924120807b04254f9639893e481b303642ab4a7981f6129a535ceb307ce4312532ca6b14ca29e2535c31514d5532e53f8a8b14f94a0e334830f250533f63918cfca9931884a41468d839e1ca423e868c947b0d8c1b08a3c82e31d9c0b8549f801e007405b53cd80124f32980d301293e26bc23789c6a98f0f943da4c3d86ae30f298bc527262d53162d58b92a987143c63c50aba1560af47fc50a39fc2428c16290f2988f16641f04af78c7a0aba574cae9188e0d5c57b52838e564a0aa60c53f0a0532561b78c94a97f16641ec50a1857e4282a5ed0b71eea0b1c84e4aed869a0d841b18aeca9770c5461654b98c9e444aa4fc46308ba26aa980c9d713d6116c4dd4e558a5e146c669416983920d84a4f930102d12cbe1b08363165d32166428c931caa2bd2574c361069a2ba2a31c7190e161c5c3819462a96f17742095139a22644e41f29120a23f447c1f391109b17023404581c4948f362ca5b8a46a5171c6438b828f05224a2a8b9c7190e2e5294a349172a96f117452254b59496118c523433781ee0cdc15554b380ce0f72a58c525170d52be04b81c4a8c747c410940bd82ea02f29bac35f26e931ce641946318e6118c6314c83990631ec22d8c6aa95b266ca318988a95706d41a454a983c2078c4ca92b112c5529e0868302a4b7149492d54a58bbe0972951c013019a4a8a99fc1e103be078c99f54a391e623c42bb42eb83f20baaa50c463079252842ac45918b221722a50d3372525527e0e483610731527637685f4a937077c0ee823ea93312743245497839e11ac2ac545f8a3e517a753c3151d4d522e2b3856d0c2920d62a48e210d7220d272dc7190e161c5c38892111cb607840f1948aa92b0d841a68ac4a92719748a2411d85fe0bf408e820ea923055c12f548ba9160c0aa47c361179552360a28357236d) (ReplayFast.packedGroup 6 0xa6aaf2c6e90dc21c72af1c275070957862209404abbf555c25355dd862a478a91bc373246d34760c8814f1a39576ea1a8ab2abb32ad4a1a8b908cfb167433e93c6abaf1b8c7195199828a14941ad80a723312c6e28585250a3a2c6aaeac52907664412366c4ef0d993cf6291851d1741366e30394f083cb3cf40f246db8a4e366c1b486db0f39574e2ea85d70e39574628f8b90ab9f50d451654779b1651da94fc583253d51163049444ab9b47442bb85db0531572e99694b70f8e0a5aae4c63b094d1036065840cab8f19642bb529f80764a7c1dd55c5a65a1f1aae1c36f18950ee621380350771570611b9252ab7f1cdcac254c1a98214ea12ec5db04b956f613a93529fa70afc7e955bb88c22e52adcc0352b6f15ec2c590f6a88b1cd43154def84e237ba99bc7010e2218aa12ec63104ba024c14d440d881a1dfa623c607188d37ce0628df3266e38129cbc5db04ee14c297cc479272d3fbe08a92f8824319f40904e47a08a0b0c7b24cf587e6391c67a41e583ca3fba055c5ab01554cd636483488f2f0d6415093350f2e4ca252bd44514ad13c62f084f108291046a019247082156d631d84ed094d56ce16282d705b63da27b9cf7305860b548534f739f160af47b955b183fe0a6aad7c6a11ff954ee339953aa94b14842c3534b838e4d2a937c35124dd067628d819c87ab181c1ea845484b7096c06594a4ab5b15b433055ab95da534c57053ad871e06bc0db827b06f637fc1be52d9831a4eb291dd1ed0c694276150909c8fd3016431c47cf8a9a4b62275c5670b950686236901a81d70fec35c81491c4213ac3f481a10f9e10f2070c0eb0216049c91d40db81b6068407040ab8e5a11ec05555a98a160fec275c557260a13aa9acc35124de05149ac525b88ee496a927c2c71f911c86390924eab4f350c2018d88ab4b159c330433386b20ccaa57c25b012652baad1c21704323a4a73dce7b2005492e2fe872d1c0a1204925555389de1282744d0d91d113eb67d68b768cab1954aa955a19312261c01250e58e22463418050e18bb2105286fd0e521c20fa486f559f860e3092acec5c10aed566e3848344a15315c42fa43ff8ad617120f2c1e51e7a42a41618f9080070fbc21383ff000556662b585c6ab2f15c42f755958ade17baac9c5650b8954c60f09530a7eb4bc40c841fba7ea07eaac8c2752779563e35085ca8fdb04541c8871d06060cfc3f6443f8c0210faac6c30d03f2400aa6ed4dd1db2059477c558b961633342938cc68e7307640418738903f15342a79582815302a43fd468b8e4a0c54402879f0d161e723c6c0e7096a18bc24d433386160a8433486b5103e1e343c98332ab13127c0688fceab0f38148c594d68fcf144c41447dd8fce1f72308c3930c221c72ac2d2110c5546660e59198ab0716541ec415582b20552048c03d012156060ad86cb06894e1e31d8660a64b4c949c34cb7950611e465b415582aa0092abfc1b5089214128f3d1e7073155f622784510e2206ec26d557b836a1412990c6bf0a094a4622784510e164c82671c15b25211956329865519c555e636186c70aed55de303877eaaeb1764ab9c099082955c62c986750aed2a2e2398a9e94ff2a2c53f556f8aca17ca048c0910049532e04580910efd3a1e13993528d0b0154342404d809a4582266d3db1d0e13329f4c1d127d129fea658a7f193a11ac64b54a5a94a4f8c3bf556d8cb21742ab5c3910ce61c72ab4c5e90aed559e3049506aacb176c2fa54038136500a7e7c06d1f9d558e2de85769a4300346905561801e007405c513da27a084a79ecf3d05b60b147b5555f808e012c0c95445814a51127e7c5a107b93cf679e82c71f9d553e30491692a9e0a5aaaec5650b95556e96882ac9c5f38bc32a8651195d5566aac8a010ca628aaaacc6550ca227faaabc6430c7e1c72aaac6750e3a190c26d5553999a1944665522d84fe48b2aa8d4050f8e3cce06482989e573cac7998f2528123cc2aa7c0c904c1553611c81eea48b1ab492246398c7218dc38e554b8466484a1cec6a3237903e60e6872b01f20e72aa4c6c10691551e8c886c90bca0d1aaa2c1cd06ce0e6a145c1cd069e0e6a063c0c70515550e30081f910254b56337866d0aed1d7e23f872f0fb21d7c96a55418bd615daa9fc737246219b432c86ae8c3b17ec236861caa7b07fc98f82730481490e0e680c50e5e17ec2369242aa770c7c41d553986420902a7ec673015d381639681cf090215626ffc6f3032534be7028d2f084e37faa48c193013a18d2112d4fd2922089410f8fa6aa3f0f64a5f94738b3a1c729c8cd230b894336a8f85cc973f51cc5cf4c51a7223142535ca6b219954de938829b0c2652faa9ac109020e0e4c91581c5029a4a9aa99c1cd271d2e7e5cf8655176154c60ef829caa5f003c00b807eaa5b073480d537980f64de2a95c35906c63102a94c1cd07353146638834d18a1536639394d8aa4f04540a055259b5217c2a91c63b09415486836908b09723d72a8fc23f0b2e1712a8ec5670b89546ea7285950b89455e8ab835f069a2f02479c8f317960d8c5f448f386be0db463848f191e223cc01254b38ace52caa76d4ed20e2426425e8f60aa3312e483755178aca17c2a8ac07f00ba018c22a54fda0aa53f47db406787be019c3bf551380c601faa88d071212212cc7b0550f8bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x36a057c7d90bda25941d583af127a27cc4e186092a0e28ac05785a528360fdc4b09371141902be30495071456270c1d483ab119218ac09f8701015e51541878960914711642358477113f25944e3485d8bda097a3e5c50b0f9510e64cd885d113e073c06c8917087246cc4cf44398046006400f80112b42217445189850872263a477c3ad075e4c8221cc99b0a0e227c0e785530fe61f1421c89a70bda23bc05294569147228c45ec3a9075a4b8a451c43912a2269a44fc459090211ac4cf8965131910e6451899f087211644b294ac8873266c4c485231146267c3918439113e22f44a287f310361b641a58ed1130925961d583ad2c052516a3a899a917b1b3c45e84e10a6922f64c489971336148c391889f0aa21fcc40d86d9075e0eb4671835912c9228e30b86cf2b29227e1d683af0d6a3e3a274c52703961c8c27493050aa910e64c4852f075a0ebc4cd87230396217405184772502155c4b287f319c61d8c87c439f873e10e4456489386d646da445c57300460abc9a74841ab663dca3dec13517251d9617a82108c9b0eb41d7896719c626da0b7c76502dd17fe4ac9371140d16ce42a937110dd163639485508ac7148428488452bfa21ca243c48714421cb451344878e4e1ca450e443d8666256221cc439144910ee4459371113d10e62878a1888630eb41d7940c885f11dc23089ea876b17ec63e439f873e146c2938a10873f229c28688a281b30364304848681b3266c42e8ed5131a262423083ad075e073c88885070862265c6718965073e269c39186b50aae1fcc40d80d91346263c32786d281b3036476a898d076a10e442e898908c2121c00c8011075610bc2e18985090a22f403f80731d8d10be24387371daa10b6242862a876b4444283885d1daa26344c48461039e0e7c4d387230aae1fc41d783ad0862265c6718965018a152467e9393076a264c1e48984876b0ed426e89a2876b0eac1d786690cce25149b88992873f0ebc1d68431132e338c4b283890a964444283885d039e3b544c6898908c2121c062854907261cd462186bf11261c740a2839f13461ca48cc85ed11dd0e7eab58671128a264c08792b681b34444283885d039e3b544c6898908c2031406c86f7087a1f2495a40d990ba3b544c6898908c2444428380c5039e1ef41cf842f0aae03643f887c91f2610ea1cfced5131a2174062898908c2073c88885070f7a10c44cb848710820eb41d780a311263a3c9fd89a7131e1ac439185570fe21fcc3e4881b087610f42c685ff0c2e0e7c1d683af085a1b4c1d983b50962193c32685632246200c31385b3224d10c6888850710ba073c76a898d1312118424380c509c20fec3de8431014a23bc3e1c5ed0a691ef63e187bd0f921fdca1f843ca2233b544c6848510ba2624230801f00220eb49c189972bfa224c05b938ca1f3265c1b7816e9f43142c0754f9387ce2612243c85d1daa26344cf846d1312121c4c28f930766263a7c9c3a920d93b563098ed49f1f25943598ce3132d1f6e1e487db251d3b561d583ad01a2115a768c1a32bfe581cb02961109be0ea41d583af1f423e3c76a8f931da2444425883e722353b461d483af1daa3e4c35691fb07520eac76890f907d6189c8824f9387520eacb054f8f803200447c785c300fd3e3e1d483ab227204dc1d483af1f26442c25a8f8e9f4315cc3304f9387560ebc7d083e5223612cc7c94fa1a26a12cc7d05611ac0a1374b06560f87560eb430384569da30eac1d784b122360f9c09b8ed0ac1b581c2b9865b075e0ea4b069559178d58362b9865b07520eac1d781371daa5564b05d12107ce444ab04c3a9075e124488583b313ad58162f696070ae615bc1d485692c1258144cd897713ae24141a783b321c558262f687351baa007c36092eb0dea4d4c3048e510ae61a4432f5605875258141d99070ac0b25ac4c488f72c0a2192b03d5fd2c0e284428889d6ac0f57f428e850913a55816398938123160a2aaffc1a3075a0ebc45395ff0a3e1424456940d1145580e303844eabff068caff801f075200441d68899016e4b1479156018e12409aaffc3b3113157f60a884feabf714a42888a18a2230ea41d591111d8643a61f690f89d770ea41d590e321d20f9c75d530787520eac1d692e326f626aa0d1c1a311354b6e2f688faa2ab15bc2f941a3834605444fb814f12de06d40a189f9131e21ac39881d10d7245544f1846b2b52272a8aac3ab075a115c3098607124a27f441f89ca92a3007c00885ed017120ce28589ca8f4f03448aa41a3a60e068c50087a706c6263a3d3c9f90ae6068c3308a0109fe27dc28690f50e46143435993b70db23f8c41982d10f4a1e9c4c741a38ae615bc0d1865f12a21b049b392db0dea09dc39a85f292a315cc0d1865f00460ac40e98195032e4edc09c9144834713fc4fb8573004657ec4a882af269e25bc35c81a2a6af4d5c8c341a3854213744c789f5060e0d344fc866b03461e9aafdc7330ae6008c339898f244e0ac4360936725b609dc6cf88fb06be074c08a953b1b820a4aafcc643094157de23a92eeabb357645c555f597ae4cb2af9cb37062a2d1aaf8c1d326d157beac48298a8f3074ca3c55ed8a5a2c42af5c3532661435686a8ff9059243caaf4ca9529e53f567ea82d71ee53f567ea8f4305823cda7eac2bf05b23f52af3d32d19ce) (ReplayFast.packedGroup 6 0x5c4500843d13fa187439381a311360ebc1d68ce313ee1d342c785451249163e075896f02e2280421e89fd0c3a1c9c0d183af075a338c4fb889b0a323a9c06c41a3834610e44928ed513f2278c0e885fb24a1068e1bb815d034627e428384750aa215168da886a887b05c450085ed0c3a10e439583af075a03ac4b78ce313ee23ec21e889b028e14641b2894510d510f647d843902e228041d783ad01d625bc67189f7003e15bc1bb92eb04be3b544f183fb075a0d7c82e417181d625bc30e871f0d9e0ebc1d68ce313ee145c4fc8535087a1d343f9881b02e24cf221ec5730d9e196c1d783ad01d625bc67189f70a2e55642a2417186d210e2075c43d0b1e18740b8871f01d6556436947cba5ce487491246d393f2148c35a86d310621fe46b14545913615bc1d483ad075e44ac88981a32bfa1084795827f0be910f63e581710c3a10e42a2843c8f970eac1d786d7a6e2137a2c7c61d02e2272c4eb84390a8b1ad40e895ea8877117c3ee87e68517141cafe95fa82e303ac0b888ad14020a2c29a960d13850a2e0758171115a0eac1d683af2c024fea0b8c0eb08761ad41ae828b08760d7435a80eb02ba163c29e86830ae6196c30e817108760d7430e871f13f2072c98b41718e3e0ea41d683af0c9e44ac89b91130dae10842598171106110ee075858f14321ae42a2843a8d071a0c297852b14011a0e4f0852d139517fe07f8ffc8b1f03ac1d583af10f915161a8843888770514075861d051610ec4fc8a2510ee14ac38f864f264910ee0a287290396496c98b8880851718744eb89e11396072c99840eb81d60ebc621861d0516229c44c889b108a11dc21d842f97265052145c0eb0862141c30e828b085e275c39481cb20521fcc3b1948c885f03ac47781b507560eb42a2845908a210bc43b845d10d115160758011075e310c011843902160a2c00f80eb00220ebc62180b70c3a15cc32f831527ca51f443b428b81d623bc0a1861d13f2272c435872906ae496a075c61d01d61514508828b0bda2402145c9d30e5221cc23b81cf0bfe156449687fd01b21e94145454581d615142c784388bff11dc0e7944f014a4c222c7c5b3244a1fc43f285ff1c42163c76a8683124a499496d46838c3a20f42f684c924060c3c1a788e68bff16cc30e83ab075e272c41e89cf26e2253418792590bda0d3c47b45b38a1220ca2c7c61d13c620f44a7830f0bda49641a788f88a8b03ac21c89d70a8a116430e872b0ae615bc2b48877131a17b497689048a8b187439589f90a2215cc2b7856912ca27ac71087eb0f4a17b4482828b10ed117e2488fec871317ec2fe894f1daa2442075c487071218741d583af01d6272c4eb89db0b1e274c432883d0a86142435c91ad0d06273a075c61d07560eb41d780eb1212117c4fe8a1d142a20f4504848d2af9117e07589091daa121c1c4861d08be151435c85b30bfe263c43b86fd08f22044a6c89ba8b671ae42a28ed5090e0e2430e83ab075a142c23a85510ff216cc40085f9091a113a2d9c6670cd2244441f85b288bf27dc508892d10e6147423a85fd126903ae243892101b21f2c2fd845f01d627dc50888730a3a24d60e792ee9243121c49080eb13ee284450a851d08ba074497747cb943a285449a845d0f95209e1d583af0cce19a44cd4683a6e21fc4341894c81d7209c285845d01d5209e1c4861d0bfe209c4fc49218df617ec50e8a1503a211740a495a89213121c1c4861d13c627ac4f789e7138e150c41e84750a121ae44a785510cd21fe440085fd1242538406c487dac023b0a30ec43910fa28844ee847713fe14740e785530fee187449c890914561c8c3ad87f310360ea41d683af1c1e4b9c4bf8ce30a6a4b12484c61d127221f4764856f0ae615a44848a2113ba11dc4ff851d039e154c3fb881108721cc497c89888c3b288406c87311daa27c443e8ec90ade15cc2b4890913ba11dc4ff851d039e154c3fb88110eb60ea41d683af0c3a4bfc9018a27013a4b8c2f68a2b0a6a0d4c67e4ec99442277423b89ff0a3a073c2a987f70eb6029495d89391daa4bfc4f84ec3875a0ebc28293ff09f9125e7618ec907ca3b4a1e5c3cb092e477a4c4c5ed144d1db62bd83d10b121db2057c8611daa036405789af137e03144c44f7390c211dc4d54ec788c611ec4f7474d8e521d3272bc3e51ead358e912843899fb338c4bf4b93862a10e2506d02b1f6e09a477b49f38e4655148c59496934f1804a5049a3863250d22ffc3ab075e199c33485fe931b0314061898c933f15bc2fa494f87560ebc4a7937113c916ce1d583af0b6524461d583af12224dc4494443b87560ebc33386690875266e501937112a9265ea6787f285d70c2417541a18bf606824c9cfb70ed241224c7c5fb0bfa26364f58ed512610fde06280c307ed26261fd9272930b21dc05189d692cf11e49a545a78146169a4b0c6b30e4a1b5a4a8c085084200cc2c182690ba60ef472b87a8928b02846b140e983721c72002c03b0b06107c00280e885fb19cc17e493d829e0d0248bc583286d228e671853c8f73160c0f4458f8bfa17ec1fbc91f1daa271a02dc58f00b502be0578ed5090902be0e78731114615643fb875b0fea20843dc80af00e2259445183f707520eac1d692ff29ca41fc836842113550fde1d483ab29ca26ba057c965015e46bc4e388f9014a)) (q (ReplayFast.packedGroup 6 0x10e42a880eb07520eac432891f0fb201c4039937b0b862312043c4390e6253443f881d124da150c0ed8265070e154400f856f07520eac1d683af07661474834906b20de41c426384910e86021c817826319c61f0a043c0870ba60cac1278745081113fe07583af09ba10e42a883a9075a281c4fc89d710ee0ecc0e6906f0922284467184ff11de14144bb8507144a1ac41a9927887ef189c9bd41db8b1a076c1fb84388b1b45540ed84390bfe16cc2c645ff887207442a8926d08b2118c237889e8b670d7c21c458f892237422c6c31311610fde18988d683b7267c0ed884d03b610e42a8887710ca0744237858e83b71544075801f075200441d580b907ee163409d813722aa170c83d84852c1e06d447781da8b1b154407583a9075645542e1937a87ef03ac2b783f70b1a170c2f943f78022007c05c83a9075a01c49718439039a15444eb83f7034648649c0458d8022007c05c93068ab315441d483ab075e3a7c83c83e720dd15462c68439015f26ec4d985b310c2073c0d1926d135602bc1b189c2815f21840e781a30e6215641d780af136e19346218550815f1b3c00f80230032004447887f10f9221840d180af123646d42f689be8b6721840e781a30b1f0d7c93644bf90c207340d187310ab212fc3fb89af0eb63b543ec891a8b1b03ac460831301b248a4a9d83091291154681188948a8b1cdc2e186ae897f03142359219292d121ead18e7a88bb1f6494d881288671c2c37a4431a2b61f62217c6730601068e23e8f7282e31c8c2aa40f98ca60c5407c416b805e4f9a075c16b01d618741d583ad075e05c44b589cb13ae10cc4d5889919c6051c2d9874d039614dc3f984df0ec64dc408b894d09b619a43808893034505c60b8816b01d625ac9a7857300460eac1d78486834710cc0a3817102d603ac4b586c113ae272c30e88f70b1e1bd432585ed241a16ac4ed417183461874218816b13ae10bc0b8843382d603ac1d683af12d6338c4e941718c3a05c40d1851f0b1a1fd4410872909c215cc32d816b0c3a0ea41d583af204e19944d585350d12169489c41a382d6272a0b8c16b1396068c22e81708863193c217c16b13c105c622c8171086615cc32d842f086e0f8c1d583ad075e137cabe89ae885f0eac1d7842f096e12c488d442f87560ebc88e84ab2241068e0b589d702d6068c4f084312bfa05c421984590ae6196c1d483ab075a0ebc28f9121178e44dc21b80ff085e2594abe94f7090221920d1c1a30a6910be1d589af07c60fc47ca81371d9905c60b580eb075a0ebc0b8816b0c3a10bc22c85730cb605ac1d483ab075a0ebc87e910f097e12444e3957d139d12fe0b589d288bb05ac07583ad075e228c4b544338ae6196c0b5861d07520eb4219842f220510ce2b9865b075a10c41d5911507c605ac4d5443182d61874217c64f13c10a2e4da84910c99068e0b580eb075a0ebc0b8cce312d505ae0b8816b08b225949804171834610bc0b881a30ae6197c145442f87520eb4835428b875a0ebc84083ad0962421a0d1c171085e141c0d18431051510be0b880eb075a0ebc21784e119c625dc22e843307661932219c3af01d6310c30e87290aa21fcc3e284330bda05aa219c3af075a338c44788eb014e10ca22ec3af085e0eac43e442f82e203ac30e8573075210bc25f864d08ba0ecc32d85352972286225fc16b085e3b540b880eb003e15bc25f897713760ecc2a285ff0a6e217497545ff93760eac00f83a900220ebcb048a0726e2222c45380b7130a3faa2a2c1710c3a15cc1d4865b0a6a52e451244bf82d610bcb0781b501820eac075861d003e00441d787290aa21fdc3ad845d0a6a409c26f870926e2267c45e809d016e12fc42c84c1839e037225fc57300460dcc732445d82d6583c0da83ab1daa15cc011801f0ade0ebc22e86c10bda097c1a484878dae0aba22ec3ab01d60ebc26f937129c610e2217c1710c3a15cc22e87290aa21fd43eb842f0cbe194c1d483af090e17fc2604487876626ba217c61d02e20fec413842e88bb28441fd89ea82d705c407583ad075e05ac4bd8ce3142a287424394f7091a0ea41d583ad075e55f44f7845d07f61a0c87f448782d628742438171075e0eb4075897b19c62854288861d0ca6151422c85510fea1f5c25f8683876626fa2a2c61d02e205ac075897b075e0eb46718a150a22194c1d48545221650c488745458c3a05c432985730cbe0eb41d79129083244ba145c6830a520a2c4564389a1763c4a0b5c17101d615cc1c4959502d610c44b985110cbe1f9a0b5c507071205c4075861d07520ebc3768ffd02d614dc2a2843912ee1b4c18784c882d703fc30e872701d60ebc62188ef12ee223c0a1847502d6028c42c438987121d24aca86ed2b2a1d2416e83af075a338c0b8857307523ff429b8bc5269d1d260b885730cbe0ebc1d68ce30fd50e261d783ad19c605c41c487490fba1fae0d187e787520ebc84c9091096241c23eec3a902e20ebc7fe83ad19c6008c008810b0a8b1874333817107520eb41d7818b08721514248906f210210847814545942211d42a247498ae6197a1c4c389075e0eb4671817107561f749b88a030a221d2450347dd87122554288874912b11b4e1d583af12e24dc44a0458f8c3a0d2c90d4545862a505221ec7090de9068e28e8511142105c64fc80eb12de) (ReplayFast.packedGroup 6 0x10e600886c50d92558a204c5150a5a148467843afa9ba488a1d6c0df0c0e033c06581c10a9e0ea434b85bd07be113c2f084148753181ca8241a39e3243bc0b18f8481bf00440d183a9075a1c2436386c32ac617d4365837f063e0c8406f80110c0e0344067820b088a168cab443ad8c0e1cdc0e0854f06550eae0e581c9038e29d21d4c6070e6e07042a786bf06571a6438e41a3834606d4010857509ba0ca417486bf23d21412194c1e303c21b2c1a442e9863e0ba44218891111a22ac444953311390ba619480cf01960ba2194c1c9038e216a174d49f1b320dfc18f832905d2028c77c432990a6216c43f8857271e21b20d1c6070e6e07042a7844303461a5c31542e98042003cad089cd12d2277c9c7894a81d703ac39891890f3e1e743c7881b05d224ec4af82eb14150ba629386d88347110c20586c30d7e1b2c1bf80de81d726944c3934910b5037e00886070e6e18ac2fa9563293e29ea06ccb8717222e2ca2f8b6c810f1cbc92f401f8afe0eea008c563003e004423d81a2803f007c2b180d901be021c07583a9075604dc09f94550d4220b49c441a388fe21da06cc08701d60ea41d5807111921ab419583e7217902be0e7802389024afa00fc02313f226ec04380eb0ae60ea41d583ad075e02bc08188a709ba281c00f813f21b21a843308e8f14221244864845d217d02be4dd808701d60ea41d583af003e04fc09b8e891ef23ddc35083e51f01007e4dd808701d60ea41d5801f1376004430b8087075215a446b85c90b5e120c4eb8ed5076648a4861858d1d89008e22c855880330fb485c40118872006400881a3010e03ac1d483ab003f0c849354019802203ac1d683af027e137400c8463143a338c204834d12f50066075813f0022068c04383a90756170c5aa4011834602bc07580190ad226fc2e1801104260c844dd8439048e01c425f401181d6068c4df80870046006400f801101b2559c22c82e911e24fdc4dd42e9937e03ac0d1956708b2036404385ed13860d8c8f189ba8347068c00c80af01d60ea400883ab00fe0ba44a4832907c71ab49bd4329810e3a4a174c011003201fc17481a3015e021c1948e930022006403f8569042203ac2b980230d4a0f8c06c891b03f20abc0f98e8b1cde0b1474043e3897e26ea194c011003201fc17480af0ad2084419484ff01d50ca6008801900fe021c1d483ab24d5037e04380eb07520eac46486ad1d52037c75542e991b6212446082e908b2119c4b288c685d3156446b41a3815e03ac26e83e311b622d446788cd11ae043c33585470716230404383ad075e21243ed81cf0346231cb0780c1036a231428e85530fea1fc43f987df0f1e1d0c40d845f05d2234c671850511de22e435888e106521c8c36c43e3803202bc2b482110aa215bc1f1858d81d60ea400883af0d4a1ab409c81f31e8115be4d9807310d50f8e1f1856393763dcc2acc439010e0e7a1f1c08700e60f8c43b886b03f2214406c84c90a0e158a2a8c94900e6215227fc0110d5a07cc74244c78a3a161a1f1c08707520eac80b83e720290e7e3988c8e8657021c1d483ab21720fc4863428b9d560f9475841db87ce0fcc86540df87c63ab2057c1db01d619cc18f92272a7610e41d583af26e2021c2b98023015e48a430480df137626cc158832528be0a2c4e18e091ca1037e0578019002201fc06f80eb2a7602bc91486090e6e19cc18f9227022a07dc1c880870ae6008c1d483ab23de47f438e82b122d6131c72883390a720e7c5358f7f05b23aea06fc0230022042c075831f026e037ca9d80af2452182476a8673244e10e40fb83ab010e15cc01183a900220ac40f9832b098e29ac27f84b1209113fe04389f913c64dd447d44c781d615cc35080591ca21982195c15d00460dcc1288ed127620a02057c439015e021c1d583a901d6170c18f8b5483b726fc19580eb063e0eac1d7937103b6118e04380eb07520eac1d7813713fa53dc74490c9217e1a8422ec3e521ad076e07592270ae6008c1d683af03b5102604383ab075a478c92c84591d8e141c948432b81d6489c18f83ab075e4dc42b98023075a26fc06f94f703b7338c15840df810e0ea41d583af219242fc1f38eae810f021c07584390aa20ea41d581db143a1cbc4c7887708fe037c30f85a520f64dec24580711daa24c422e81f72a760c1c4ac40df81d6076c43b898d010e28742a8847f087207344fc84dd140e2054195875d1422037c24880710ab10cae40b87a5101e206c0438a1d08720eb41d78ce312ee49bc45395fd1d1e141c51283530e41076e2a883a90756076c19594e483b7076c76a808701d60ea41d78137081216943508ffd13fa21ac9258924881315441d483ab20f60cae043848c83b710e4398808701d613742a883a907563b1ca6887f71022076c50489e50bf6187c2d2848b20f5076e075855107520eac1d781db13c60caca72907b026e56ba195c0870915076e2a880871d8e0eac1e4848320ed021e07583af09ba15441d483ab010e2594a72907b026e1a847fe89f913c627d41e4846320ed021e22c80eb087215441d483ab090a3b54b0781b509fe1cc4a6887f70eb6021c43589250fb201c4039937b0b862332043c45901d615442428ed50872583c06081b509fe1cc4a6887f70eb6076c21a84dd07520eac043886f12521f6403883f683b7))) (q (q (ReplayFast.packedGroup 6 0x148c4c3438b934a1c8c0ee81e1050202ac04e898710b6030c0e782e388ee4d142ab40d781ae288c53d809d0e6202ac4ef887f08ee3afa06bc0ab03ba077c39282e30f461e743ae881b09d20e2c53d809d072e21d406181cd01ae401410c8fb8872f148c28f89c887170e2c46a42e383c6077c1cb9351060a0b8c46a44e98e4a067436c86b512ea498c236c96908ee215a0cec19d11be11b44af81e303c20d040a788ab015607e44d281df06c240120cec1e303c20d040a7819d09d20d8c4484613884215ce01a93b489d3078c0f08341029e06740ee836911da527c140419d815615cc27481f9033a22ba2b9c1e303c20d040a783430d6211b4194894312a622240e4851b24f113a60ef81dd1f56078c80881e10682053c23683290ae6067418482c50586404c8108f4706461a8c274419d83c607841a0814f065222ec46888830e4a07240ce458d8a5e146c4e8457391da23fc442851b03924aa2236c1e303be07841a183410e12504a1c5c52311850b8e186920f12ad007600e85710826276428585250a46284c4548e8f145105b6189834d116d02ae055816d0ae619f424440ab82da0b8c055846d0b1a11ac33e887881570b8c0b680ab0ae6078c0ef81e12716460c14a87110bf21c2c43c81b5267e0d2442b872d10b607441c5884b069e406a1c5c85b10a60e2c18391e28717216c42b8867069618741a98a7b10fe37b44318e8f1f4221c2055c38b0c2622ec0b6838b27161c4499f894302da4e2c0ef81e123060e2c171899d03c61c2c14a81b50692258c34486c9060a0c844d080ab13051b260f081df27161c2c38b870323060e4ca0b898327221f6c26e89908d1315cc4c5438b85c6073c936838b03c60784341d041064e40ca1c5c16d05c60e2c0f181df03c24e2c8c182950e1652ac4bc458d8ae6077c0f0918313d90e2e0e7926d0ae60d2c2c6896d071623a453d809d1d950e2e76581dd03c209ac1368fb285c705b42b989e90cfa286c2fd854903c6077c0f0938b052a21d423687110e1603040da933f0692255c4ba89990716078c0ef81e10e5e0734820903320120cbc170c33105c20b8c8e9467d83be07848c1461382da077c0f091830c25193eaa4837a8c9b1994181461382da15cc309864d08da21e423589ec8c9b15ac10a81dd03be17249d3461382da15cc0ee81df13d2286c43a846d232a3f0480480710436490c4cc446d82da15cc236861310e911b60b68573090211b44f4461f9fa23f6415c8f3e8c3b216c42b83511085184e23488668bff078c0f08d8e8b670d4c47440878b5e021a2c6c1e303c20d041a181b50e1654c20d0c1cd034115ce06886132a6110ee335843a82db05b448a8573109e0734936892e8ae724744278473123115be23e950c8ad3074480d4563a0723c622a9c1dd03c24d7a0b6c16d11c60d7c48a416d922a07740f08563110e07240b6855312761c941b48281033a0274495891d06524df4489419d83ba0784140809d033905b62b185531276221c1bf816d065224aa2a9c5ed0aa5158e2a98563123a17b449d85291245158e2a389130aa6245442781cd125e1cc448e84770aae1fcc40d85ed25ce24ea2a9c9332b2e1544489891d0aa6158c48a834d125e11d49f44553923a248c28e892e8aa3078c0f08375242d05b648a81c90aa21e7440d87a30ece1e7c3c7856306d2077c0a3851b0d66154c8eb816d126e0b1ca9d84dd121e4ca44934563922a077c18a8307126e54ec48745598aea19822a9c51b12c1154648a836303c6077c4028305060e483c487454783c607841b9893c8a0b13541ef44ffab320892274c1351ced0ca60ad8328899732fc2348cc8886310c49c044c787ce00bc16f805b0e9e1df225fc4cf24e11246348869d0e39123e31186290c71118e65d8b010a3632d222fc67d107511762c1857b1f8d0bae01c82ea875b19bc2d142eba3760eea174c1ad036a064c0ca80b306f9036606c80d1019e032c26e82e908b211141d68011063e0c841058305077e117495382ea88bb26e44d48983098e26c2175c321063e0c14352845f08ba319c6318b6b14e231a46078c1b0a3a073c95c82ea88bf32ac5be8c2b1966305408781f90cd60bac7a48791091e1f8c265445d835a06d48f185870696141c0ca43ad877e0eb21f1c04100fd0eb609f83e285d3181c075c7370d5a18aa06fc0df29f2420c20c907081bf41fc845841f20d9036626e80110c0e1cdc068831f019e0c8410581c10a9e037c1d6844508861ab417480d901d614ec34c871d0b46461436285f52ad20efca4f92e281d71a6472840d985d20eb422c80df0c0e153c06c8139060a1a643528e510a6e1174075836119091176578832b86c62c5a075c45f0b0e5294ac540d98c0e1cdc0e0854f0656004417486ad075a111430380d1063e033c190820b060a030438486b10d821b1436485a30bea55a406c89d501d6225a174c6070e6e07042a7832b0022153c0e0831f0e6e181caad86ad075a111406f80d1019e0c8410580cb037606d438485a305d21aec09c95f901fa1174007923088bb004409f802503ba3a1446542e98a9e070418f86070d5a0eb4222845901be03440678321041614ec174845c88bf31e46408af118ea13a463b445d80221c242d1873706420c7cae985770c8618e409f8139077e4deca768fad16f6319c65592611961) (ReplayFast.packedGroup 6 0x31e01180ab018e035c0908a2313d20ddc1bc897512060934a84828907f21e1c747879526ba283a090c023069649f206bc023069602ac4c589a506ee0de44b188ed049a542414483f90f0e3a3c3ca927f1329031e05581e303be035c17281cf0e46031c4c58943024226444d38982818f008c1a580ab26a2498c3d1879b0a4614343ae8799233a1f644e28071015607740ef87e125260a2406384070f821d1c02d887722190b96011834b0156078c0ef899913d2255c39281212a5228143d1879925260f244dc40d780460d2c055838d01ae26644f487250a921804a9487a30f361e743ae8799233a206c3ec87e12a8601c446a82e512ea17fc19486b1141e1dbc99e84e705cd0b960ee81df272619a450f85c30485035e011834b24fa073c011834b1316035c4b183291d9e265206bc0ab0c020e2c39181cf0a86030c1c681e303be078419989a101ae22ec0fc95431ffe400419782e481af1c8c0e786cf0b8621f406b855690fb07740ef87f70eb639f48d7401d9436008c1a5899d003a498a43bc627232921ce121886f83ba077ca9c952e90db06fc0e1806e90d706dc0d7949080d701ac54d48698142499a3acc80f03251bde04d85e504bd0fee06281cd014a4aac1fd80dd0dee4b843ac486583a647fc0c8486183ee47c42cb805890bb3f9c1638fcc90b3033c012485586ca498a428c49f08a63f3a427c23923512136073849a867b0cf41bf40bd811a02f2425c7110e061aba2ddc5232bed16e61bc81988ab716ec2ad85b890931664a394011802256fa422c0112b9920fe00895c6907b0044997483980225672048c011012120ce008954090630044abc482f802255c20aac01102a9209e00893f4902f0044ac2480f80224bc2402c0112a7d200600892d48fff0044a9a47eb80224a523f4c0112ad91f9e00895628fc70044ab447df80224bd22e8c0110ba11f760088e5a8fb7004467547d780223e923e5c011254d1f1600891d08f8700449b247b9802220ba3cfc01124611e4600892108f1f004441c478b8022308a3c4c01123551d9e00891a6833700440cd47638022465a08cc01102311d3e0089158804b00440124577802215da208c7c7082253d4799474da49e3ed23a4c13f04491d16011855106f222323a1d16706fd1c861fe8d85043e35ba37ec70b0c5503a60db80e88db315ac2e546d78e4a1f2a1cbc1cb072d001625580048da70dd496046c986963f52344d3b7275919f61fe87e88ccb0744ac3464d819a4de2198d28b0661187601d87b88b67190caa9458d8ffe35a21eac0cf07a9154e30495b0881b182c206454780220a0c055922a872f1c8c98b43318bbe45ca171cd9719510b862958ce8850f0d34a6942858e56506a0b6c4871f4e3edc10e8e70821b1a8c32e40d7872e2692011c0ab03c205b42a392df02da008c48188f51096073c23b926d11d9008e06b85ed03ba0784086828102da02ac0ef902d200a0a1c011887910b6218c142901b08ea21d2142c1d110e9008e01181cf039a2662011c1df02da40140f0902d0b6636fc04e8023050a1cb43978998850b05b44ec804713f626f41d99058804702ac142854706620a1c197816d071a0b84011899d12b60b8c50d40238156008c8e5847913a904360b685b30aa6151c055838d03c6077c0f0884b120e23b406185fd039a1cbc934902d200a36fc3cd832f06621d0c170876f021a193447245538a8e05b405581e125bd151e0f181e101ae485c2a388e902da55842a9454783c6078406b921712d2215c0b680ab0bda25e42fe84792a5a258a0b6c58d069a16340b6854706aa23b22c6c1e303c2035c90b816d12c6151c1af88e888db3bcc1338ee482db16341a6816d0b1a078c0f080d7242e02ac42b897912ea07342fe84811f5e535c18a830708d905b62c681e303c2035c90b80ab0c3a215c4bc8975039a17f40b6848127b918761a6858c815f1cb4057458d933a216c4cc81cf015617f42408c7c8ae307740ef8225027e3a122acc56b0b910b963c58789034e0b9437e45478bda035a171c54301560e340f181df0e624d443d1879b034e0b8c3b740d781ae099485444e98b1a228428688a488db24fc332897c87171ac435986b5295106761a6819c85cf1e6c8ce87a3071a030c0e6881305ce069a0cec3072139035e0f181e1071611b448680d7033a0da41a0814f1109035e06b8547064215d432e84e920cd151e06b94170b4a077c0ee823f00e211b41c580ab0aea15c42b5884b29461d7c48385c30ab111b61c580d70ae2151ca0b846d0ab315d40f181dd2925151e2ba861d0a8e22ac1b084e920ce0c8432e45478a8e26041a685588c3b0d8c2acc4e90ab2419a274c1e303ba45321c5c0d7071613a4190861c89d313a430e466583c6077c18e82fc8c3b26942ba89a10cba194483345b383c640fa274c571282e11b62e185ee871726941c588ed134a151c1b7889087170d644b1419d8b6623b206bc19d01ae23b448688af11d2240c39283530a8607449a887a30f3602ac1c681e303be0784802902d207e07e41438285065e23949c981a705c71994a5340d7833a035c1c582e314460d4c4ba42e387160b8c2368523069a2602236c9df06a625a2171c38b03ba0784140873103a202ac04e82e306a611b4985885685c702ac43f89df01860b8a06bc0d7071726944cc838b072f)) (q (ReplayFast.packedGroup 6 0x467c243854d02be4edc2539429008e12a427484c51c920b6c6bd44e99ca60b6c6c044c589c612bc66244a98a96356c6af94091aad129e2018d651a860b146a64403880637e41618d88893311a4589850f19a90ffe243854b07fe0a7614e852129bd0a765878509161507562b685f282bf17dc2a5854f233e121c28387170e1a070c2a681b103721bbc2f981950aca15b42ed8d2b26d60d1c25486a902be352402c81f7053a075470e8daf02ca12620eac1d50e1a06e41a38487065a138c2878db109332b8c565824d15b9075638681b9068e121c2a58b0f17de315460b8165049a36b20afc507036206e40ca854b0a9e467c24385a503aa057c6ac8e1b1c7205949ec415f8a0e06c40dc8195092610dc0af4493890e152c2a78cc11986143c584415f8a9e357428381b1037206540af832d890e152c6698b1109c6059470f415f8b4a153c24984870a96153c2718cd5161e33042fd815f264d075638681b9068e141c0d88195090e15042a78cfb1ab638746d78e431c6e05940ea8ae316222c2458984c5065a1cb423485fb0fa9121ea1184990a9e121c20d841f1af2508c24384990a9e120c211841b094d126624c87170e0a517431544e780aa015c029449989ce153c2a58499081e13a40238e29084a189c72044e99a6a189c2148e4089cf107c211841b0a9e139c2428e2a89cf153c02384851a711266a2e84990836108c20f8e2b094f011c69c44998bb2121ea2e8e41085234d421280471c5111860048e44880f38b4a1c8de687ff152c1ff8b1d1622144459243ff8a96371c1708cc6871719bc33687e285cf129c31d86bb0de90b9640b85bf0fc50a26412872082e704fc5aa416fa69a54ec40640c781ce12cc24c401d81424d1a007c01d03ba077c063860702de0a2400786d92a5e05ca007c28902de003c0f181df0e02542c1c54289818e05bc00781e32a5e0b9c913828905ca0ffc23088bf11aa11f4313840688c302ac0fc8073128d0ffe055884703f2214a173c16f2a5e031c39b801d0c0e07740ef81739d0a18ac22c88d502de07740ef8e8500460d2c93e88ba82df031c0ee81df02de170c439416f801e0b9c0b782e700460d2c0b989a110f6270450f847d23c505ce011834b02e6216c42f88752bba11bc431417388c20ffc173800f03c607742438139027e05ca243c023069607740ef80710486169427384871305139e2d286690d1a26642d280230696121e0e6928288c3078c0ef831b241d0ffe429895d1286251c011834b0e5654a43d187f92702255a173c0c703c6077c18294170b86483c1ff82e7062a250a1ffc2dd06160b9a197c4770a46498a194c2db1ecd0b9e4ae83071341071e6538cce818f003c0638879038e21ec1738329108e5664230432985ce031c43c81c710f6003c0f181dd03be0ca41218135298a217a194c1c707fd0b9e06381c70ad60b9c2e2941685cf07740ef84ff108d071e063800f0156078c913885305120cbc0fc816f0642211a063c1e303be071c173832912ba483c18d80c711b90ca60e38023069602ac0f181df0652483c182831b2b3215c445d88d9039a0e542fe87a1117e204423f94d888c3078c0ee81df0b5a1ef47424329801e071c194838a865f0a240f181dd065d101e0f181dd07f7410484783f9858a3f02173c00f05ba02ac14481f905cd0e2e1918b5b02dd0b9e0078289065222fc173847f11b10ca60e3856b0b8a02ac14181dd03be090c09f94cc838f003c0f181dd03be489c14481c7064254e4a4d816f0b4a01c4194832f85be41141688fb4865302ac4a1895b0ebe251a0e3c00f0512078c91380ab05ce071c0fc832f12b50b9e055832903f2250c173895a865302ac45d88d905cf073417385fd27b90a260f181dd03be0a22173c313060e22ca172c1e303ba0b920b7c1e303ba005e82b8fb7058a40f2007c0230aea0fe400791bf0b8621bc1c5400f83c6005c0ef800f065215c436c807f0d4605bc17e82e7128505be2b8816f0d461b62194c8471176192c011834b071a237c39295290f3a206c36a86b30d6a234419488b687f30e34acb438b83ba077c1c5438d8dde008a1c5c2430d4608fa197c48112ad0b9e05581df2639071e46c8847090223520b7c1dd03be121c1898fb6803b00740e3816e85cb39c499d8e90851340047d382c5201d071e0e389c508e626b20e3c46108ce26a20b7c867003a218c22d885e81af14942d3401d82de008c1a580d7003a05bc05585fd039e31f20b7c0ab003a17f4011834b10ea54b44cc41219eca3d441628f34818f56642b8401d80460d2c063801d024205bc1448975114a0ca42a881c7141e266451186b309d249e2144c28905ca073c011834b12c60ca42a889951d9e2692172c0230696498c29385250a1e25a41948551142d0a26011834b111a1d1419488ab112213a4931416f81560484061801d018e008c1a582e502de221444887312556225a0b7c1cf00460d2c055816f0512028495d875b0fee1e846d09351134a258c36094a882df008c1a5850f02de498c47642e580460d2c4f4890312ea26641948a0f07f62752144c8e9065223fa0b7c1cf00460d2c05580a102de4aea090c01d018e210c43a8857065221c428780230696498c42d401d864a031c011837f024217b400e4121818e008c192837a818f0074011834b018e21d406bd27d10b5) (q (ReplayFast.packedGroup 6 0xe640d883cf05760b340df8db7021a34fc6ea41bf860a012438981bf060220b40ee870d03720f246f143cf860a041401b81b100920e6438981bf00a607dc180882d03ba1c340dc827b1c4a0ad46fc83c981de4ccc1a38255004a207c43641b1860a06fc0828037105a06c40a04399860a06fc0828037105a06c471e4053820a00dc02981ef259e08bc6d282d31a89014e0828037021a375402982d305760b341cc92dd1b2234fc6ca43998e2e070c6a28d55045e165c13781f3053200241074053820a00dc38b81c31b4a4b7411785971aca07cc16580091c4a0f3c1074037820a37648f082d305960f2402c83b1006e014c712827b009a38d41f283d10f621d4492083991a3d0f2608291e105a60f241658e2504f60c146ce930d23f90f2608291e105720b2c0fb8305021a37542a583c907c251846f143e1821a375438981bf0602077438b870d037218f433082af055a1bc4006834722c207cc12b883f048e51441d643c9821a37548de865f0c7a378a082c10d1baa152c08283e10792362416694271ae50f2608282d105923894086941f1ba90416082815f00b104161e48305020a04346ea83e10de2352416782b91ada0f9e31e866087c30f846c482d31a850f8616782d11ac90f261828713037e07dc180810d1baa152c1e483e105a20b24a138e2487c30f240868dd51b120b348bb8d7287930c140868dd5101a1d5c6ef8d6d056a35ca1ccc229005601dc071858e870f0e1c01c802f19fd0e1e6ab802b1a25041608283871aa20b246aa4387859e0b546fe41059ae204146a143358a9a153c2ca83e0865b165c2e442a1909e367211ecd1107ce386a0d3c5db0dde09d42f8419f81aa02a20b4c5ab0b5e2af20afc6a12429052628f85091809051e54e851f154904361ff8507036206e40a381950e1a1c1426586f5021a065c13b91dd28ce012c2a68d53276e152c2a794210272377c2a14147821a05241a58147021a121c38b81c30a96124c262854903a217b413a84990532057c2878b130bf6406a0afccd5161e3b0460b414986f2132a0a3c4870292152c669854f2842051c6e84149890e31ec243943902d2315c2a68cd1070e057c1a6819f19ba199c39581490f36169c1cc41498a96334c0a486b90a9e330c0e185410f261dbc19a85fb0c02092c66d92491831067ea1c815f090e05a462b85070e1a1c142a6854b033e337c0d395230de9069e243810d287205a462b815f033e337c1bc83fe833f152c669854d19a21e5c9138c3282d3043438681b9068a0dd41b984c482bf121c0df8713060a0bfc1838c32828f138c6e5410d890e08f45f8815f0a0e06c40dc854b0a9e50840a3816907fe069c62b8355021a15b431d85f50dde0654025851a821b2754086819f1865069e38681b9269e0d14a038348821b1c6c38681bf0e0a1c4c17f830303ee218402c879f0219067e5f88c5706aa0a849ce8de282d3051c2a5854f2842121c11e8cd317e2057c38681c30a9a06e4a14863d02d24b3ca33880d033e079c5c58553034e131458886ef06d615d41a38d9f1a61069e0af81c30aa6141c0d881b9099637c49758d9f032d05a62a5854d285205a40a3854b0a9e5084243823d17e2131458886ef06d635541968e1c82d3051c31e854b0a9a50a42a79421090e08f46698cc319a2141c0d881b902d2065437791bf1c66067c3528d49193a0f6416783c91c05067e6bd84e31b01051e0a384ca82d306c40dc93b7259e064a0a3c487047a057c0a38c7b060a1c4c18983151716151466e4147890e08f42a58cd30e1a1c1428386f5028e0d2c5f8815f0386069c0cf816906ee31ec62b83950d721e6c3c9935d066a3064125924882d3121c11e854d19a2069c0878c330a96334c38687050a0e1bd40a3815f0bce153ca1089d517e22c442ff8b8b03de079c6bd8d7109c60c7c6c08c7b19ba50e439584030aea05a22ffc1c3037e1c4c2a9831b1b5630dc103837b05fe452c2bb41a7890e08f42a58cd30e1a1c1428386f5034e051e0a3814916220ddc62b44ff89fe350a0d3c23d090e31ec11e84870e1a1c1428386f50696069c2d3c1cd1525069e1c3854f198615041ca87a3034e0314549457581422a4a2a4d4c315e108f60af84870a0e0ffc2a4823d0ae9163e02a80528aeb152c243858f0aea07bc2d3854d0a9650aca1c95232b4d15d61ff85070ae9169ea1185428b1f163c2848bef03ce2e222c7cbed03ce2e1a2bac1b10372557a11ec23d036206e4aaf9215042a1a042e183211bb23804686805119e908f638b87050a9e29fc2428e07047a18aa2b8c54f14fe12146bf4569972214345c44551802601fa2a4c30502be121c38985510a1231d418a83070626332c6178549170d154618287130a9631e418a83070626335c6188b890a931514a9d85c303ee016228dc54b1c3a385ca048e1e89ff04e46b844e9858a35c2265c4870a9613a46698cdf0a26331a0afc15f090e153c27f851b0a122fb46648cbf099631d42fd835f0ad1146e243854b17de331463c835f0a35150e2a58d811aee50246bd451b890e152c2a7850919aa330463c846924f913fe2a58cd30a9a3344a15858f198d13a6274851f0a123362274cccd0a1a33120afc507036206e40af819307fd1316243854b0952337c669851b162112a62538b170a1a2c3a253c50f0a4e33620afc54b0a9e) (ReplayFast.packedGroup 6 0xd9458347bd874a460429a47b58ac23cfa3d1d0ad06ca0d9c55f479d8e7a17d23ccd0b705b63dd239ec735091e1b7439e4797855215da36ac6d521e51e562e2878b900207123c4c6e507fd1d76011875c8f0f0dc463844d789ae0f6a3bec57b21ed0ee62bd941107711dee18d93d08ee701542c58d8c8edf522c3ed475f85a63f9a3aec7c3068d1d5eab785c48e9b08f41094747880e02e23a2c7370d8220040dc81c30c0a201239ec23d0aed1c8609d812b03611c7640781b08e3703bc012449b89361d3238bc2cf05a63f22389c2cf1f811c361858c208e0b055428046b98dc60ec235acfc11e0209b482f430f8e0a299423e8a970d720c3c35a44fd906213f22b0c2cf05a63fe2217c42f0602164c2e244e18e1e140a24dc2db1c8d105e2b085cf0936138420b4705990629941838b208de33ef481882691df91b667808fc104d240ca36ac2db1f091b1e1c382ae8d7b20eca9d85930b9513e627c80e88d73299c2358c268d6b319453846a99062140a086c83102191a5e1c7843903711a3616a82d71ec9180630082cf056e3dba300cf7b0586427a2c8c15702a60092097c6070b21048ea5a846708fa2e5202fc043024604bc2038601016e05d402f441d9df641b420e906a8cd341eca7894708ccf11f41cf4647835a4a6231cc391022a06c2309c59525491846420885d1e75102e20586c72af6115a300c00f080e010c3e580b680d301a403281b08bff03ec32393f2833f00bc213819e8b5315e48af45a78afe48e22c7d3192bde127a2bac175036101361c98391009a0ff22b8c5710aea3e7c25b8f8c8aeb12ac2568f908ae33e747d14553812e06c2035cfc92136089c7524007800e01aa2a7c0071091123e003848e8923001c248454d800e556a2a5c00728ed152600395d28a87001caef4541800e57c228dc0072bc9038600380e089ff001c8b244e9800e5002273c007295d138e00386108997001c3f644c5800e536a254c0072aa9126600387d08927001c9c84487800e1ffa203c0071b15100e003955687ff001c31c43e1800e547a1e8c00722790f3e003924c8797001cab543c9800e34b21d8c0071a450e960038e508733001c68a4387800e4b4219ac00726d103d600380f48543001c969405f800e017a149c00705250a6e00386bc847b001c8f84235800e1e2a0fdc0070d2d071600387888387001c8b641bf800e46120dcc0070e3906c600381c482bf2c8c80f410d800e555c9054105800e01ac1ee40c7a6de12a202cc061046a49da028c5670b91013661581f9182900de3b9873f0f69001e0288007006e016413d954d1bb2031c150804d25ae0e1c6998215020a139c1f993e11045031e02c800704f601346e2405180b2001c13d804d22c200240868dd50de638cc35481b10bea173c01b954d00f20ec40eb8dd925ae04141508d4900a2057c68f8d17018e344c317876c83630e841d18e26820b01641e2803700b20a84028815f0a9a152c0828df928524822082c03700b20a846a4815f096a12f420340c78a9a152c68594291a3101de13781ee80b300dc09c805880b73d3402d40598ae216a40288ddc80a720ac03b4007800e0146a298036800f001c0288d891c4a0b5402c8d6480a301440294077805a015410c807680a7001c6b982db00a5016609c803680a3001c16b82d90209001e0af80c7000e50bca1c8df8800f001c0af8db6800f031c01b82a10e1a06e42a5854f000e01441a38059105a08e48e081ef03e60e1c13280090016003402283350562511c71f856d1aca394c6a08db31a3e38d41d18057082e039c0b087391c921d4c30940598e1a06e40288347018e06c41e291e1006206fc6ec8037054201647298db31a3e38d490483a701ce076404184e724aa208a0dfd5c1006d06c638681b900a20d1c0638059276e350202cc0370c7a06c2028c0c702de07ec6ee81bf1a5200dcae082151a0e01646ec805123c251242738dcb010a0e9401881f703861c5c14d81d70c7a3744073873d0ef608f20fdc037047206fe13981ee800f031c01b82a11c3e355471283a701ce18f400386a30cbd001e0df816f1a62512470e8085006e0a846aa80c71c4a5704688802b0c7a376402c805109ce08840eb81fb000e0a0c3be823da6820b74157801b1d0d06fe0638e250c7a00dc38681b9068e06c6a2382ad001a07cc18e934c82df01141389160818f152c2a68037054205bca1480c723c20b646e0416f82be378c16c8d4c818f00dc11c81f300120cd402281ef105a0a848e0838702de0b6470f8d111c2e34c470d823d0c5e12d42bf805707761ea43d987d3018e21341d3854b0a9e50841398e1d1b5a174c04484211f5207641e5416f806e0a846a44037806e36ea0afc16f057e0af401b82c1037e06c46b8815f23c106fe6b28d89037e36720d8cd6b0d4648520b7c03702de0b1c0d88dfd28a638920d8c16f036200dc1638e13021a3754378944a836305bc0868dd526060b1c6ee416f80a6352401b81b102de50946b8416f82de06c44278104837f384c4278d88836304346ea8757006e0b1409c8e1282df04346ea8757006e367409c84e91c25041601b84fe80a7355401b81391bf900de0868dd500a6041401b81b11b6e05bc6a482cb1b821bc4350810082df4b740b741b180a604346ea82b9056a35243ab8dc080a7041401b805303ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8c4bc42ffa0b6246c82f411985fe522408c497f8f9a0dfa17dc8b703be0bea451c41b224a3cb421091048837106c451497d92fa0c541898b8e92fb2db418b8c7e92f7325457c44b9895e12e488748b98e6e078c31088b892f30dbc57a496196560d8464947eba9121faa424c849060e52ea47ec96112f230d463f88fd162925e618a830b1839258666e831518f510a6480896108523c324bbc95d165614a458e479780461e5c1a34975922606c24b9c0f7036125c61fe821d1a09246648c8b7d27d22daa10bc3fd042e35a24b7cab317060da45b5496d8e6e1aba4b5cab316fa4f945b5496986c62e42199cb7316a22d741998b7492cb401410f906492c7413c82484271ded258648090c092bf257c1b083571889257e57a834d15cd2576295852f19d9256e5ac8bad17560ccc5b2495983921c948f3404d809a2df23cbc2570f2e0d12279c4f30a750a1e14395c292af100c27e495584e2471c33049538d5a0c8a04bc09704c521ee5e3887b243e15c248ed36d1239150e576945a81eb03d42a1491dab16147c2908b168aaf1c8c4cb85569147247488088a28f3f1cd43cf87630f9d253e2e18953282e253c49a49538e6a0e34315494f83ee0ff439a85e70e7a20aa1c6c60510960e34402493584824c341234929979624d4494487590ea06e24a6c1d10d15231e1c88735118d126e07f849a925b24b4a3f8bda92970034486439786ba0e5a345c3630d1525262da92cb0c39251e5f1839f1795250e3048b4e92830c5c1898bd8927f01a4107493b92422fea49cc339093124de2778534926b0d84564493386ba2efa265c63910be132a498c35127a524be5f48369159124b61b1836115b5000e01a80028c9f193c1c2492b83ee083411ec3fd047924a65e591e317c5249e5dd8c01087e2fda492c54f1121248e9b9814917fd2486a369322923f144c601491da20a44047914089a05a416482f900520b6022482e491b886e417248ccb8316fa149c55944e1836e1382159c33f01ee0aca48ac34702a61b1c1a1491382aa55ca488c01b2809243e2938afe921b0abc6c9441b8852106c2128f1c921331d493e8cc68a2b0a746698cc70a2a2c4214ecb1b0539241e81d82691fe924164828b8b173a14ac55c4905920a2ad428e8ab6920b1484a58415f82be4dda481c42b084e39320fccb7703f2304233cc6790b452406a7d90d1084e3c4a47fc60923190016824904d20a640f482880051f6d23ee78488f99f9209a481b48f7abb22db247ac13f141923c6400869691df0e3c0d848ed9df63eec134902e91d71374a5f47738a122c9a2e9cff70ba60fd41f890c28ba73aa41f78eb0883300ec2c5821b0ef910161108772811310642e98089086e10146b041f983f23092186cb7718c60c34a9d8c2491d32dac93e8b7c91cf2dac1cf8b7c91cb2dac1838b5291c7004c10548e1975a49f45ba48df971649f45b644d7800e135c0d848dd993a328c57e8527193a498c63148dba0ca3a541f9905891b3419474a822120090d6e1ad95aa91af3ee483282271d290dc62c9867e86b70d941b8835b189523566e18d0507e6375a037c06f101d234e7aa82db20cd23467e38fbd07ca3eea467cda704ce35a2466cfc104ce40ca465c35f06d60db457d446da6be11b4136826b1f6122fe13293bd117d231e2f38763110d231637185d70be9230e7b18e571eb1230664d8c11193a318c9328c4c88c7031c23148bf9b4e4d8469348bd883a109c20c8efe8f6b318c1cf8c9c8ac31ed42b082d11f3522ee2df86210c4e003c2bb8a7f0bb21dfa45cc3870fcd22de42f82fe916b217c94648b3aa9a33e49dd48af826e22ba458c03d00fd22a68ff9527115122be09c823e8d7355742e586b90be922b63e183489157023440d48a98b2e0f42453c5490be521de2e295170dd61b8c24940bd808602f2086c10d0371214e1c781b9037f06fc43b44e790a6139a452c735113606e2451c4191e5117c62a485f0914303cc36347cd8d964ac2171c2e3287a1f347f9489f891e198244ec3ff0cb9141628285489137153c1ef86750f3d22668b89270912b100c8f4488d911a1b1a449c8612bae0f7237ec6ff0df9224600383de911f01a4105488d85ee0bc412343038e120ce4181488b847a0f42444c5e70e6a1b8c443c85f0371220e7ef8fcb058e3ce2440cb6b1706576c5be487f8e660f2a43ec23d042112e625c857090f715c425e8bc690f306b40da943a90ef1b142bb48758f9e19e42bb470d8e1a3242439c51319151436284851f1919051e0a385090a1a2a82438c831293121be25984bd1e6121b6201886781ea47a2431cedd1dc612c477048618a9e0f7242fc67b0cee15da42ec83102aa140a34fc5e103711a4e349869f03710a5e12e829690b7176c2bb433b8676215e04b863090a70cec0d8484d8dc61bac0dc46998d321aac0dc484998360c2c63748478126034a421cdc31a1e0fcc7114841a1be481c87883e521cd1ffe017857b26a91aee2fa86bb0aed0fae1f58ebd10823ae21f5c7ff21d60fac87847ff8ffe21061f483f51d6d20ae40086ae904b029c0528a34903f0284577481b824e04cc0d847ff87da439a3f6c5490a3617d23b2c59f0ec91f860fb83fd070e0bdc3ecc5490aed1f560fb83fd036204641e847d1836a06b40ca47c18e121bfc35747878f821e1c57747c186ce) (ReplayFast.packedGroup 6 0x3bdc215905285173f7422e41db8f0e24ba00cc01903b60a2a412c82514ad29a650d894912c629f221dca99151a29b45348a8f08762a42587d58307be004c06790e10efd2c1e50d860b1a5e291257dc247147b495c51e4af9871a0e92552caa5220d156e1fe8d0f1086388c6f080550ab6162c16f927a903f207c53849978efe27e406783de82e31c8c4cb817095eb560429a45e38bc637ba528cb43073e2cda509ca13156a028452249b39366087457a41c5838a294257acea505a6399a528c5490be9292e0e7817094173c1c1f98e5e84bb003c2ed8a0b04b925268248af51d251df692b824712c61df222ed049200641547db845d0b162522520ca4123c6292a51ecfdd11cd28ce5208a4b2b9e29420feca3d03fa28ca57ac3f1209d2bce2ec885e8033430c00c8ea8954311cc2378a4a92d325a45b6477d8c2e2a843be8a44872f2e2c5c88ab5072e2d82573c215240239d23becae70efa035475495b91d051df67308f0d005e1df47774ae79d62035478a4ae5812a06c23bec58b1e2a1df47864ab98f121b742a789888ef315ec3bc4aa586da0d7c5ba4aa19cf2434c85e90192b723c4254ed3672832543a54dc2c105b23d9a54bcb3724fa2d0a523cb6f09922e724c3ca47130d16d68f285b49527101c05b4a7b81aa3c5a4c7c609131d29d6304883c94d70c5c5b583151701019e0339582948f291cadd8a4a92cf1cbc4b34a678b5e302251ccc4905424762516ca2d014e029451c4a2d9616028454641a194862dac5bc81a116fd28ae52180a1156528a611e893e942b3f3c50a40c5818a4b920cecb371666067459a4a2796ae0c1c5b74a25a626115a511d20511d127ee2ca8890862f0c4c18b8c6e8d3f451c34f89fb20cd28863368c48943f03d40d84a1d88aa033c93b4a1ba392413a50cc3b10aed285e42f8300942b33941ec8cf30b3a0c02509c0a7014a28b2508cb77141f290c23b8b7c9417217c4294a09950602845804a05940a3974114821d1de119fe0dc854f0cfd281e01780391cd5281678a8e6104423bba501c2d7216128062c58cf493ff0ffc33049fd85763ed23ccc7991fad27ee1688fb8920303cc158469fa28e411a214c429120242f227bc69f082613dc22581b093f3174422747739756120452744098812147c3b949f7a9aa32024f8c34d06c6316236ac6d518e20dbc577499d9946318c1b48afc914732742648c628847108c4ce8c8906ba310236ac36306c22c1a1accc4506b2324a364c2d7252d11a636a8fe0884726741b4835118b5106e20d88a313e2108a170c2e116390ed623483b48c231b24308432b865632041b78af086570d8419549f58dca1b7444349f188563c9a4f7c18502f606c24eacf5d05b2423a4b9c9d51e6903ce079897293db229c2fb487b9eaa419c163903e8ae318142d144b990f615c425d84b893d71b7411e8766938b1b041d8441f8e2a1c1c3574389a1760e244e2841f1e1d27a659c8be70b5a2f924f3c57d259a07a2207c69f081d13e67ab84ab1ebd03d627c80f493cb0da493e49e395ee18f4477c0f701e623bc15649e18e2e3edc7a982db20ad26564ca8ce1171a16ac5c749df8d3e10524eec2d5058640fa4edc7330d5d27667db8f53058640f234fc5dd0d3d275e4eb94ec8bc317742f0869893af13b47fe4031806200e401a8ed888cb11945c644239e3e108c87f498b93163f4c7f247178e2e3cd41688f6493ab0b647e449d385820b5c7e847138e263d724e8cffd094a04824e7d5ad0bdd138e4e48fc085e7138c1798292939b0f2c43e49cb838a213401148d391a63ee24e4cf5d05b6423a24dc3910ce61522090c49b024126be4d786f6938f3c0483f84232115271685d8f0c93871494583445b88e2116c5cb49c1936217ba4dfc733105524be4978bca937b1ccc37a48878722221a4ddd0ef1e5a05847cc49b99dca3eec2108fbe8bcb17941319581280526deafa9362936b491c8ec87a693673d14169900e936315942e449afa6c61f1a4d6c5210a3e2c1a4d5cb290b5e2ae24bcc97916f5269682b8f53097a41224d0c6910d3a15242f7499fa0923d4c2599050933b2b9458f835315e5266e0d7819093332664556416982d22cb42d88aba93332d0c5a48397166900c677d80311ead26565bb8ca10b5a327a4c8c7090e16168a4c7d3430fad229e37288a6931b410484782c71eb91fae42f87ea9317262c16a82bd1ee1262e85282c31f112576176838712b925c683a908708423c22434c00f0fd619ee33b867b0fc50fbe8268ef7084241221dcc3ef07711ffe1f287fe8d2f1cdc34b419f87e2067a1b2c36510d121160078844904f008c413448783a6121a20dc459083524b61af94949197232c49648a1837a22823b7c6210edd129e29284a6907b4e2c41e478f801e1e3a305c9711b71085e10b8db88817182c2054689a84a1a22326c1130c990ace32282b2867709d419d49898bce003c2bb423d83ee08f2054c02f015125161b289448db7072c36d40038af6000a3bcc2210ef11f7e0f187de84d33cd47a782691db1261e5238b8a930b2fc452c8bcd17d611ac1cf495d801e1f8c3c885a2917b24744ae8b1c883b22f420e907f08423c024c1c2d505ae3e0a3cbc1530f2d260683a8fbb05b63d5a218c47d086115862b0938892f3304c633958d18511546005855092c313b4813491b92c2)) (q (ReplayFast.packedGroup 6 0x1a8451388f10bda09fc0b6935b016105b60078df51cb20712026c16d0c160ffc026414d8a862a840a695d511c1071635084dd277613fc41895f913e5053655b8a49173a2e8491a8b62817f03343e5404da35226ca004c0bd0b861cdca9d800f09ba1a5435086270c421a5c14b804d1fe202fc9dd8009001a4e8444a94e51ffa25e2026c0bd0b86188434a800f0d2e0a5c31384dd0b7a54ec0b6814d0c42189c2de85c313960ff41f88dcd009a07e423b8a42829b4fbc033844f29ca231a029c053048e014c0a684591479053602985d324ae290c5be88e708ee2dda029c0bd0e6e54ec00785c30b7a189c310814d0bda17a440088f100a62c1c50d81b909ba20c429a84290875014e0a68265017a189c2e1920100a5053631080bd0b7a1cdc0078db90d2a071205ec0bd029a091c33d8311029a02f412382650c2e0c0c08481f31cea0a2a181c00f0622053405e82650c2e02c4432925704f60a2a0a6c31103a602f400783030bce22840a68b5b048a4edc967886523fe37fa0a6c3030bce0c440e980bd0c2e10640838109259e39d40938db90e8e0534070854728d22834145414d8622074c1818419021202f49678245024e36e43a38e75001e179c45084c5032e453c8ed814d2666359c236819c898b0c440e983030832042405e92cf024e36e43a38e750bce185c0bc8505036251a4236828a88330c0c18881d323fe10646ff886488330c448f78111001e0c0c2f388a103a6191c9dd91ff0e8202f457393b7048a10648fd837705561bbc53644198a0e14cc37684c51d12291a181c31103a602f420c8779259e39d412281271fba218c0bb8b5b06fa0e44672883b06061c044a4c92526f5218e55288da86170c2c18a830718711de618881d32a4e218c05e877890df38cc4484419817a185c4a4886f259e198c73a82451c5e2e0c5bd8a6b218a437480e90db1fbe14a420c40c597c2319c64c8a8119620314652496f971657445c34949862221bc0c692cf275e1a7a437c31103a602f4a93896f10c7198c18891ef0222074ca938e0d055e29b238fc71f10c50c2e60f830b190d1c7e4378f211e491416083810902f2151c40d43118a0a17b4188467f836a07044924311801e14142f388a10e3e252405e867f0de60c4233fc00f0a0a179c450871f129202f433f831193ca1164242824715f64dec188844125c519fe00785050bce228438f8735129202f437686e113ca11643118485048e4cb457d937b11b60c44220907312e21a1c575838f074a47ac43a867e93cb29a438f496f848e30b23becc63062a328238fc71f017a091c5354779848e2d6a33dc67b16b516d602a858b0b691c7e28289490bda1e1c77b4505817a091c282867b16b61c7c05e8fdc8e3f02f4282867b048e30b438f467b801e19ec41d471f817a091c4a4861724ae2ddc5c08b8315662dac4b78a430e3e028c8e48f151e1a39847778ebf0ef114163be8a69017a091c4a484850c524dec220850513ca281629f92e28a0b38cc73a860b017e17d400485048efb02f43be8459140a091c5114a05817a25243c38a048efb02f41238949266e54043be4a69817a51c248cc96f123128ae5228a09954211f45c549f38a7212e24f2cb6d17162e445228ab508fa279200ec1cf0039207e40f92631411276648e95ed19bd258e5158b38929302f40078247017617a43ee80bb04ca02f4123920115ce185c14548c796d62e0c5be8a43167227cc5bc47dd91422d6a05ec627017919fe320867e8d7b045c25446558caa0b4c15d8f688cab3e2c15c90a6861f024c40d425da7821b2c53c40bd8d7a02f412e81eb12c625242df800f14d22124a7283f1254a1f7409988c7020e041440781510c4218942f685e9113a454c58783d5083a0c3a082c007036204140658024861f0c3c32a908e918f097405e827b0d7a09744b185bf129229a442483f114ca003c54886210c4a17b43f1889d070e0cac23991508fbb1af412e8963017a16fc4a48a691092539495291ef04f61f72386c70d060e0c5461d47dd90920fc453285bf001e2a4431086250bda1f8c1c3891b08fa276212ec0bd259e252435e85bf14d209740e991ef2a4e4a94a72884884bb1af42df894914d202f48b08009259e4eec007825d070a0dec3ee884929ca44249d086070f3d1f76007883b0cee1f74463425d8d7a16fc4a48a69017a4b3c323916922c200340058009277647fc007825d177a2124a728a9122124e8430393150eba1e7c1ad425d801e483c41d86770e021c4442f82b104ba4b0a1f8cdc31b9a0fc46824af389aa019a142c28515852a4682f8e9507e24162547cef920be035474a4a6d9ea6415c163903c93b3417c15a9040929302f413e81f501791af64a486bd0b9616545364949929202f450d81ef0bda09ec8d4886503fa411a4a4d201017b08fc05e896316b625224b1c00f107619dc2c987e2929302f413280529143217c41d405382da25247db90491d26400c029861c817b02f411f816d001e22844be8b5b083a2bcc41d48a192c6286c52240bd847e02ec0e988a1024e02f402180b90116101c31c8b5b1b71228605d81d3047e47bca938b5b0c42189445089d88d1707343454a6da9ca30b252bc91b08fa07f2058c0b301621d3c8f745538126154a273d46909cd24be0778498904b1f3437b8ce28f0f20948e6445da092) (ReplayFast.packedGroup 6 0x684477841d0dda1b84374809b2806179435b823d05da14dc109913b13ad068653e8c9d193e318c3628c110e621e120a9c0a904e609440a9854b051e123462881a1063e26da147c54b02a602a412983930bb609dc139827503c20c14400848d0d4a120c147852b0a3616849b1914312321ed22a5c32102a514ae2ed81e10f15054e0a980a90a23176c2f744839d0a572c20e8b7682a7054c05485db04e609d40f0830509060a3c09c832313ea0bb43084153891a02a41c985db04ee09cc13a81e10486080c147828d10661e240a9813908a62442254c243063a4f4208fc1f707fa159c08f84a88833033c1094153840213a409c804f122502a6054827d060a054c24684830832273c09c84e30d8a14ac2128980890712342a544198bd602cc13f827d02724bac01181d308321a94376865f033618ec0ca902700da203a20cc48d1222491c09082ed27d5083e15f89dd1f69054e054827f04fa0c140a9820f04863a14a798842841f054c054827f1bf61b549e6851104260c6c1074153815209f4182815304863a1420c4153815209f409c877104fe054c2418305279a37d4739890089070c1490b890082a70c1492384831202450c90b82ed02a6138a20cd4f305c325ac5bb429d853a10641704771815209fc182848d20be416436284250a551a5e7dc90651d2a416c66780570ee116e63bd82428a23491c244914320bd13168768f1b0842438a054c5110d4a0c1433193af0cbe1bbc8e3848d027216e405488ef075e1a5c262895e92cf114422780cf29d523ae26784a48a2304e4475827b0a223ff4a7686f30a7e0dcc8b181208a230c1428848eb860a23ac15981391ffa14424b2d2471f9e1e3ca59829491d70c1409c88ea81530a043df905920be109c0544949845646824a0d06d211a3a745009008923310ccaa8841a81532a3c05448eb891a263436288eb0a551a5e4af8ae908ea1a5a480c901146229c2488d14311e124064af8ae90cca30f457748f193aa417a477c8eb24ba422a475d4ef1df61094780454b9d0a090c2a540a984ca1efc8328e95205a4164041857b0151211642281b5035a064246fd1e318cd06860d0848b228623767e0908d044e3a7245ecfc50ed241c2451cfc5212e089c7504873812a501219fd1c70cb90bbe17782f1067e03a40d84863965e25ea143d5ab15da0a1a42cc49f04162d3c03284569087246436a8e76833f15fc0cf4779819621622a5d4f30a951d1603284548d9b2bc41ab8c3e82a7485c8ee815315ed1b262e8860a8d8b2a548a48c9e8d2f257c5748481146229ca156c1c528ca0ab233dc45501964382219c703086519e6631836115f910f6380843c8c8b3df4a10460b87a619e2250c4a123d22444a0545d3847a20ca2adc53f27fe04e497d42ad855a428a0c1c18302f206c22a5cb8511cd150e37086430d9911ce2388473149914de57f8c67195a32646098967150114ae4518c6d099232da28ac3b10b8d14466558c67195a199454044c5873e2bc2234d333178a19149b3433f83620cfc480419f8106067a21dd16b19ed10a6a958c89069a316a20fc34d18b90d661ac8363069a317a170c29d05c214521a9cccd18ea0d4c62943038e020c0a20cc5150a2214ac59243e190e6324a1d9cb2b0a262c92106d3d504190c4645e958a861b2e741cf8b6e86071c243888874856729e4a0c9162841b083444782b304790ab64e990aa85431c24388871510e90a2e47782ae848b176422189748413153c2bb41f9a1c214dc20d41c588d21b247fc82d91e7d06764ce88dc82db08240b6417d928257ca0b6c115090e47ba0a6c7cb23dd02f60bf874680a7061c0be854a809b15942b39465116900260078617017a1a04a9d873700a60024026814d071a17b440285e70ace0eb441582ad0dde2ae49dd93bd259e39d4122855b119e06720a6c00900a602f4a9d8247029a181c475862314fe23244728eb51d390536004814d048e014c05e87372a76003c2f4882b0cc205b41ff8e751b86239451383b312d2291450488de82db27fc8d493ba829b01340048053029a181c31182470cd20df44798965118d0536026837d017a002439b953b00a601340a6841f0a9a091c0f79144829b19840a683ff1cea09144728aa506fa210a0a6ce3113fd013602685ed009a002405e87372a76003c0a68373029e02c40b682a10fc6198433786ae82db1c2ca21884a816302c4432414d80120134123838f00a602f439b800f0bd220ac26e889f270e198429f86c507fe4e14303942107c2232406f830c809b0e3c00480bd001e0134086838503a6053c12380bd0012137402987372a7607bc73a88e502da23240a6870b124905b602980bd2a7600240f78e7511ca137439b889f0f8225220a6c0bd00125412026c38f017a003c026810d8bce1d12026c0bd00120e3c39b953b1c1a198442587c12aca2452004c053017a1cdca9d800f0b8616f400486210bda1f8c0268a27021a09f413d91a910ca0712086c053017a170ca9d80090e6e18842de800f0fc601342f488010d42289c26e88f10c4e05b40a681d311ca07e4086817729ca0fc44fd410d801e191c9dd810d1ff907e69ad8864829b014c05e85c32a76002439b86210b7a003c3f1804d0bd2239447886270bda0e5c29f814c82db014c05e85c32a76002439b86210b7a003c3f1804d0bd2))) (q (q (ReplayFast.packedGroup 6 0x4164a04905c9103220415744138132104a51ec1f707fa549c8ff83d0946324ec50fc91d12422fc2491ce4b1246300a505c4fb082927de672953b09bd27a61898309177126f60118763137926ee15084da925303340d048c191822f72493cf6307e6399a1afc35f291e2b221afc35f06d62bba440d48b0bc9187ea2a88808c03180430f4563a3aa27a4a3d8a6686af2efc1ab8ac6887f24a42b189bb124e0e7c5e7843f17a51d0e9c28742924f249c4dd40fd837603f43bc49f18442426a1b3c9f113ed0d3e1a7836716d128069728b7093bb42147e349038e6e28020c3c0bb030e1d1a467c8cf1b790af615e8f50894312843224425920634f42128d368d8f3d544ee8fb88bcb179436346d794c6295452f86d714a524864908529180d02f605d8043017908262a48208895712dc25590949413075432f4a039c1a19724accc75199a25645854a01988e18aa4ffc83110e927ce110900a8edf397c1108eec8833106422b4295852a1dba4adc9f31141254677b8fb7205641344a8904886670ccc5ad925912b5174e37286dd0bd622d4450863d0ba51e5e11e821285ab3f0482f82d51eb9129e00d879704c50ee685a90af21623c2c809858b0771027e253809e8b4706e42d188308ef71dec84549f38eda22d24f2c1070469156e2ad819893ab081c3b64847a12212c484c428d851a211a4d0c80112d925964b2896992d20b341648ffa930326846fb48a98bd61ba441547e1915207d202cc0590fc11cf62f3873c8b534d6c3af4519843e16a2253c4a70a3125563e38a9c929f17b44a744098dfe10221b6c36d1791182e307860a8a87175c2a145df8bbe260238dc1e30e35216e0f0885a838f08840e3488d8e02223244dc70111351e760ef879c915309e44aa47e1a77622a239ec1df0e791f560ef87d48edb078c3f0417382e64dea1d1c3a30ed924e6011883288131c2c49c43b38e6650b2086c38f0219027e04f84090765143e5d2850f1755272e4e58fba93a71d7c5e2914492e31f0c9b3416792e23a820b2c16302ce059476d49cba0b209b477d49bb97660e7c5db49b3901e065a1aac36b125a0d54570436d86be0d541b68c4a8347068c4dd41639eea42cc0b18f0a833f412477b902b1d26415c0cf904e933b2b1c56a8ad70cca28ba466c0a314b5158e5dc839f177509ae466905e84cf09ac13385629307571437b4981852251a24bdd57515ca438233bc31b2a4d099e13682671de909ae7748fb304d63f82037d14f219e01bc0cb45a98d0e16a208ec5670cee04724bcc54712eb1f1414c46838d06417a11ac1f707fa08d2282c3930a0925a67f182d121e91e668128d1c8ebf1e644b489750ebe3cea4bac2cd05963d0a3ccc79913063f7c16c8f3885431c04150496b92d6435416682d11fc125c61149096898f0874263496ba1aa280c7ec49659fb642ca4afc96512bd25a616782c905a23e2a32ac65529790f2602483c892cf411c82b82c1207925964b28f650596419a4b2c2cd05a63d524afd04720ae0b647a9495781e60aaa28cce550a3124660e087190efd19fe0d6867e92233e1c7f182db21e913862b384e112ad24061c882f10a91217e3bf84510c1e0f7a34bc697097612b47cb485984423d12421cbd70f4e21623daca570da908ce6e68492846308ac11982310636114c2dc87b48f77114c24f89668f6b113c228806528c51e3e7a282db1f4d11d67468ef301aa40ca156ca9508e9068e15681a28f170efc05447858d2e44b425a8f988ef73a8406a8f048ee342447b084b521311a5e7cd912f095e44ca23cc2010fad051e0a3847885ff0bfc34b413182621eea269c4d309a2287a362c77908a91a8e3198f5d211212cc8364633a0da245c7e045e5871e0aaa098c37f071e04c2054c13f0151171e5058efa867b25949e8413183620cf40dc40a982621ab409880a9091a546a265c4cb06450336a9b80cd01a20f6a2a5c78f250e0a52098c0a9091a51c2054c0a9026217bc35695928a33337c28c8cf0855b05940b38ede83f71b743728492826302a40fd8379055a1b049b382770a961ab41c785c7290a164c28d91db026206622a5c2ad0d8207ec1bc936704ee09cc1328215091a11d48368fc10ed223bc35b841c855b07ec05491f308ea1234132821504721ab4a6485c50ace164c156854b1f8241b4845929f096e197c84742ad8d5a08e411983790502179411c8475091a0c142e282ad08361ed2156c56708ea123437682ac8a97027428d818b0c6907ee054854b071e1b0431985cd29fe07ea319c54b06ea02a411c86330d46123423a82d68c6702a411c854b0d820dd41c7848d08ea124c37282d7a0be423c16b8fc08a9702a48f9800f0bd602a411c848d08ea152c1c8831d10be53242e2884d13ea159c156454b88ea123405482390c661bbc37981390a9518ce11c83210b8a159c32f82ac8bcb57149f1454b8df218cc99c829c8a6f089c7e0452b897a41b214ac5470529144e804908d04423a7223cc479153d14465d88bab0a4e2af223ccaab0a262a8a23ac6c5150a11e423a8a8281af2e3c06b8b4c89073be482c842120b9025e0cb91db012d0a3e8379075095a41c20d0d24728061e9a0a9d511095e5462054c0a904e6092c1828153051e120c0d08e8489072dac5bf8a4323622d2a147c153015209cc12181a18a2207dc13b8275091a) (ReplayFast.packedGroup 6 0x4bac0b78308818b0e3c0a784d714fe0ddc06285350d96338c3e38e0d121903161bb814f0326557c46480c50d2e278c3f0860080a729fc154805909ba053c1c781d30376014c1bb82910326557c230874707b600f432388c90d4a12e406242918552014c1bb853510e6338a029c1bb029e0e3c0e98195032225540c3805319c600f429a86470d824bac1488698855313740a781d306e648dc0ca893b094a0aa44aa8ce30a6a4bac6d18d9e8553003c0e98373204a48dc059874f0a8213740a78195127612941c78779055210e433f85350d96506434c816f0d9a0ab4184467f829e1ccc29986c12a8e19fa21cc70b0c1e112c49c93fc80b313740a781d3001e1a9c34a805906e601bc91b9025032a24ec0598535094a1d3ca0c8ce32302150412b844b232501660a781d3071e13744fd86a10d5a01649b18a7f133901661df81d30d2a1a843568059136233e4271838f001e0ab421c81c2936b0b6c7e049b18012269e156899d9eba413c494c2d3211d1d0ead292328d9b1cdc007838b0f7919fe33f844e85df0e1c177434f869e4692332c665146d0d363668361069a2b8a31fc6ed293a383471985d51bca10fe35d849086070e4c2f3800f0c4610fc18180cd0c52491c996892911c626d4101815b14720ddc4c486f30c7e1d0a4cdca81193211dc655405388c2014c05d4973a4e24d8c3a2467b8cf650824a7c3c50f911aee2eb86ba91bf313c5f08a81182611d61268474919b189400781c3076220042e548b18266049c54945a7897a169a196c22f065922162e69213001121fe377952481371f1c04d932d2b79211e03088b0806f15f41138ccf07da00da41cc67313b520a635685ca904349c48b8833c902b08e492246df81321c821b7c36f06c62ac2346c8d30d1a25ca28dc6a10dbe196a0cdc1b909224c3c0cd423b953642847c142338e6627ac4df419f8b2a409a037c06f0bda0de401185eb033e1b9436e848d055a08cc32c8838833f01bc2f68379091a0ab40cf81eb077e034c4b5419f8bda0de4156848d00de0f04069851b04ca25ac11d8273033e1fd682f82cd211d146e1bc83c101a617b4156848d04fa25aa037c5ed06f20efc03780d304fa1234156905f209e0b247e0406f8fea17b41bc832d2a0612341568dcd0a36074c084813700dd1fe646f8a268feb0de437381990bda146a373c1b713351b7e37386df07fe28623f4c391027224ac0044219951a11f4663402d80aa086401647e5a3521f2611c89c08eb3003c00680151a421d623c4c4d5124912ae09c8db8851f0a3c255884680df008c03747638e221c644538432806700cc9e589b08e5b1a949a64603837628922ddc8cd17d911c623683af010d0bbe177828a88cf1bb444e43578e6a1b742f386210f122862151c03f0476544a0abc07d00c207dc1fe81df054600943bc81570e410c26389904e810f021c56a42858642253a043ca63010e232c1ab4087958e0c241428aad255a0e7c3f883190fca021c56c430995860a145568309073e2b1a142c28515ae2b1c1cf8305129e0c5456c443f87261cd40dc83a50ec6080caa74285850a2b6430b8ac7062a2672142ca2f039e4f6c3fe87a5158e1fc43f282851586185c183899c850b1cb40438a2f158e232ca944087810e21fc36086bf159e2b1456985091052299a043cad508ce2b5c3048ac10c0e2b34517843f010e2b6456485f90e221ca49bf929d0fea1fc40398821233a1f245568813252607dc1f68ac71b560a12233c43f010e2b6456485f929b220543fc8a2f1c0a2b5221fc43f1591021e5648087087f10fc566860715ae11c4565443f88ce28ba043cad5110a269c0438ad7087e287c567443f8c0a182430186070e0620fc310882b09ba0c1418f843e810f28bc0e78ac90e0617e43888885010e16ec99385a50d5e13743f48ad11be62b32043ca2f039e2b242fc830506422b1c0438aac8b7717e451781cf0b75269e51781cf0bf2269c9778ad6934f269c3988ac6934f28bc3038acd0c122b040e78ac9134e299e26e8ad08b772b6c2dd8aca94c72b545658477145d1c9e393872d17351c9e5d487271755296e13a946e894f41247db905320ae12dc48b41e18bb6006cade935303c21f0c2534a47889e11540dd897a938b06e4178854c938308bc11d8008936300cc0f4402d805a4f7a407c1e10e9e26c2187c109020e0784012880f061d26c6130825f0a8e1502496c5db03c2181c43a88e326a651a400988a508ad238e06687a68a6315dc4e285308e8b4f443a282128c6751643194785801a005403f40d38bda02a202ec05d01a51d960da80fc8c17182c3cf474d8342238c20a46f78c1620c22ccc0690ec9140e83a8ea507e6426a17ac1b905ea1d32159c6bf0a06140437b82b2874f0e9ca7341f18b3207c234bc6970f090d5e56a927d158d0d56496835506ad24ce25c9157148d249e4938f568b6f24cc5ed407580ea16da4c0c6a11301156635687568a3717344d8855929fe2704400851a92774d3c57a4921924224ec0a48bf09243248449d485790ae11b252bc54f07bd2606a8e865e8a1f143c55e47678d3a1a442a487671302183c36e84909417115c04c8a0b01d122a637688a891bf0c4c1848c1e90b33d8c42c8e6682d305a45598b050b5a2c0a24ac8df1955074659b8b3d16862cfc59a8b4103a21252523d06120c6)) (q (ReplayFast.packedGroup 6 0x9ac0458185031207e44f74149829218ca0e1c5d901bd07063138621001e16fc07e8e0d0b86373408fc79f09bd03f600785bf0d7603a400583c1129e006c00986210c4e29fc0e094cb0d8a38344528dc3117e10945f88a5908fa2f72074c94f001e16fc07e86bb023e03a442d898905d2070645d81c103850ba605d862721161b6451840e9823e03f405d856d01d10a7645f8131870e048208fc0fd0b8616fc31086270c4a003c35d894f09be074c08f886b0eb21e7c44e88750f9e070c098411f8b86074c26f894f0b7e1884312800f027222bc3e58109075a01b41008065023e1f54959817713a507e626c812b0cee0dc20e1c1c3001e16fc2bb85d90c4e189445d8a7f036a06b43c496028263158437c89010bc903f63128131129e189c00782e50bd218842f685c30b7e137c417885303f20f543e580fd10d627fc87040fd801e0b94b0189190efe133c1c381b505d203f20fcc4df001e29fc0fc83dd0f9621ac35e41f989be07e409c88af075a01b4100811e83f321ac1ff83870df104c63138625001e0b942f486210bda170c26f811702620f54a028a7f09c2027c8454131853a253c31386210bda003c2df85c30c4a137c1df882f10a60f24098813906fe198c1d685a8826320bc0fc81af038204c20fcc57708060ffc1c38875097221c43588311084607e41bf896912b10f2604e827f251237d431a86630932184214ec5bf0b86188414e80470f9202ec00784df0f9621ac3cf85f4853b003c074829d0f96066214ec0e9001e16fc2e186210c4a137c0e987cb105e064c42981b70f3e0df2074c0e9001e16fc2e186210c4a137c417885306f503a600785bf0aee170c3108625053a20c426f882f093a03a4280429d801e16fc2e186210c4a137c417885304c2253c1e4879f053a374a1e4c62708da021c49186d70ef604dc23843ada2e21db46724289815e0a2402180b8869340fc83382bb208d0c9e28989408553259c15a82cd2089017e057805e8513022c45542798e021c24388819a8317062c6fa93b0815f02bc0c582791ad209f405d42798512376c04e8de927e102be04e8de9051202bc6b493f11bb502be04e8de906820a248f682790e0e1c3c37a838f0726376c6da8dd31b4e36f4368832718be29bc63080af181909e604e8de904f20aa21a2ce4f096e393210bc58d026a085a1a0c3fd03ee04dc025833182720022144c289061f09f49674289895604dc16b830f060a0a2419842df87fa0e3c1c88db51b7a0b7c5578b5086630e4402588d511c90c3e16b870f0e0e0e4c09b804b0d421fa42e642d782720ff40fb93a485534eac0db81890c9d05260a4891f180d0a461c781a9036a053c1e4428b840e2282138c053269907ee01a8d0883c30d5c0fd416fa90618ec3c841578e321c0c38886210be104460888bad0a2e2e2a088c50b0ad10316651836318c502460a784690681014e0a7838f001e13740298139020e042440d85470ef202440c6893b12aa129467185350e664bac086830f00ca54ec4404091801e014c083814f071e206c084877914fe12142a3804b0272049c09b84dd03a6024405e914f06960ddc062953b244e0a9403484a50f96025420d89090cc20a3a062c5f70e6e00243a183d08123003c0298107029e0e3c40d81090ef229fc2428547009604e409b81d306e6476c11a953b00120314048870b29162f141a2409186e6053c2f2959b0121031637f869d068e09c416b409186e60e3c2f281b9127a178c8a04053829e0e3c029848d090a024406c84e88123074c1c7814f09ba014c24684850e6e181c048872101a2032c22180c522324bec0c987bd0cde0e3c1bb87bd0e124ff444a84a5029e003c0f088ac818b014c242848d0c0e053c0e983730d9a0652048c053091a01640298485091a181c0e9838f029e1374048864708ae003c0628a3d24921cdc5108852818b1cdc2de866f24662be4ad24091a4e2111439084e900b30efc004405389ba074c15480530222024402c934f0a6a2094066936280b3016435587370d3a269a02cc09103a60aa4029816f018a14d436584dd0222338c205936300b2053c1c78291051654ec18f81152a4e0f2c0ab90e48523003c31e83871056112c274428b871e02440e982a900a605bc06285350d964d8c0a7888b09ba04446718059051644fc157844b0d320eb48f78785261a5332062c14f06ee14cc97581912a8e03120b7c09109ba053c1c781d302de14d439986c1124905be02984dd029e074c1c788910ace49c4a9d82a902221b2cabf828a8123074c26e82a900a604440a7838f03260654aaf8759270a0ddc0b7809124e22244a9d944c812311840e9875909ba003c1489191012215942f085dd2b5a549c4b989b08523580c2fb416fa70a05bc148940301890a466c993350e164644227416f871e21ba088c14f071e12949a781110eb2128c8f486cb0f9a49d42b38891135d0446252838f126e14d4276834908a6031444880070aca51a442f40c5889e177c2284053855213740e98053094a0444062893a822312940a781930eb2118425183db0d961f344d79274818b0aa402980c503761374252934f14fe053c1c781d3126e0d24198869909222672062c4dd094a4d3c1c781d31c1a219a029ca7f055201640a7838f03a6014c19a87210c7213a408880c5032a06444aa8ce30a6a) (ReplayFast.packedGroup 6 0x35a42c18217006a22fc0f487750eaa15cc0ae83411c1636d41c7837b06fe112c15b80a90dde129a225c38f25b101d602a802f0af6162c1f9807488730e444a9443786961b9c1a6443183be1e44304811d128510963c884908847470406981ee883308ac776440d87e60884adb440b8b5e26ac8f18ab085af0e3c1a68dbc844705846de421b88b61192020c0410786399a020c21500823d8c1e28f352336088c90986ad1ea5010602083c51e69010610a82270436399c7a2804105ad03d60db80f4881315eca6344038e2a166205ec0af01790fae3888602851b0194146420b8e1e10220bfc2110ace077c4ba820a816b010c05a817f015e15d217fc3eb05fd0bc6178895c87e31c4427b43e38ba2265a1f0c71111190f7638a889a87b712a412441a9871e245207ac1a901e90ed60078978873714341f0420f8696083a026c56b0099019e2ca806686df03a4315425f8aa6097a174c02303a626ca157c60714fd08ce5098087263628fa112d08f1f820b44827420786de2dd41b08abe82cb452c2bb8207055d058e0b281631e2605847bf41ff8bb609d4ac884e683930ba40e483b5135217ac2f68c6305d207fc1cd8b7704660f8c112925324ad0e6e5bb8ca1132a173418c905485d317b43c541c998c60f6c57e81c90bda327c397839b0f4220441ee83f10c3617ec1748c9687e317b464f89a90bd609942d283f10dde09ec4df83e3194227842d6804b13250fc62d2904707c7318c4d485eb0efa0c1c4df85d318490ba622c85ed193e26a42f585f90bfa1864608839305d2491c3ca827520c90f760e4901b1d821bec2fc85fb18221b4c64b8c4d248e092c9ac43db8bda0de424682ad20bd07fe2f681fe876b01bc33c41ff87b6318c64f8a7d039a3274156848d03fe46cc60841ff98c6413c64e81cd03fe4cb41da8c9683ff318c0ff959e87b7318c1828c9d055a0e7a1ebc59507ab03a441443c9920e3cb21c3c3870e521cac635438799721cc463743458c1e113c1eb85950b420d141c3953907c50e1e1a28565070e17cc0548dfb0c1e113c2ce8595123215ac3b389da870f0d14307844f07a60f5c2ca890280ff00f4190807e870711f49cd84c086e32f345ee8bb508622fc21a2c60f089e0f4c26f42f79d0a090c59c42e9a65a16849b1416b844205aa16bc06100fd0a7601e92f2805b15f41f9802c84270adc82241f983f214bc2918b0083f3270c65d41e591da27741f286f0838338cc70685f510b6176419e92470831062e37b8874830b090411e94cc8263003c305411f847a1d12082c62b0c0e19a207ed09b1e1241f47e48ea511f200da076c19908e103a608f80ed013a03a44a7818b0c6a170c2df8621020a03f208fc0ed013a03a44a7818b0c6a18843138625001e100c17287ed1a42134444a4105801e047a07ec0e901da253c2e185bf0c42189c312800f01fa0b942bb86bb0bb24ff207ec09d031618d4233922d070e1842076c94f01fa0b5c07480fd129e18843138625001e03b41c380ef05ca1fb42f282f7115d03b62e186210c4a03a407e8467129e16fc313800f020a0b942bb885b13121fb435d85d901da04c40c284d127f906161b8831b228904c60c6838281db03b43e69174820b170c26f800f0b7e170c07480fd0c42189420186750f3e119c0988539204e045c0838109026605e408241318cea21c207ec62501fa188400785bf030a0efc313841d0bb215dc1ff894f02610616074894f077e07040c288ed281e272a0c2c1c101fa253c1df86210c4a06141ff838703c9070607e80e9129e003c0e0821303f1061607e80e9129e170c2df86210c4e189400782e510b606141a2421384ca18fc76c8ee505b63c220fcc1f9038203f44a783bf0c42189410a818508060ffc1c3871f122e3b5c77382c71dd507e60e080fd01d2253c2e18627053a3ba476f82e905b646f479741c181fa03a44a783bf0b8618843138625042a003c0e081f9053a0d1410982e4868b07e417486f3113a2fcc5fa8651211d0ba600782810c7e071214ec62701d2253c0fc80fd077e16fc3108625042a216c109c4030d4507e636c940f0d69070607e80e9129e16fc31086270c4a003c0e082650fda18fc14e857710b6176413488f922de1ea43d982db1f7e3ec47d4843715e63ef20e0c0fd129e1884312818507fe04c20c2c0e90b7e18843138625001e0b942bb87ed14b22f742ec9441132e1354b0140fd81d2253c45f83bf0b86189c9d780fc8293351c2598dce81fb18d46e1821501fa04fc0c28d691b860fc43b440fd829203f20c2c4271b9905266a3814905a6361a0a4c2db1bb503f66a78d6f05b63842074c0e90036004c00585c30b7e18843138625001e0f0407e85ed0bd20b943eb8149030a29fc06586c50efe0f7c9d1867510a607041c8870f0556198c32441c181321b7c2748008830b003c31286210b7e170c074801301fa17a400d800b0fae052431382e50782253c84581c1030a370c212842b038702bc31a41c18c4e03a400580fd0bda09941e0894f0b8608540e08dc31afa245c33183448383189c00786250c4216fc2e180e9002603f42f4801b00161f5c0a482e5129e06161ff8387115e1be20a4d54b12b6084a07ec0e900160f044a780130b8616fc3138625042a003c07e908b038215dc42d89890bb2103442e809f038637342a481490db2)))) (q (q (q (ReplayFast.packedGroup 6 0xf947b641e7805a154c13140418e66009c0ab89db07660c8409c84dd0082069e0f7868c808304e409e834b034e02740f7804108b2450c09089b70419010604e81ef00d60c1412d849513a2048402085ff096a251c0f38fc284b7096c2d7826d00e6123474e426d94ee49f4553425b891a42320d3d5e9069623a4246908d034e011c0b54157805a27b2013c02d0ce60c7c013815713b6229c0168027063e19cc0ab89db001e0a6c1c689f482af54ec136831f04b61a8434f4027804e0f9c913402784b6055c1b684dd2a760c7c34082a9053a411c83290671d2a49c42bc822920b620dc168802722c23ee2154d53b04da096c18f869e853b54ec12d831f026e157c3af4157a44e0a94a9d800f02ae166c2ea857682af0c7c91382a502ae097c1e587370bed097e33087c082af00b4a9d800f0b2e055c3e184fe84b7096c01686730e661bbc426849b04be18842f9426d845e07ba12fc31f1072096e1c2805306f9095e1ad8087126216da125c24b208a0b647b58e6907e63dc2125c2bf05823d92113cc5110f5088e7318b8316ee148c5be4221805a13fa0dfc709037d087e2f48609001e09449429183036a080c2bb88530c8222b210ec02d0d31086e074824883ff0c0c24241fb805a074c38e41f588f220f20f9d28d061505fe01681df110e02a40dc41618c7205fa04ec09d02c21d220f4c02d0e8d07460e9882682c30854929809c81532004191409d9d0a074404e93b71e0d02760e880a9042a3a1410d92572382401c0f4809d03ea23648d481ef084609cc0f9885904ca40d4005816103f6109c83985132bc243849bd941918a107ee041802f276a07ec3a9855d0f02473c192836683eb08546998e8483a3085474281d1235221620e8c1f503a208540ff8e8483eb02a410a8e852382401c0f483f30af608840f792010ede07d480580e704f623640b082ea83eb02a410d821724ad07a6054821b24ae07a442c84bd0966074410b81f483d302a40f4821b8452087480641f593e6424a054ce85042a39fc751821f24ae470474b81f51d4a46a442c80a909663a7c10bc63b27ad02a60168ea31d0a085473f821f24ae07d475281f3008a1dbc0f78265001646a442c91c11d2e15ec2118d33015209cc46c8e8d02c2020c0fd8427084210ac74e8e9b1d4218a431184f10d2622720face8503ea216410a81ff9a660b6446c41f59cfe3a8c10f81e98272495a0e8cea513e2403a0e3c22b03e5070e016869b0d1e17042a4883f0be105263ef8205029106f630393631439061e016803d030e0a741f58484836f00b412f414180f605020d7c2510a95019e30380672c05069e2d29471036e069c0e181ae834f1694a3891b9034e3a140de8e9d07d2071c74c41bd87ea14da0d3c5a528e2069c1fa83ed20ee06f42b184dd00a62cdc54b9433019a2cd40e8834b069e096c34181510a660aca0ded1b90d6a1b648c78a5b10a20ddc31892af2546024caf341a7834e3a7423f847d1751069e2d29471237206dc51f81a71d3a11cc52241a7949a16ac52785a5001e0fd47e086b50db209b42ed81a714b626fc1828a40835f3a742d2947123723f0411381b7035e06f45098a3e837b46e47e0822707da41dc00781bd03d2137459b8b43019a1cbc9bf91b5166107a62d286b50db2028413685db034e296c4df83050815070e8dc83e907ea3a640e18e85038f463c42841c388e6291423f81bd957602845a241b79e020fd472f41af9e0242347e08e9d02d2158c11380a1149a293c2d5896282d704fca38414984ae09543f540af945a16ec04340ad80f601f42c8408584364bda03ac2a9069100d6846858920ed00b61df80751b7200b46f48d271b6a02bc0a4402d810a0ff403a8db9043e16940fb81af036e027401680ad11aa091c01a8ddb0d1238648d4819105bd052615c8d46806b370c01a80751b7202142bd83fd057614646da88072786382c3d78149077502b605681371a8d02b603a8db9015a386415c8db4815b01d46dc82d31bb500b604e80751b7235a445f802d026e0b3c6a3402d9b8602141fe802d1a0901d609f816b07fa02142d288d51a0a02b402a8075037a35a40e388bf014a070a0dec1af036e07d469380a501464b3c3448191010d01d668280ad010a0ff41108dc3005e169446a816b0af607dc1c8840500ea185c3408323048607d46938427091a37320b5c26507fa02142d2838f01a604fc46a8d0518a201546de81c70d1235a2056c3fd010a370c2bd85a511aa341402a816a810b375c0568085013a02bc6f48d47057e36d2042c0851b86349c2138d3b1b9902b60de8dbc810b07fc0de838f0726369c9578393071e4f8c6e48dc304ca088c0578d27006a021416b815d015a1d543ba8e151b86085c0f442239b7a0e3c1a686e7013a48ea0ffc1bd071e07fc1118dd71b7a22cc13e8436844707fc12581bd035e06dc31a88cf013a06441408223010d07fe12581bd1b8602bc0ff8217119e35a4693861d01061dd43aa92c702ba0b5a0ffc1bd1c16375c6de8db503fe0ad46dc42238446351a1a0c07b00fa00920dec1bd1a8e375c1a08db506f607fc15c8db886f7351c1a08db5058635a21a0ce191bb60b6c1698d691b7207fe11c843883d318746b441bd815e349c1a081bd1b8610ac2108dd31b921bcc9df41bd872606bc0de81ff1b4e02bc6938dc3284a) (ReplayFast.packedGroup 6 0x483c3fc8b5b09ba1144025828e817f09340148ff1034e063c0dd80bd1fe2003c23685db012602fca3441a782ea053c42b418f87fe00a2041c24d00523fc4041843322f205e423685df07fd020e014817707fe00a40bb818103121c2c3818711008209347f8800f0376177c0418a0d06022d6c083810913b61de414a40838526116a020c139005300a40d386eb0dc60a742e48029034e1b8c2f384aa8053069c375824d03de00a402081a706ee09340e9811504c100a60f6818f0082073447d89dd04d200a416988f48053069c0e6826911f60b741bb802902420bfc16d878f22c63b947d88e7103ae162c7e1808300aa0e9c9a041ed80820bfc04e418f808209340f681a706ee063c14f82ff82420bb44f0429f813a07b4090871722c60ca45bd8a49173a199c5b74041849a0a7c38881ef05fe2784191807f00810bfe12681ef034e1bcc0d381d303260cdc090429f834e0ddc126837b05fd073612682ff034e0ddc8b18327049a2f4412681a706960ddc14f916318860d0c0e683650f361e4c18e4365872a4d441898b428687295452f8a5314ba4d5c9a84327877e3ff218ec37717820d2c14f9163230e310c5fc42ff83de0482130c5db09ae09820d3c1a7049b0934171c5ed0919093612683790bda0ab482f908f02720b34827424d8bda0efc06982ad091a26720a9c15309f25442106c3fb1f8251944e440138c461c0c1068012843b266c10cc21908de2a2a009c5d90bea181ca5b801304ca09ec04a86210c0e339c30b8a7f1f82423483b80371d390476304811d169e0022106c5d9001e17b4379820d0c0e18243028621296e1f1c20991930c8a242c456800b078223bc3348bdd14fa3044626809508e908362f685d9001e10ac400836f07d218aa105c3c1001100761d5881f10aa31c45388da1003a1fcc0d29310817332ec5418b0118d62f8c3928365034a2512044c08919762c042968caa811326b44878cb080ff003c03f80890cb2023636e84248113022403f87370d22022e1b385f481130234045807f0e6e003c132804704fa09dc13f86a1247e541440b83a90c0a18f46f68089244e5332044c4310012366c09b808905c60834a2a408d8d4a01fa044c605001e13fc04488ff05fd022e313862300fe0e3c1c686a50dba097a03fc3db00fe022c05c80430c46189c2308047276e0bdc126821d1a420484105868c811701fc311862707b6118402393b705ee0934045808d06b509363e0824c85ef134488c424d8e6e092421c800880ff011c27b83db0e6e1bf4a82884b0c124edc126831d04d601fc121426b88c21e5a03fc46100fd093627b873707b654140828609290e212c9db86fd075204fc126826b05da24aa135cded013a0bdc19380df29d248b41354327813a2dda126c4f72a0a212c09f873707b604143049487276e1bf41d48ded0d02140404e82f7169610341268b5f068648b406f8987064d103604e8617206640d48178fff1d1a3ec473694e90819140627b83db2a0a182423094ea89ef1884110800f0b7a1aec1edc737001e09f42f4827f10020f6c357843722890f6e27b827f0bda09dc13e804704ca1cdc18286ad01d60ea491f8605020a140487d8fcf07b6027415788e68a0337b4356800f027e0bfc27fcc5112e21b5227bc5e90e6e003c313882b04fe09f409c868c89e303a42e244e98d421714074958e89b3133c26f44bb89a2003c01e874f106a12ec24244d1811602341fe429189a206e20f1d4670c7a20340f191a9259e01243308291269a0c740a491dc803717646c1801b2b69078635081e087bf03a42554095812a1362154c3df08920aa2273c12b06064462257c4730835094e007854704a612ba272c00f00fa01ec0fd44bb801e111403181fa895f1d3c0d8440f83721afc20741e18dde008c0f044ad8f2e090a194c771095e3d7c2568f64858b220c72382c5065112be3b884af097642521a2c345278e580a016c02d0fb11096016842484f300b413c418b805a062a0f0c02d03c104c6016813089c300b445844d9805a1b7a26bc02d0aa5066e016819a89a700b431f44c1805a146a1abc02d06ad12ae01688cc887f00b421f44a9805a24b2253c02d0f2912760168530893700b45234499805a271224ac02d14ad0bbe01682ee85eb00b417a4493805a1d9a248c02d12ad08260168208891f00b449f447f805a222223cc02d0b4511ce016897a88e300b42694469805a14520c1c02d03050916016824488cf00b44974465805a1af21f8c02d07e1116e0168a2888a300b444a444b805a277a079c02d01e5103e016840e887300b44e64437805a22e2178c02d05e110ae016884c884700b444f4421805a21d2205c02d1121101e016889c87c300b41f04405805a224a1ffc02d10350ff6016872087d700b443b43e9805a1ae21f3c02d11490f460168860879f00b444543cb805a21f21d9c02d111d0ec6016873c873300b43ce4069805a01a21c9c02d0fd9001e0168006872300b42a7438f805a123a1c6c02d09210dee016854c86cf00b42a440e1805a03821adc02d09d10d3e0168498869300b42494303805a101a16fc02d07fd0b5e01683d0858300b41e742b3805a1392154c02d0e810a7601683b0853700b41cc41b9805a06e20d8c02d036109b6016886c84c700b439a86bf0761096e275865a841b0adc1678f711ed6)) (q (ReplayFast.packedGroup 6 0x69e1a69062833704bc22741978b7209220c3c6e5037106060078565051505f613d887e82a706d4505414d8e9a210a087c16301f102f605e846c81f32bc4086810f161a28dc07c8b0a821f2bc40a68afd16222bc43338a36821b04345898b11162a28dc0a9810f29fa2b748da8e04821f2bc456f8b11021a2c4c51b8481039e2c5426e8b0d021e19ac57e848d270237cc2668b09078e4d8c8da8adc82a72bc455a8313021a2c4c588866515e104365888a3715e20434182866715f904365888af1146e2bf423e927d069a2c5444b810d0655023640285e70ace02344df414d89ba0c5458a4135894a33948bf4129a11a08a474e410b80921984002810a824b03a4121406593ca019208cc523174504566288e77044502fe3948382816717b405940b5837220c422540b3800a02ea027c0b3009d02ae4248a6508fa1c32032c12702660c0c0078d4b016a01943e5408f81d201be35084eb03c21972014c7e51301004e14180ab0f890016047802900261bb437781d3022a00140378043024a07a2037c1d323f21f440ca85410296511c05f400580260014138934e800b045402381d300261bbc376808f00de00a4007812923f247ec0ca8303007a05440a5827925e65724a23811902a61fe40024129822a00a4144411583a6004c37786ed011e01bc0148199032e476c0a881a7012604e48298bc3208d041636e86e506ae11a2047c06f005207ba037c02900261bb4377806f259e4edc0cc406f80de003c00986e50dba023c388819a811f004c37786ed03321b74372800f011e19640a680c8811f004c36e86e503720d9c37786ed001e15dc3ed859b020901be09480130dde1b7437286ed0052003c037865900fe009c19081c3011e06140838109076901be00986ef0dda00a4037831b022a02f4047406f80261bbc376802900de023c50480e90191023e8fd91f90fa21392037c12900261bbc36e86e50dda00a4007808f026a01bc0a6c357069104d636e86e504d5023e97580130dde1bb4014800f011e080409a87d124921d8c14c4135824a121a047c08f254606ec24387d08253004c37786e50dda00a40078d9f272e176c9a7863d10b61274101810580de0902071cf5d006a3a7483b93a90f6e038a064c1390191033e0e984d7101d02fe363820f057a3cd2037c243025204d43e884e5048500a603783bf0026003c37686e50dba17b42f5848d0052196441f83910926137483d84a101be0722014c5ed055a01bc24683bf01a6413c009800f0ba61bb41bc8b5b1a36212483d947100c604ac09b87d103f5004e009802906f217b4156848d0fea413a019c2cd20bd00a60148033031a004c967869e806700a400986f312bd00a6014803300262782014c033002600a49db810481071c6c08c403381060534009802902fa02fc375817703021b8ca1280cf04820f3c0198069001e0be40d880cb0f95033e05f86e30dd605f40a6800f053a0faca40842b094e19c433685d9091a0f8a05fc43302fa004c01481870356033c2ca89bd017d06ae22a844f229e010c9794187829a12320bec01302fa4bac1bb946b0d3d05f60a6848922860754967820c829b00a407480290026033e96780c9826e0922041c0130052020c06780c902fa0414083810914ea08040a682e882fb033c06480290c12004c9db8d0101d2446412440cf83a6020c009802906f201bc68d843303ea052c97440c9819e03220a6c177020e04242a383fe819f074c041800f029e4bac1bb8259019e065471d87ca81934bf4064860d0be504160e98193035606d427291fe8193074c04180130052003c14b8299040206d40dd80c9090e05340c9807d03d1033e360876a810700a404180cf0e6a18241b740cf8106041422980cf0de6004c8a1896b276e55bc0ea92cf1089041629986b7248e1042067c5050052004c0378d1b03a61bcc00780b1204a04ac272807b004a034445486e10dd217ac26f842119de1f12041c2e3005207fc2464013820a0ddc067813900261b8c375817c8027004c082803388560de4a404013820a0ddc1bc8083019e04e4014821502ba1cd437986e302fa10ac30386230c12004c019417d8e22126409041058272033c34640838106033c09c848d055a138a041c083027200a400787350bda179c074804702fa061c1bb86e3039a188c3048013020a3a3c06f88c0839b108426f4187808e17b46908735087a10cc7a593cf05ce0e94499417d805217b423080e90bce1cd40678139001e14cc370919102fa0dbc1c98421110e061c24288e3095905f6303862314fe138a067c17d019e00a4041822b0472188c242818f8262137a0bec0cf0e6a0efc0148239046e04e43159445276e034c303947122c229fc005908f1eba41b49a984bd25d6237a02ac05527c1033e09c878b22c2003415681d525fa123497582b1131900ce9578a7f006502fe074875681070c840144041821207ea019c9c70db2423c7e08f0120fe16040194029849a00a404181bb017a00a4025824d0052020c0208093001e02fc06580cf0f9502fe4398485083a2612049c17d004e27a459b83071665020e0148139049a00a47f881d30212038434f4041805202fc0bb83ff017e0ddc0148189008209347f88093141a041c0414093812618c2041c0bf06ee020c01486eb08ce1b8c0bb818d03020104084854708b6) (ReplayFast.packedGroup 6 0x3f2202bc96d0bda108a02ac62700ee03a42de84dd0d2a154439b800f08b229fc30380b500cd014633785bd0ae100d63bc80250efe02640d84033a9da16cc7fe402f88b20ab4b018a7e8057001407c402998162ff2010c02100ae00a2010c029007204e40108081078a41b401c80290272413c00f80771d3a41dc015822f2012131c09a9040805741dc01c80290042423c1e2906d0afe01dc74e802f0272413c00f821527324232014c033078a00cc01c8f5d003e01dc014904f041a1294267907709863a740158215010653943a580e30e7608bc8be900880670c24014cf5d006600a44da908f26060b52019c01f007201dc11c8217211a423c1e2906d097a00d2014c033078a00cc0148f5d003e085403b8e9d20da548401a908d01d208bc11c9009209e0154106404584fa0112019c01f00ee00cc8478051049203a435090cc80a300cc84786a5272a00e2019c029136a3d72014d08b005200ca010c0f1004100ce01c80f100ae0f14836805b096e0142014c01f00ee03a40148033211e1a8409c90cc806700a4025906d211612dc09c80788053012c836908b0052423c25b803280a3423c010c63b0215007e1df805109ba007c836803901be0084072908f096e422c25e8f5d09d617340f691f709de12aa072c6a109d2096cae482630b99008601c8051003e037c072800d004203c407d811b1eba039c0f683c120da548425e908f02de1302028c039094a014407884df01cf410406f86a1211e03bc1fc40518072129406f807723d2190c275805104421ab41df811c81cb165426793a307b200548f4864309d604bc11040df81be03940738fc11eba00e426784a505864102073c03901ca133c25280df1eba03bc10b820d209d039606f908d003e00e403b8e9d01ca03bc10b80e70452413a077cf5d003e423c1e2852a81cf007c06f80e500ee3a74846907707da00e407184c3273e35d2072cf5d1f820b3c82782d513923d7407293032a41037e8d480578272015a040c2030071016e09c8080803f007c7ae804b00b646a403cd04f1f8203bc168908e80b7039c00fc01f1f8203fc4e480df003f00e402d803900ee0f1401a908d00f201dc74e802b211e0f1400f87a90e7600d4846803929ca41dc1639041094a130c26e917d2426402200fc03900ee41b401a801f211a539403cc4bf102a0024a81405b842e01dc1e280810d42221202ac055076e4edc477403380ee00ca01cc05b00723f044e4805b007204e4112403980b6423c01c8f5d00ee0f14844906d096200ce01a908d109e413ca1280328073016c03c83c5007101e602d908f211212d403b908d078a00d202dd08900f204a40a4805b04263d7202dc1e32082016c827414980ae04a603c908902723d7425983bf20d901e603c8f5d009603be09c80810d4204e482792b30c6e18f40f9408180ee423401a805680f301dc74e802b01021a841df865f01be18f482082b9057e413c82f91c3073a01e2040c0ff00ee4234072803500ae1a9404040e5878a037e07f8fc10e260b0c827872d2081020e1078e9c80ef04fc03b40819f823d7416a82c32656410203bc1371eba015c100925280af413c7e082b705a20b2402b904080ab413c41694e500aa41b42ca82a3254a13a40d5917f1d3a423c34086a7211200e4017857f09623d7402492cf01de4ccc5e282650bca0c940d7856d03e2185483f8435010201dc166878320be09bc8194081a0fe09948368819103a1e043d791c5077a40cc13b841c80ef012496780ef26662f1447585e5035e18b42b681f10c2a113432b80df19c6060c367853c80ab5394309842e806b3a740ee906d0b4a208c3d48781006a3d740248077208203bc02a904f02521a1480480e5211e4b3c8d4863d101a519c132814907c20ed41028083064a059481980810b9e093a072c8230f561cfc3d6880b07e605f202ac04920da208c1f985a5005e071c804809d00a901de01a8f5d00ee0392073c1391eb9039609c904e80ef00d47ae805b856a509482f403581fe039474e8035209e0b4c1658057a11e417c31e8df0806b41b439680ff10461ea43e9873b07e61694017908f046e41dc01a805727521fbc02d90890f1a18bc07381d703b2402481988f1045601da073c0e7086a1f4c1e683a30102100420b907e80b716948bf85ff05ba402404e805a81cb3d7482080e520da1694a38857b05d60afc0ae905f23863c0413d8786846f208c3d88751005e16944a49009013a4fb2101c8eb2082423c15d904e82fb01243438bd505760b34101904120be34fc845407991de41b4ae08d3300f205f410a82392012185c84694712b6d084e25983c520d900e68479089042626d407382371d3a41b401c83a12a9a08e440a920129ca41dc78085a700ae1ea439c903305b209bc82f42438b2a06aa11bc13f209e24a4047898084270b4c827420fa9ca45ec83b420d85724102100c237007e413c165820084071b44100d3b320bd061ea7691f7051d029636e818681472a2451a8a8314e22a1c32886da810f028c052808683ff1c04384871126ce0d3a0fac2cd05963d92022c04525e507b62b281aa83d3088414e81aa83c32a1c5448a8314e2268c51a4119ac06181c33d411182222e2408c8ba683ab25bc79e8bad0a522e720e6caa1141d043e1c4810e83930b4410941c38f463fa20d5c4f10b95))) (q (q (ReplayFast.packedGroup 6 0xe600b8373020e0a040488235021500a682b89f716b5005e09c80390052000c0838109024e074c0bb81b10a8e001400b8e33091d005e01c80290006041c002837d00a6012c0c4818d1fe2003c00b813508761f748298a0d1241005e33180168097000c01c8029031a05dc0078005027215942ec86a92b5a15b40c48ff106fa0c94029804b030e4b8c4be89508073049c08381090bb6033a014c1390072000c0498005208e0db4029833f0052415a01cc003024e3fc405e4003827201d407280c900ca04dc123804101c6012c132800500a605740078039091a23246288a8f00423be4832800320b100e639b838b00ae0b942a295050c76181c53f80388193509406440e580ea4b3c0644065800a044407f812701ca041403281f701ea04dc3318e2f0252044c08d894d18cd04a66388a8919760c541cf8a7b1d65046e089851f129a29c46078a4b039e1fc40b8919d0df6204a089cc6b0d162a0a088c0f5000a32bc6378cb9197a0d8c91e410b820e483c0ff883a81ff04dc03a80fe820b04dc03a824681eb04dc03a80f501ff091c020d271022e010207ac13700ea09241e2937a8083041c084800f00da3f3c3bc804081cb003c326848680eb01d4007810702121de4074914301ca008203ac07507fd03c6007877900ed03b6156802081cb03a42464075800a01d407481b5036613940ba817702a205e48318147091a2a3a03ac151029e05dc0bc80e9020e0d6421480750a120e6c28f841e80eb04e44c08965065a27dc155807481c70c3c09b8065047d0376313855880c3100c03040d381d206f2061c6ff037d02960898140813707d411d408f84621eea042c1b501e9020e18d818080df077c0b2406185e6116a02ec70907b90156238826c8087077c0b6403d8086138201dc2bb05a63cda016cf65208a0ae416240238bd2008a00fd253026e04fc00f89e0804701544d0401f80de004c0168023013a57a400f40138046004c2a88785027e003c047802d004600ec34e84dd010648fc6ba9253007a0d1402e941d07fa01449ff84fc807700ec0478023013a026a01dc13f001e023c01680230786488426982f70bea38cc01e809d0bae17542ed843f083600949e280e507922cea016c02d071e008c0098660805b008c00989ce8047018409f802d01c634940118691071a029412f402d83be159c01682108047198c36e80610dca0f2c3778023078600ec06985d28077018409b88470abe1b7437283cb047a1bbc01186ed027e00b442d80ec805b15b431e88b4802704fc01686ed002600142a88835027e1bbc095813b026e1e140118105078617b42e9803b0c7a494c5ad8f5302c605a44c5403b8dde008c2f585ed020a1b7400286e50dda20cc24683910046137c4dd84210d92450cae483f10346106c07c402da4421bbc0118013020a1bb41e182f7026e00b404a92e3013100b697e80ec80271bbc01186dd000a1b9437683c30d4a19643508691071a494c0468157005a08242e88013231a027413285850d0202142428905220a3fd4898911700760f944f3408380de273c09f808303ee23fc06185e90cc61cdc053867d04bd030e0078e330bea10fc6d44083939e04fc037809d0186020c50140d7834612bc07c40c3813a020c04dc0250bda196c1c7802081070094095813b026e1e141e18071001e023426e807f0a6a128c04d864b0106108c257409b801e02340ea89a1097217a459e8b9d170e2e84524872322b900f62a8809500165012012ca11039a28aa005c0590bb2002c20a800f004a0f7c38486c309ea20c43f3819e804b176400584150c0e003c01284410c5211e40c5880109bd009600585d90bea10541e1800f114204dc09d812b004a181c30b9515007e00f404e80c3013626dca828799040e2d6c1dc40c38c0e5414303800b0bb217d420a83c3001e228409b813b02560094a8a803f013a00f414080c302b648dc1fe8b5b0892187a061c34b013a04dc00788a1018651e42838332818702741cb81cd00410096303800f0c2e0854120807d00f609f413d8273004a0914a0c81d1056654141438449077221044244095801e023400594050c0e063a005c00b012a082a053c00f071a2682015c0a7043a148428e802a814f029c23e84771946147c64c40a7814e148c2378a88814f2a6428f8a8c810f194c0438a61014e28ea050cbab014203c455e80c316ce051406b8bb106ba1c8c06e8a4e81872e3c07f8b4d01ae2ec40788abd149e030c9a440ff81ae2ec40788511157a09445b98369149e491c5cc846b24c5035e0788abd01fe2ebc0858111168e0dd43b98b7301ae340c287836124c5035e07f8baf149e03c406b8abc822303c455e81110a4a2e3a088c0ff0e4e2ebc0788abd039604443fe855482231e946f58b7282172d9c5b980f1157a05141a88a4f01fe1c9c07880dd157903fe2f680a081bb496c5c740a181e22af45a3836b149e2e3c23b8b4701e22af429280a1039603fc95e80dc81ff03c455e81a5254103c65278b73000a2ec4078832f171d03c65b98363176103be1b88a5881cf244c1fe40e597162e44088852719ee03e2071c01329d502d64ec83108133001437783af01f1020e5228b8b172204445c481cf0d66155a040c6c1110e06a203bc48b00ed01e653f802080ef450c0104067891a008202dc89905f9005e00b81c913fa) (ReplayFast.packedGroup 6 0x7644380a90371005e01c801d002e1cd401082af0c55007600a8017017600340f7800f0c46189c0138029003a1212014c35f019d009e05880c90645007631386230bce1cd407083550d8202040bf89830951005e00a8305002e1164313801d070a232c0704017804e06d400a93ef2aee00a400b85388053009c0da9577002e00e401986a50051005e01c802702b2056c318801504ae0e0400681ef0082231c4cc8123002d010600a8257070200340f788d6806704e400681ef002a0e14465809f122100a600680df060a003400a8027028606d4abb80290246027c00681ef114500a600e88c717be118c1c38c7303c213244a28b00804f38cc019800d03de005409c813d06b6009c02086a501b20e1424281c4804f38cc0198015001a0c1409e835b0182010400e802711ee070c11980a1146600a447080bf1401009e1828015001a00cc719813d06b6010400e8e33013a009c24780d10909010601280552b12027200ec1db011202e4917801d0b0e2bba013c1ef11ba027437e816b2b12018402393ef0e6e580c5549459051a16c44ee401784ce011c2234015802a001471983d5001a005400b8027000a38cc0f781d3060a015403586290c46121402088f30446235c04e837d0806123c8c081a080830efc020406b801a074c00a8017004e0014719802100ab11640128a7f26c6123c04e4027800a054409c814f0296003400a81ef1c1a0df4158802700fe14d40cc40279406184200bc015001a009c0028017006738cc1ea4007800e0aa200bc0170042176401288510139009e006801503de074c09c83050c52188c31384850882111400282ef004e101c0904027800a121422c802700a6210c1be836d01c2045200ac00d0272003c2f685e9002a005c22c829b0c52188c242844100aa0c7c40088430372027418283bf0d4a1374019830c80ab121422281d3001e132c2c7835b04ee0cec2ad401783a600840128a7f055e03ac121809d10a201b42d091530551005600a801700420abc07584de802f17a400681390c46121404380e5090a188c31485ed05360d6c06c8323080e0bc409040158bd217b40e9800d02720c14007811709ba0efc4dd82a1278a005422c829b0c52188c0b98e2f0122015404288e700d621e402b4015804229fc157802f043a275c24d400d82720c84074800d03a6005400b8099017a4cdc0108a7f055e0394092808f01c6115424d81bb01da13b426d84de81db51e413f805681c7038c93840e5a76e09ec97d40bd8132005c00a800d03a604e40078005004238cc53f80bd0816038e1df84cf1ffa087205ec0970be9026600b800d03a606cc0da815108e655dc03c4017802a00340e9831b0272026405e81b3036a053c00b83bf000a03a4113824b11b502f604c800d002a074c09c8191276e1a3204cc00d000a12140e9831b013209fc9db817b017a049204cc00d000a12140e98321063604e404c9237029e383405e812522c2501c462894a817b38cc16b80d106b5026600284850c4618a40e980e906fa17a413a827b248e04940cb808703260b5c1e7859f0a86409a043c1b5259100560068321000a198a006c321027200342f680bb077e0054376865f071e23bc04c4015801a0efc2f680bb01d20c8409c8015124e140c2e380af0206021c07c4015801a0efc2f680bb01d204e430b8787042a00c476c8efb1e0e397c78482db0af63b942da8418801b03a4190831b0c2e0c14006862900421ed407280ed0146038c1c295e304fe02f413d833d002903b6006862901d203b2072c3210cc50036190866301d2003431180e501db0efca3840e5801a182407483210c2e1b5407183852bc609ec13f8197002b38bc07e400d86de03a4182800d002a03844658287043e0cac1df81732772065c9db8a0481c30efc46d401581d20e141bf827b043e065c1df8172801b0c8418d81390daa03741bd85e5001a0054070821f01c60ce413d82f50249038e717906681c30e148b088d281bb1b5406e838510f5037636a887b04f60482067cef911ae258a064c47f070902f6092827b151d02d606583408163179c400842a81372e1c18c8cca812f15b42ec89f88073037401086ad025a04f401c85e707be090c35f8473005d00e63568038812713140d34091926e0a4203bc199021d01d61a389910eb900ee2c981aa805b0b1401682d1007501a604d865480bf24744bb80b480af000c0e98194809b0c14025c0030161010609f830502e60374a72403983da17d2014ca51168611f451f4017866a1242001c1d30212041c001802900be04e40258039002e010403a85e9009a015c13a8253131e0544aba9333029a00bc2429140809b005c0e98109020e000c014805f027201a40da85470f7201341d94075820e042407880750bb600142f7407580be005c034c9e500720a0400181d302ee01a40b0405784ea015a02fc0030212074c02f8177058201d41e0833080eb074c084805f020e03c4070405f80be019624680ec80bf019401c80170502017c09c804700110196083810900ca29d4996807680cb005c13a804b002e074c02bc2770bb6025a025c029002e041c08481d302f2012c2ed8253024e079a025c017031a041c9d882810073000c8d440298272014c0a78017000604240e9800f000a198c8d483c1058222140af8b9f007209543e580690051)) (q (ReplayFast.packedGroup 6 0x157c98693b710d2008c42483ee8033005c0138021077e181c003800b08ae06d4313937b026e006c00c827b04e609f42af80e500ea0a1c24140198042189c00383bf26f604dc461800d00322d5200dc0210c4e0efc003937b026e230c0068b55261a006616788d0802f009c01083bf0c0e001c0058457035a06ec3d3862700324dec00b80710056139c98681e501dd006664e8c63018a49f200bc0070042189c013800b0c5200343038457077e06ec0da800f16aa005c9bd8043026e230c16788d10abe039401188fc80174fbc00580210032003c006801b043609ec02685d9004e0efc31486270c0e001c29f805f084600cc4158028803300340108627004e003c2ec8443003600dc9f7400b8bb217d40138021077e006c22185d90c4e10d4003800f0c2e0034132800b0002006401bcd1b00f6039a000c2152092415482584091006202439d877727f2000458c8e93045a3eda00dc01f0042189c00383bf002e0efc2ec80270042189c303800f001a4fbc1328037014e1f04358864b0072057c13d91a9003601340ce853f03f2059a01cca4317062ddc5be81cf0a4605c201bc3bf04ca00e4535801b804e00843138435000e185c0068e93209241548258a07006e15ec9fc8fb70e7601143d487fb077611744d2801b133d00e613280210c4e001c30b800d00723a4c82a904b006e46a47db4039804e008422185d90c52181c0078133024e0ffc616847309f6221a01ac00726c6003c04b86070d7e221c08f4033892e447c1f990e8805b0efc00383f70041008e003800f001a014402380228053004c4244027890a0082009c00d0106256a003c027005a00e400f80e9006a00a437e86072a0a0f0c2d092a5097e018c09b804f001e0bdc501801300fa04ec0038705095d00b601c801f006a03a42af83c30b424a949388063009e003c00685e90fc600b4025953d22e20a9c037837f016a00ca003d3ff27fa04ec003402d806a00e400f80e90052181ca82855f026e013c00686630ebd00a601f8039006a49c426a862906ce0f0c25f813700520e64009cffd002500a630380390c5200a401a855f0b424a9400f8137001e003402187e301860dec16f802c807f00e425d8445277200d400f83c30b424a9402792e309ca14fa01ac039003e018c303804f001e00d431493b9088a12ec1e1802900fa04ac1fe81fb09e602b40aa809f06fe0a1c04940358072007c074800d006a0902014c1b909aa00a201ac6070072007c074950509b200d401c803f001a003c09b804f0eca002cabb4035807200fc00f80e9001a018c0958607001e04ec01a845f0dfa54141e18137009e03ec07b80f3089255fc49a93b701ca09eca6080d7015601da01cc00d007203a4123804100a64b3c01c800d0082014c02485a1254a01b4303800f04e61f8c19e882100860a9c31481330069014e01c80410b4201b4007800d00a609ec13987e3067a4c7c410914b054e511c4af4053a4e2135402780530c52022a029c039001a014c93880e90c0e013ca82805522e204044af40558c0e013c0e040538b424a94303804f001e00340e091ef0191010601c80e9008100e63038039001a18940f482430bae10dc02d8bd700b100e60068039093e016201cc607009e0034066932d07a62f5c01c8629075900e60088038809f003c00683bf009e181c029800900da1d841f34053809e181c007800d00c6007c07483e7011a1d840c7404f877e17b439a800f001a3f3c00491f500c60bdc0468137080a01741e88ce7142a507437086dd081e133c03b84b90615012e006824104ea0cf2023c2df0fc5010e00685e905f6275450b4041801a092201dc00323dd00e6ab292468067000c0fd84e503d6013a013c48500f1003600680268057176c0db4027891a009c010402980c61252013c00d0559009622c8010803b00ac64e4017803e4dea00ac00303a60294432807d104d004e64c8013199200546634013802e004c10c80248027005c1428012802f31d45468ccb198e0c542b74013970e326400980731519004e64c8013198e005c10e8a8d18ea4e0401287f70eb6007406d4025999a31d4340890906a60da4029810c803b00142f680ae802f331c64c8cc9002b11ec033401399962a346638c75013615bc64c400d827e0032008c011001a04fc008c01f077e004c004800f0fc6168483d80110bda29ac32e8e2f20ad004e00480110bd217b400785671fde004c83d849f17ae163c02188b7054a09d414384468027004c0508b6b16fa25345c14013801e057c13e827b0096078418b8a1a80234cdc00780112a0a25b431e83bf00260472006c00d090a0094006862700f1003609e80170bd2003430380150c4e1ab401d83df07ae066c24d84f5204d005630380170bd217b400a800d02720c1400e80250c52009c04e817f0e1200a418f80d917ae054c1ad4029860a009c04e86290646101c17680dd01c20a1c0fe891b10c6560403980c70b6214ec769402788b2081c07082e0804b007403c91a3002e17b400a800d060a1cdc01080250f6a235c8328e95276e1efc1fa80d50145007600b85ed002a003413a801d0e0618a40108a7f004a491c04e849f0f76115433d81b5035a0ecc176897e803b003469980170bd217b400a8139001e009c303837f003a1b2c19c853b013e410c7e282c31ec1009e216862300f1) (q (ReplayFast.packedGroup 4 0xefc00180e9003e00240698a7e8007000c000800514fe181c22c8011001e0854003845501960efc83d85ed04ca003468d80b70026005c29f88ef003a22f2001c001000a29fc30384592a0a4cdc003802f08aa06d4005800312c203b2008c0070002001453f860708b211540da800d0bda00bc1df907b0bd20d2c99b80112a0a1b5400a80572792409a00bc007000a0efc000845920f604dc018861704f6157c3df905920ca401421395b6802708540008459000e185c006821b04f6416482d9065151e1ffc74a400f800a0094000400b800211640038118800b003c003800108b229fc04b85f5000211640038a7f0c0e00bc33d800f012e003439a86bf006a0f7c04a4001800e003c00680270c0e008431386290002179c2f6808d000a004c26f84650262045c21083b113761afc46291f704ba01a2002c0210002001405985ed0c4e003400f802d14461e1c72f8f0704523bda000c017004e0efc30380070016115c0dd800d000200ec323803d1409000600c8017004e0efc0068607000e002c22b81ad003e04dc00d800109ce0fbc7ad82cf137100060108627001a090401383bf0c52181c003800b08ae06ec3d38435001e185c1328043000253340c288490ace097a00dc01f00fa006400b802700420efc314800d0c0e001c00584570196) (ReplayFast.packedGroup 0 0xca000422c8007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29983 : (runProg 6 (evenMask 217) (s29983,get4 s29983 0) p29983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h88 h90 h96 h100 h102 h106 h108 h112 h114 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R (R Z7307 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z949,(R Z4672 u106 106),Z949,Z949⟩,⟨Z1886,(R Z5404 u112 112),Z1886,Z1886⟩,⟨(R u63 Z2826 63),Z6456,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,(R Z4048 u72 72),(R (R Z7540 u24 24) u88 88),Z194⟩,⟨(R Z1123 u88 88),(R (R (R Z4861 u72 72) u100 100) u106 106),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2050,(R (R Z5724 u96 96) u102 102),Z2050,Z2050⟩,⟨Z3071,Z6766,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z469 26),Z4296,Z7744,(R u26 Z469 26)⟩,⟨Z1392,(R (R Z5153 u100 100) u112 112),Z1392,Z1392⟩,⟨Z2344,Z5964,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,Z4510,Z709,Z709⟩,⟨(R Z1550 u96 96),(R Z5275 u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2550 49),Z6212,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7115,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7352,(R u65 Z31 65)⟩,⟨Z980,(R Z4716 u112 112),Z980,Z980⟩,⟨Z1931,(R (R Z5604 u96 96) u112 112),Z1931,Z1931⟩,⟨(R u118 Z2886 118),Z6520,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z261,Z4170,Z7577,Z261⟩,⟨(R u26 Z1236 26),(R (R Z4888 u72 72) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2130 u106 106),(R (R Z5759 u100 100) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3111 108),(R (R Z6802 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4340,Z7793,(R u79 Z557 79)⟩,⟨(R u76 Z1440 76),Z5178,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2361,Z6030,Z2361,Z2361⟩,⟨(R u63 Z3266 63),Z6995,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4546 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5297 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,Z7167,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3930 u96 96),(R (R Z7494 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z1018 u88 88),(R (R Z4773 u72 72) u96 96),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2004,(R (R Z5656 u96 96) u106 106),Z2004,Z2004⟩,⟨(R u113 Z2953 113),Z6604,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R Z4216 u100 100),Z7648,Z300⟩,⟨(R u26 Z1295 26),Z5073,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2162 u44 44),(R Z5791 u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3154 127),Z6841,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4424,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1494,Z5203,Z1494,Z1494⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3324,Z7050,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R Z4582 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5356 u106 106),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2682,(R (R Z6360 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3670,(R (R Z7208 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4012 u72 72) u100 100),(R (R Z7516 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1074,(R Z4797 u72 72),Z1074,Z1074⟩,⟨Z2034,Z5706,Z2034,Z2034⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),Z6719,(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R Z379 u24 24),Z4252,Z7690,(R Z379 u24 24)⟩,⟨Z1355,(R Z5127 u96 96),Z1355,Z1355⟩,⟨Z2295,(R Z5814 u102 102),Z2295,Z2295⟩,⟨(R u118 Z3211 118),Z6895,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨(R u26 Z1512 26),(R Z5249 u102 102),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2518 49),Z6156,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R (R Z7091 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4620 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R (R Z5375 u100 100) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6406,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3721,Z7241,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R (R Z7313 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z960,Z4684,Z960,Z960⟩,⟨Z1897,Z5415,Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6472,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4138,(R (R Z7546 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z4867 u72 72) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z5737 u96 96) u106 106),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R Z3092 u44 44),Z6776,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z496 76),Z4306,Z7753,(R u76 Z496 76)⟩,⟨(R u26 Z1396 26),(R Z5157 u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2349,Z5978,Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,(R (R Z4520 u96 96) u102 102),Z714,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5280 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6232,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7125,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7387,(R u1 Z36 1)⟩,⟨Z990,Z4726,Z990,Z990⟩,⟨Z1939,(R (R Z5610 u100 100) u106 106),Z1939,Z1939⟩,⟨(R u118 Z2899 118),Z6540,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z270,Z4178,Z7596,Z270⟩,⟨Z1280,(R (R Z4899 u72 72) u112 112),Z1280,Z1280⟩,⟨Z2135,(R (R Z5769 u100 100) u106 106),Z2135,Z2135⟩,⟨Z3115,Z6819,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z599 76),Z4348,Z7807,(R u76 Z599 76)⟩,⟨Z1453,(R Z5187 u112 112),Z1453,Z1453⟩,⟨Z2365,(R (R Z6048 u24 24) u88 88),Z2365,Z2365⟩,⟨(R u63 Z3270 63),Z7012,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4554 u100 100) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5307 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2656,Z6298,Z2656,Z2656⟩,⟨Z3632,Z7176,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3984 u72 72),(R (R Z7502 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R Z1022 u88 88),(R (R Z4777 u72 72) u106 106),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2016,(R Z5661 u96 96),Z2016,Z2016⟩,⟨Z2961,Z6628,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),(R Z4225 u106 106),Z7654,(R u79 Z340 79)⟩,⟨(R u26 Z1299 26),(R Z5078 u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2210 u44 44),(R (R Z5799 u102 102) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3165 127),Z6852,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4432 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5207,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6116 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3335,Z7058,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4594 u102 102) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1770,Z5362,Z1770,Z1770⟩,⟨(R (R Z2696 u100 100) u114 114),(R (R Z6370 u24 24) u88 88),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3680,(R (R Z7214 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4020 u72 72),(R (R Z7522 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1082,(R (R Z4829 u72 72) u102 102),Z1082,Z1082⟩,⟨Z2038,(R (R Z5711 u96 96) u100 100),Z2038,Z2038⟩,⟨(R u63 Z3025 63),Z6735,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4266,Z7701,(R u1 Z426 1)⟩,⟨Z1364,Z5135,Z1364,Z1364⟩,⟨Z2318,(R (R Z5843 u106 106) u112 112),Z2318,Z2318⟩,⟨(R u118 Z3217 118),Z6910,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z692,(R Z4478 u102 102),Z692,Z692⟩,⟨Z1516,Z5257,Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,Z7096,Z3458,Z3458⟩⟩,⟨⟨Z887,(R Z4634 u112 112),Z887,Z887⟩,⟨Z1824,(R Z5381 u100 100),Z1824,Z1824⟩,⟨(R u118 Z2783 118),Z6414,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3738,Z7248,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7321,(R u65 Z23 65)⟩,⟨Z967,(R Z4696 u112 112),Z967,Z967⟩,⟨(R Z1919 u102 102),(R (R Z5464 u100 100) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z6490,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4146 u96 96),(R (R Z7553 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1171,(R (R Z4871 u72 72) u102 102),Z1171,Z1171⟩,⟨Z2084,(R (R Z5748 u96 96) u112 112),Z2084,Z2084⟩,⟨(R u108 Z3100 108),(R (R Z6793 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4320,Z7763,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1403,(R (R Z5161 u102 102) u112 112),Z1403,Z1403⟩,⟨Z2353,Z5988,Z2353,Z2353⟩,⟨(R u127 Z3257 127),Z6975,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,(R Z4530 u96 96),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5284 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6244,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,Z7136,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R (R Z7402 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1004,(R Z4756 u72 72),Z1004,Z1004⟩,⟨(R Z1948 u54 54),(R Z5620 u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2921 49),Z6558,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z281,Z4192,Z7636,Z281⟩,⟨(R Z1286 u90 90),(R Z5062 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,(R (R Z5773 u100 100) u106 106),Z2144,Z2144⟩,⟨Z3124,Z6826,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z603 76),(R Z4356 u112 112),Z7827,(R u76 Z603 76)⟩,⟨Z1465,Z5193,Z1465,Z1465⟩,⟨Z2373,Z6060,Z2373,Z2373⟩,⟨(R u63 Z3274 63),Z7026,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4562 u100 100) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z5312,Z1712,Z1712⟩,⟨Z2667,Z6328,Z2667,Z2667⟩,⟨Z3641,(R (R Z7188 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3992 u72 72),(R (R Z7506 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1051,(R Z4783 u72 72),Z1051,Z1051⟩,⟨Z2025,(R Z5671 u100 100),Z2025,Z2025⟩,⟨(R u26 Z2978 26),Z6660,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4234,Z7669,(R u79 Z346 79)⟩,⟨(R u26 Z1303 26),Z5082,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u108 Z2218 108),(R (R Z5803 u102 102) u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3196,Z6870,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4444 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1503,(R Z5236 u96 96),Z1503,Z1503⟩,⟨(R Z2475 u44 44),Z6124,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3359,(R (R Z7082 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z768 15),(R Z4602 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1789,(R (R Z5366 u96 96) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2712 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3686,Z7220,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,(R Z4030 u72 72),(R (R Z7527 u24 24) u88 88),Z141⟩,⟨Z1108,(R (R (R Z4849 u72 72) u96 96) u100 100),Z1108,Z1108⟩,⟨Z2042,(R (R Z5716 u96 96) u100 100),Z2042,Z2042⟩,⟨(R u127 Z3050 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4274 u100 100),Z7715,(R u65 Z441 65)⟩,⟨Z1371,(R (R Z5139 u96 96) u102 102),Z1371,Z1371⟩,⟨Z2329,(R Z5865 u112 112),Z2329,Z2329⟩,⟨Z3222,Z6929,Z3222,Z3222⟩⟩,⟨⟨Z696,Z4492,Z696,Z696⟩,⟨Z1520,(R (R Z5264 u96 96) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z6188,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,Z7104,Z3488,Z3488⟩⟩,⟨⟨(R Z913 u114 114),Z4644,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1831,(R (R Z5386 u102 102) u112 112),Z1831,Z1831⟩,⟨(R u118 (R Z2801 u114 114) 118),Z6434,(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩,⟨Z3758,Z7258,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,Z7336,(R u65 Z27 65)⟩,⟨Z973,Z4708,Z973,Z973⟩,⟨Z1925,(R (R Z5477 u102 102) u112 112),Z1925,Z1925⟩,⟨Z2865,Z6498,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z238 65),(R Z4156 u102 102),(R (R Z7563 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R (R Z4875 u72 72) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,(R (R (R Z5754 u100 100) u102 102) u106 106),Z2107,Z2107⟩,⟨(R u108 Z3107 108),(R (R Z6797 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4330 u100 100),Z7779,(R u79 Z550 79)⟩,⟨Z1412,Z5166,Z1412,Z1412⟩,⟨Z2357,Z6008,Z2357,Z2357⟩,⟨(R u127 Z3261 127),Z6985,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,(R (R Z4538 u96 96) u112 112),Z722,Z722⟩,⟨Z1629,Z5290,Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6260,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,Z7154,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z7437,(R u1 Z44 1)⟩,⟨Z1011,(R (R Z4761 u72 72) u106 106),Z1011,Z1011⟩,⟨Z1989,(R Z5636 u106 106),Z1989,Z1989⟩,⟨(R u113 Z2943 113),Z6580,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4208,Z7643,(R (R Z296 u72 72) u102 102)⟩,⟨(R u26 Z1291 26),(R Z5069 u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2154,(R (R Z5784 u100 100) u112 112),Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z6832,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4364,Z7850,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1480,(R Z5198 u100 100),Z1480,Z1480⟩,⟨(R (R Z2397 u106 106) u112 112),Z6076,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3317,Z7041,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4574 u100 100) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1735,(R Z5341 u96 96),Z1735,Z1735⟩,⟨Z2672,(R (R Z6354 u24 24) u88 88),Z2672,Z2672⟩,⟨Z3654,(R (R Z7204 u24 24) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4004 u72 72),(R (R Z7512 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z1063,(R (R Z4790 u72 72) u102 102),Z1063,Z1063⟩,⟨Z2030,(R Z5679 u102 102),Z2030,Z2030⟩,⟨Z2992,Z6713,Z2992,Z2992⟩⟩,⟨⟨Z375,Z4242,Z7677,Z375⟩,⟨(R u26 Z1307 26),Z5086,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 Z2225 108),(R Z5810 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3201 u54 54),(R (R Z6887 u24 24) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4456 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1507 26),(R Z5243 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2479 u44 44),Z6136,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3392,(R (R Z7086 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4610 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5371 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6392 u24 24) u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3713,Z7231,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4038 u72 72),(R (R Z7533 u24 24) u88 88),(R Z167 u12 12)⟩,⟨Z1119,(R (R Z4857 u72 72) u96 96),Z1119,Z1119⟩,⟨Z2046,(R (R Z5720 u96 96) u102 102),Z2046,Z2046⟩,⟨(R u127 Z3061 127),Z6757,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4284,Z7737,(R u65 Z450 65)⟩,⟨Z1387,(R Z5146 u96 96),Z1387,Z1387⟩,⟨Z2340,Z5918,Z2340,Z2340⟩,⟨(R u63 Z3237 63),(R (R Z6948 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,Z4502,Z704,Z704⟩,⟨Z1546,(R Z5269 u100 100),Z1546,Z1546⟩,⟨(R u49 Z2543 49),Z6200,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7109,Z3498,Z3498⟩⟩,⟨⟨Z922,(R (R Z4660 u106 106) u112 112),Z922,Z922⟩,⟨Z1871,(R Z5398 u106 106),Z1871,Z1871⟩,⟨Z2806,Z6448,Z2806,Z2806⟩,⟨Z3762,Z7277,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R (R Z7308 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z950,Z4676,Z950,Z950⟩,⟨Z1887,(R Z5408 u112 112),Z1887,Z1887⟩,⟨(R u127 Z2834 127),Z6460,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4122,(R (R Z7542 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1129,(R (R (R Z4864 u72 72) u100 100) u112 112),Z1129,Z1129⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5728 u96 96) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z3073,Z6767,Z3073,Z3073⟩⟩,⟨⟨(R u26 Z478 26),(R Z4298 u112 112),Z7747,(R u26 Z478 26)⟩,⟨Z1393,(R Z5154 u100 100),Z1393,Z1393⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,(R (R Z4514 u96 96) u100 100),Z710,Z710⟩,⟨(R Z1551 u90 90),(R Z5276 u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2551 49),Z6220,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,Z7117,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7356,(R u65 Z32 65)⟩,⟨Z984,(R Z4718 u112 112),Z984,Z984⟩,⟨Z1933,(R Z5606 u96 96),Z1933,Z1933⟩,⟨(R u118 Z2888 118),Z6522,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z262,Z4172,Z7581,Z262⟩,⟨Z1273,(R (R Z4894 u72 72) u112 112),Z1273,Z1273⟩,⟨(R Z2131 u106 106),(R (R Z5760 u100 100) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3112,(R (R Z6803 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z593 76),(R Z4342 u106 106),Z7797,(R u76 Z593 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5179 u112 112),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2362,Z6036,Z2362,Z2362⟩,⟨(R u63 Z3267 63),Z6997,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4548 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5303 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6284,Z2645,Z2645⟩,⟨Z3618,Z7169,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u72 72),(R (R Z7497 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R Z1019 u88 88),(R (R Z4774 u72 72) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2007,(R Z5658 u96 96),Z2007,Z2007⟩,⟨(R u113 Z2955 113),Z6608,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4218 u102 102),Z7649,(R u15 Z308 15)⟩,⟨(R u26 Z1296 26),Z5075,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2189,(R (R Z5792 u102 102) u112 112),Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6844,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4426 u96 96),Z618,Z618⟩,⟨Z1495,(R Z5204 u112 112),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6104,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,Z7052,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),(R Z4588 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5358,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2691,(R (R Z6362 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3671,(R (R Z7209 u24 24) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u72 72) u102 102),(R (R Z7518 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1075,(R Z4798 u72 72),Z1075,Z1075⟩,⟨Z2035,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2035,Z2035⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),Z6728,(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩⟩,⟨⟨Z406,Z4254,Z7693,Z406⟩,⟨Z1356,(R Z5129 u102 102),Z1356,Z1356⟩,⟨Z2300,(R Z5816 u102 102),Z2300,Z2300⟩,⟨(R u118 Z3212 118),Z6900,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z689,(R Z4470 u96 96),Z689,Z689⟩,⟨(R u26 Z1513 26),(R Z5251 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2524 49),Z6166,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R Z7092 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4624 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1819,(R (R Z5378 u100 100) u112 112),Z1819,Z1819⟩,⟨(R u113 Z2744 113),Z6408,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3722,Z7244,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R (R Z7314 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z964,Z4690,Z964,Z964⟩,⟨Z1911,Z5417,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6478,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4140,(R (R Z7548 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R Z4868 u72 72) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R Z5743 u96 96) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R Z3094 u44 44),Z6778,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4308,Z7755,(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1398 26),(R (R Z5158 u102 102) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2350,Z5980,Z2350,Z2350⟩,⟨(R u127 Z3254 127),Z6971,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,(R Z4522 u96 96),Z715,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5281 u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6236,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,Z7127,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R (R Z7399 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z998,Z4732,Z998,Z998⟩,⟨Z1942,(R (R Z5613 u100 100) u112 112),Z1942,Z1942⟩,⟨(R Z2910 u88 88),Z6544,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z271,Z4186,Z7617,Z271⟩,⟨(R Z1282 u90 90),(R (R Z4900 u72 72) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,(R (R (R Z5770 u100 100) u106 106) u112 112),Z2141,Z2141⟩,⟨(R u108 Z3116 108),Z6820,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4350,Z7814,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1455,(R Z5189 u112 112),Z1455,Z1455⟩,⟨Z2366,Z6050,Z2366,Z2366⟩,⟨(R u63 Z3271 63),Z7015,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4556 u100 100) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5308 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,Z6302,Z2664,Z2664⟩,⟨Z3633,Z7177,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3986 u72 72),(R (R Z7503 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4780 u72 72) u112 112),Z1023,Z1023⟩,⟨Z2019,(R Z5662 u96 96),Z2019,Z2019⟩,⟨Z2965,Z6632,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),(R Z4226 u106 106),Z7657,(R u79 Z341 79)⟩,⟨(R u26 Z1300 26),(R Z5079 u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2212 u44 44),(R (R Z5800 u102 102) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),Z6853,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4434 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R Z5212 u100 100),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6118,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4596 u102 102) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1782,(R (R Z5363 u96 96) u100 100),Z1782,Z1782⟩,⟨(R (R Z2697 u100 100) u114 114),(R (R Z6372 u24 24) u88 88),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3682,Z7215,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4024 u72 72) u106 106),(R (R Z7523 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1084,(R Z4836 u72 72),Z1084,Z1084⟩,⟨Z2039,(R (R (R Z5713 u96 96) u100 100) u112 112),Z2039,Z2039⟩,⟨(R u63 Z3037 63),Z6736,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4268,Z7702,(R u65 Z434 65)⟩,⟨Z1366,Z5136,Z1366,Z1366⟩,⟨Z2319,(R Z5845 u106 106),Z2319,Z2319⟩,⟨(R u118 Z3218 118),Z6916,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z693,(R Z4480 u102 102),Z693,Z693⟩,⟨(R u26 Z1517 26),(R (R Z5258 u96 96) u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2533 113),(R (R Z6180 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7097,Z3460,Z3460⟩⟩,⟨⟨Z902,(R Z4636 u112 112),Z902,Z902⟩,⟨Z1825,(R Z5382 u102 102),Z1825,Z1825⟩,⟨(R u118 Z2788 118),Z6416,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3741,Z7250,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7332,(R u65 Z24 65)⟩,⟨Z969,Z4698,Z969,Z969⟩,⟨(R Z1920 u102 102),(R (R Z5466 u100 100) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),Z6492,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4148 u96 96),(R (R Z7554 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1174,(R (R (R Z4872 u72 72) u102 102) u112 112),Z1174,Z1174⟩,⟨Z2086,(R (R Z5749 u96 96) u112 112),Z2086,Z2086⟩,⟨Z3101,(R (R Z6794 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4322,Z7765,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1405 26),(R Z5162 u102 102),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2354,Z5992,Z2354,Z2354⟩,⟨(R u127 Z3258 127),Z6978,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,(R Z4532 u96 96),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5285 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6248,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,Z7141,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R (R Z7404 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z4757 u72 72) u96 96),Z1005,Z1005⟩,⟨(R Z1950 u54 54),(R (R Z5621 u102 102) u112 112),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2929 49),Z6566,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z290,Z4202,Z7639,Z290⟩,⟨Z1287,(R Z5063 u100 100),Z1287,Z1287⟩,⟨Z2145,(R (R Z5775 u100 100) u112 112),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z6828,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4358,Z7829,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1470,Z5195,Z1470,Z1470⟩,⟨Z2384,Z6068,Z2384,Z2384⟩,⟨(R u127 Z3291 127),Z7033,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4564 u100 100) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1723,(R Z5316 u96 96),Z1723,Z1723⟩,⟨Z2668,Z6348,Z2668,Z2668⟩,⟨Z3642,Z7195,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3998 u72 72),(R (R Z7508 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1052,(R Z4787 u72 72),Z1052,Z1052⟩,⟨Z2027,(R (R Z5673 u102 102) u106 106),Z2027,Z2027⟩,⟨(R u26 Z2981 26),Z6672,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z349 u72 72),Z4236,Z7670,(R Z349 u72 72)⟩,⟨(R u26 Z1304 26),Z5083,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2219 108),(R (R Z5807 u102 102) u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3198 u54 54),Z6878,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z4450,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1504,(R Z5237 u100 100),Z1504,Z1504⟩,⟨(R Z2476 u44 44),Z6126,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3372,(R (R Z7083 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4604 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,(R Z5367 u96 96),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,Z7224,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z160,(R Z4032 u72 72),(R (R Z7528 u24 24) u88 88),Z160⟩,⟨(R u118 Z1109 118),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2043,(R (R Z5717 u96 96) u102 102),Z2043,Z2043⟩,⟨(R u127 Z3051 127),Z6751,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4276 u100 100),Z7717,(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5141 u96 96) u106 106),Z1375,Z1375⟩,⟨Z2331,Z5874,Z2331,Z2331⟩,⟨(R u118 Z3223 118),(R (R Z6932 u24 24) u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z697,Z4496,Z697,Z697⟩,⟨Z1534,(R Z5266 u96 96),Z1534,Z1534⟩,⟨(R u113 Z2537 113),Z6192,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,Z7106,Z3489,Z3489⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4648,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1834,(R Z5388 u102 102),Z1834,Z1834⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6436,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,⟨Z3759,Z7262,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,Z7340,(R u65 Z28 65)⟩,⟨Z974,(R Z4710 u112 112),Z974,Z974⟩,⟨Z1926,(R (R Z5598 u96 96) u100 100),Z1926,Z1926⟩,⟨(R (R Z2881 u24 24) u54 54),Z6500,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4164 u106 106),(R (R Z7565 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R Z4879 u72 72) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,(R (R Z5756 u100 100) u102 102),Z2108,Z2108⟩,⟨Z3108,(R (R Z6798 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),(R Z4332 u100 100),Z7783,(R u79 Z551 79)⟩,⟨(R u76 Z1428 76),(R Z5173 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2358,Z6016,Z2358,Z2358⟩,⟨(R u127 Z3262 127),Z6988,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z723,(R (R Z4540 u96 96) u112 112),Z723,Z723⟩,⟨(R Z1630 u24 24),(R Z5292 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),Z6264,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,Z7157,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,Z7470,(R u1 Z45 1)⟩,⟨Z1012,(R Z4766 u72 72),Z1012,Z1012⟩,⟨Z1999,(R Z5648 u112 112),Z1999,Z1999⟩,⟨(R u113 Z2946 113),Z6588,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4210 u96 96),Z7644,(R (R Z297 u72 72) u102 102)⟩,⟨(R u26 Z1292 26),Z5070,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2155,(R (R Z5785 u100 100) u112 112),Z2155,Z2155⟩,⟨(R u127 Z3151 127),Z6835,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4366,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1481,(R Z5199 u102 102),Z1481,Z1481⟩,⟨(R (R Z2398 u102 102) u112 112),Z6078,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3318,Z7042,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4576 u100 100) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,(R Z5348 u112 112),Z1736,Z1736⟩,⟨Z2673,(R (R Z6356 u24 24) u88 88),Z2673,Z2673⟩,⟨Z3661,(R (R Z7205 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4006 u72 72) u96 96),(R (R Z7513 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1070,(R (R Z4792 u72 72) u106 106),Z1070,Z1070⟩,⟨Z2031,(R Z5692 u106 106),Z2031,Z2031⟩,⟨(R (R Z3012 u106 106) u114 114),Z6714,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R Z376 u24 24),Z4244,Z7684,(R Z376 u24 24)⟩,⟨(R u26 Z1308 26),Z5087,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2241,(R (R Z5811 u102 102) u112 112),Z2241,Z2241⟩,⟨(R Z3203 u54 54),Z6889,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),Z4458,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,Z5245,Z1508,Z1508⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R (R Z7087 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4612 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5372 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6398 u24 24) u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3716,Z7234,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4042 u72 72),(R (R Z7536 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R u118 Z1120 118),(R (R Z4858 u72 72) u96 96),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2047,(R (R (R Z5721 u96 96) u102 102) u112 112),Z2047,Z2047⟩,⟨(R u127 Z3062 127),Z6761,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4288 u106 106),Z7738,(R u65 Z452 65)⟩,⟨Z1388,(R Z5147 u96 96),Z1388,Z1388⟩,⟨Z2341,Z5922,Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,Z4504,Z705,Z705⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5270 u100 100) u106 106),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6204,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z7111,Z3500,Z3500⟩⟩,⟨⟨Z940,(R Z4662 u106 106),Z940,Z940⟩,⟨Z1873,(R (R Z5399 u106 106) u112 112),Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z6450,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,Z7289,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R (R Z7309 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z951,(R Z4678 u112 112),Z951,Z951⟩,⟨Z1894,Z5411,Z1894,Z1894⟩,⟨(R u127 Z2837 127),Z6466,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4126,(R (R Z7543 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1141,(R (R Z4865 u72 72) u100 100),Z1141,Z1141⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R Z5734 u96 96) u106 106) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z3082,Z6768,Z3082,Z3082⟩⟩,⟨⟨(R Z481 u12 12),(R Z4300 u112 112),Z7750,(R Z481 u12 12)⟩,⟨Z1394,(R Z5155 u100 100),Z1394,Z1394⟩,⟨Z2347,(R (R Z5974 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,(R (R Z4516 u96 96) u100 100),Z711,Z711⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5277 u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2594,Z6222,Z2594,Z2594⟩,⟨Z3536,Z7121,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,Z7361,(R u65 Z34 65)⟩,⟨Z985,(R Z4720 u112 112),Z985,Z985⟩,⟨Z1935,(R (R Z5608 u100 100) u102 102),Z1935,Z1935⟩,⟨(R u118 Z2896 118),Z6532,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z263,(R Z4174 u112 112),Z7585,Z263⟩,⟨Z1274,(R Z4897 u72 72),Z1274,Z1274⟩,⟨(R Z2133 u106 106),(R (R Z5761 u100 100) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3113 108),(R (R Z6805 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4344 u106 106),Z7799,(R u76 Z594 76)⟩,⟨Z1447,(R Z5183 u112 112),Z1447,Z1447⟩,⟨Z2363,Z6040,Z2363,Z2363⟩,⟨(R u63 Z3268 63),Z7000,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4550 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5305,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6292,Z2647,Z2647⟩,⟨Z3619,Z7171,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u72 72),(R (R Z7500 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1020,(R (R Z4775 u72 72) u102 102),Z1020,Z1020⟩,⟨Z2010,(R (R Z5659 u96 96) u112 112),Z2010,Z2010⟩,⟨(R u113 Z2956 113),Z6614,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4220 u102 102),Z7651,(R u15 Z309 15)⟩,⟨(R u26 Z1297 26),Z5076,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2203,(R (R Z5797 u102 102) u106 106),Z2203,Z2203⟩,⟨(R u127 Z3163 127),Z6845,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4428 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z5205,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6108,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R (R Z7054 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),(R Z4590 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5359 u112 112),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R (R Z2694 u100 100) u114 114),(R (R Z6364 u24 24) u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3672,(R (R Z7211 u24 24) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4016 u72 72) u102 102),(R (R Z7519 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1076,(R (R Z4827 u72 72) u96 96),Z1076,Z1076⟩,⟨Z2036,(R (R Z5709 u96 96) u100 100),Z2036,Z2036⟩,⟨Z3018,Z6731,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4262,Z7694,(R u1 Z414 1)⟩,⟨Z1357,(R Z5131 u106 106),Z1357,Z1357⟩,⟨Z2303,(R Z5824 u112 112),Z2303,Z2303⟩,⟨(R u118 Z3214 118),(R (R Z6903 u24 24) u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z690,(R Z4472 u96 96),Z690,Z690⟩,⟨Z1514,(R Z5254 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z6168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,(R (R Z7094 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z864,Z4628,Z864,Z864⟩,⟨Z1821,(R Z5379 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,Z7245,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R (R Z7317 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z965,Z4692,Z965,Z965⟩,⟨Z1913,Z5453,Z1913,Z1913⟩,⟨(R u127 Z2847 127),Z6480,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4142,(R (R Z7549 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1167,(R (R (R Z4869 u72 72) u102 102) u106 106),Z1167,Z1167⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R Z5746 u96 96),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R Z3096 u44 44),(R (R Z6779 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z512,Z4310,Z7756,Z512⟩,⟨Z1399,(R Z5159 u102 102),Z1399,Z1399⟩,⟨Z2351,Z5984,Z2351,Z2351⟩,⟨(R u127 Z3255 127),Z6972,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R Z4524 u96 96),Z716,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5282 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2606 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3572,Z7131,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R (R Z7400 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z999,(R Z4751 u72 72),Z999,Z999⟩,⟨(R Z1945 u54 54),(R Z5615 u100 100),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2912,Z6548,Z2912,Z2912⟩⟩,⟨⟨Z272,Z4188,Z7631,Z272⟩,⟨(R Z1283 u90 90),Z5057,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,(R (R Z5771 u100 100) u106 106),Z2142,Z2142⟩,⟨(R u108 Z3117 108),Z6822,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4352,Z7819,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1456,Z5190,Z1456,Z1456⟩,⟨Z2367,Z6052,Z2367,Z2367⟩,⟨(R u63 Z3272 63),Z7018,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4558 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5309 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z6308,Z2665,Z2665⟩,⟨Z3637,Z7181,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3988 u72 72),(R (R Z7504 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z1025,(R Z4781 u72 72),Z1025,Z1025⟩,⟨Z2022,(R (R Z5663 u100 100) u102 102),Z2022,Z2022⟩,⟨Z2971,Z6638,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z343 79),(R Z4228 u106 106),Z7659,(R u79 Z343 79)⟩,⟨(R u26 Z1301 26),Z5080,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2214 u44 44),(R (R Z5801 u102 102) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,Z6855,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R Z4436 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1501 26),Z5220,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6120,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,Z7067,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),(R Z4598 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1783,(R (R Z5364 u96 96) u102 102),Z1783,Z1783⟩,⟨(R (R Z2699 u100 100) u114 114),(R (R Z6374 u24 24) u88 88),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3683,Z7216,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4026 u72 72),(R (R Z7524 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1093,(R (R Z4840 u72 72) u102 102),Z1093,Z1093⟩,⟨Z2040,(R (R Z5714 u96 96) u100 100),Z2040,Z2040⟩,⟨(R u127 Z3045 127),Z6747,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4270 u96 96),Z7708,(R u65 Z437 65)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨Z2326,(R (R Z5849 u106 106) u112 112),Z2326,Z2326⟩,⟨(R u118 Z3220 118),(R (R Z6918 u24 24) u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z694,Z4482,Z694,Z694⟩,⟨(R u26 Z1518 26),(R (R Z5259 u96 96) u102 102),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2534 113),Z6184,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3463,Z7098,Z3463,Z3463⟩⟩,⟨⟨(R Z911 u90 90),Z4638,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1828,(R (R Z5383 u102 102) u106 106),Z1828,Z1828⟩,⟨(R u118 Z2794 118),Z6426,(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3746,Z7254,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,Z7333,(R u65 Z25 65)⟩,⟨Z970,Z4700,Z970,Z970⟩,⟨(R Z1922 u102 102),(R (R Z5469 u100 100) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,Z6494,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),(R Z4152 u100 100),(R (R Z7556 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R (R Z4873 u72 72) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2095,(R Z5752 u96 96),Z2095,Z2095⟩,⟨(R u108 Z3105 108),(R (R Z6795 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4326 u96 96),Z7775,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1407 26),(R Z5163 u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2355,Z5994,Z2355,Z2355⟩,⟨(R u127 Z3259 127),Z6979,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,(R Z4534 u96 96),Z720,Z720⟩,⟨(R Z1627 u24 24),(R Z5288 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z6252,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,Z7144,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R (R Z7408 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1006,(R (R Z4758 u72 72) u100 100),Z1006,Z1006⟩,⟨Z1977,(R Z5623 u102 102),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6568,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4204,Z7640,(R Z294 u72 72)⟩,⟨(R u26 Z1289 26),(R Z5064 u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2146,(R (R Z5779 u100 100) u112 112),Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z6829,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4360,Z7837,(R u76 Z605 76)⟩,⟨Z1471,Z5196,Z1471,Z1471⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6072,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R (R Z7039 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4568 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1729,(R Z5318 u102 102),Z1729,Z1729⟩,⟨Z2670,(R (R Z6350 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3644,(R (R Z7202 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4000 u72 72),(R (R Z7509 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1057,(R (R Z4788 u72 72) u96 96),Z1057,Z1057⟩,⟨Z2028,(R Z5675 u102 102),Z2028,Z2028⟩,⟨(R u26 Z2984 26),Z6700,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z366,(R Z4238 u112 112),Z7672,Z366⟩,⟨(R u26 Z1305 26),(R Z5084 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 Z2223 108),(R Z5808 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3199 u54 54),Z6880,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),Z4452,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1505 26),(R Z5238 u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2477 u44 44),Z6128,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3378,(R (R Z7084 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4606 u102 102) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5368 u96 96),Z1809,Z1809⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6388 u24 24) u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3703,Z7226,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4034 u72 72) u112 112),(R (R Z7530 u24 24) u88 88),Z164⟩,⟨(R u118 Z1111 118),(R (R (R Z4855 u72 72) u96 96) u112 112),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2044,(R (R (R Z5718 u96 96) u102 102) u106 106),Z2044,Z2044⟩,⟨(R u127 Z3056 127),Z6752,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4278 u102 102),Z7729,(R u65 Z447 65)⟩,⟨Z1376,(R (R Z5144 u96 96) u112 112),Z1376,Z1376⟩,⟨Z2338,Z5882,Z2338,Z2338⟩,⟨Z3226,Z6939,Z3226,Z3226⟩⟩,⟨⟨Z702,(R Z4498 u112 112),Z702,Z702⟩,⟨Z1535,(R Z5267 u96 96),Z1535,Z1535⟩,⟨(R u113 Z2538 113),Z6194,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7107,Z3495,Z3495⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4652 u106 106),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1837,(R Z5389 u102 102),Z1837,Z1837⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z6438,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,⟨Z3760,Z7274,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,Z7342,(R u65 Z29 65)⟩,⟨Z978,(R Z4712 u112 112),Z978,Z978⟩,⟨Z1928,(R (R Z5599 u96 96) u102 102),Z1928,Z1928⟩,⟨(R (R Z2883 u24 24) u54 54),Z6504,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z247,Z4166,Z7567,Z247⟩,⟨Z1181,(R (R Z4884 u72 72) u106 106),Z1181,Z1181⟩,⟨Z2121,(R (R (R Z5757 u100 100) u102 102) u112 112),Z2121,Z2121⟩,⟨(R u108 Z3109 108),(R (R Z6799 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4334 u102 102),Z7786,(R u79 Z555 79)⟩,⟨Z1429,(R (R Z5174 u106 106) u112 112),Z1429,Z1429⟩,⟨Z2359,Z6026,Z2359,Z2359⟩,⟨(R u127 Z3263 127),Z6993,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4542 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),(R (R Z5294 u106 106) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6268,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,Z7159,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R (R Z7489 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z1016,(R Z4767 u72 72),Z1016,Z1016⟩,⟨Z2001,(R (R Z5653 u96 96) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6598,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4212 u96 96),Z7645,(R Z298 u102 102)⟩,⟨(R u26 Z1293 26),Z5071,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2156,(R Z5788 u100 100),Z2156,Z2156⟩,⟨(R u127 Z3152 127),Z6836,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4368,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1483,(R Z5201 u106 106),Z1483,Z1483⟩,⟨(R (R Z2399 u102 102) u106 106),Z6086,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3319,Z7043,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),(R Z4578 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1737,Z5350,Z1737,Z1737⟩,⟨Z2678,(R (R Z6358 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3663,(R (R Z7206 u24 24) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4008 u72 72) u96 96),(R (R Z7514 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1071,(R Z4794 u72 72),Z1071,Z1071⟩,⟨Z2032,Z5701,Z2032,Z2032⟩,⟨(R (R Z3013 u90 90) u114 114),Z6715,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R Z377 u24 24),Z4246,Z7686,(R Z377 u24 24)⟩,⟨Z1341,(R Z5093 u102 102),Z1341,Z1341⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5812 u102 102) u112 112),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u118 Z3208 118),Z6891,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨Z1510,(R Z5247 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6144,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R (R Z7088 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4616 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1814 u100 100),(R (R Z5373 u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3718,Z7235,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4044 u72 72),(R (R Z7538 u24 24) u88 88),(R u76 Z181 76)⟩,⟨(R u118 Z1121 118),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2048,(R (R Z5722 u96 96) u102 102),Z2048,Z2048⟩,⟨(R u127 Z3063 127),Z6763,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,Z4292,Z7740,Z455⟩,⟨Z1389,(R (R Z5148 u100 100) u102 102),Z1389,Z1389⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,Z4506,Z706,Z706⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5273 u100 100) u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6206,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,Z7112,Z3505,Z3505⟩⟩,⟨⟨Z941,(R Z4664 u106 106),Z941,Z941⟩,⟨Z1874,(R Z5401 u106 106),Z1874,Z1874⟩,⟨(R u63 Z2815 63),Z6452,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7291,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R (R Z7310 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z952,(R Z4680 u112 112),Z952,Z952⟩,⟨Z1896,(R Z5414 u112 112),Z1896,Z1896⟩,⟨(R u127 Z2840 127),Z6468,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4130,(R (R Z7545 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1142,(R (R Z4866 u72 72) u100 100),Z1142,Z1142⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z5736 u96 96) u106 106),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z3086,Z6772,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z486 76),Z4302,Z7751,(R u76 Z486 76)⟩,⟨(R u26 Z1395 26),(R Z5156 u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2348,(R (R Z5976 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,(R (R Z4518 u96 96) u102 102),Z712,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5278 u102 102) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),Z6230,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3538,Z7124,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z7380,Z35⟩,⟨Z986,Z4724,Z986,Z986⟩,⟨Z1937,(R Z5609 u100 100),Z1937,Z1937⟩,⟨(R u118 Z2897 118),Z6536,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z267,(R Z4176 u112 112),Z7587,Z267⟩,⟨Z1277,(R (R Z4898 u72 72) u112 112),Z1277,Z1277⟩,⟨(R Z2134 u106 106),(R (R Z5764 u100 100) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3114 108),Z6817,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4346,Z7805,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1452,Z5186,Z1452,Z1452⟩,⟨Z2364,(R (R Z6046 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u63 Z3269 63),Z7009,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4552 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5306,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,(R (R Z6294 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3620,(R (R Z7174 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3982 u72 72),(R (R Z7501 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R Z1021 u88 88),(R Z4776 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2015,(R Z5660 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z6616,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4224,Z7653,(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),(R Z5077 u96 96),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2204,(R (R (R Z5798 u102 102) u106 106) u112 112),Z2204,Z2204⟩,⟨(R u127 Z3164 127),Z6849,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4430 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,Z5206,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6114 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,Z7057,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z760 15),(R Z4592 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z5361,Z1765,Z1765⟩,⟨(R Z2695 u114 114),(R (R Z6368 u24 24) u88 88),(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3675,(R (R Z7212 u24 24) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4018 u72 72),(R (R Z7521 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1081,(R (R Z4828 u72 72) u100 100),Z1081,Z1081⟩,⟨Z2037,(R (R (R Z5710 u96 96) u100 100) u106 106),Z2037,Z2037⟩,⟨(R u63 Z3024 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4264,Z7698,(R u1 Z415 1)⟩,⟨Z1361,(R Z5134 u112 112),Z1361,Z1361⟩,⟨Z2304,(R Z5841 u106 106),Z2304,Z2304⟩,⟨Z3215,Z6904,Z3215,Z3215⟩⟩,⟨⟨Z691,(R Z4476 u100 100),Z691,Z691⟩,⟨Z1515,Z5256,Z1515,Z1515⟩,⟨(R u113 Z2531 113),Z6172,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7095,Z3456,Z3456⟩⟩,⟨⟨(R u26 Z875 26),Z4632,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1822,(R Z5380 u100 100),Z1822,Z1822⟩,⟨(R u118 Z2781 118),Z6412,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3735,Z7247,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R (R Z7319 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z966,(R Z4694 u112 112),Z966,Z966⟩,⟨(R Z1918 u102 102),(R (R Z5454 u96 96) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6482,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R (R Z7551 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1168,(R (R Z4870 u72 72) u102 102),Z1168,Z1168⟩,⟨Z2083,(R (R Z5747 u96 96) u112 112),Z2083,Z2083⟩,⟨Z3099,Z6783,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),Z4318,Z7758,(R u15 Z531 15)⟩,⟨Z1401,(R Z5160 u102 102),Z1401,Z1401⟩,⟨Z2352,Z5986,Z2352,Z2352⟩,⟨(R u127 Z3256 127),Z6974,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,(R (R Z4528 u96 96) u106 106),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5283 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,Z7133,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R (R Z7401 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1000,(R Z4752 u72 72),Z1000,Z1000⟩,⟨Z1946,(R (R Z5618 u102 102) u106 106),Z1946,Z1946⟩,⟨(R u49 Z2920 49),Z6556,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z273,Z4190,Z7633,Z273⟩,⟨(R Z1285 u90 90),Z5060,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,(R (R Z5772 u100 100) u106 106),Z2143,Z2143⟩,⟨Z3119,Z6823,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z602 76),(R Z4354 u112 112),Z7822,(R u76 Z602 76)⟩,⟨Z1464,Z5192,Z1464,Z1464⟩,⟨Z2368,Z6054,Z2368,Z2368⟩,⟨(R u63 Z3273 63),Z7021,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4560 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,Z6320,Z2666,Z2666⟩,⟨Z3639,Z7185,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,(R Z3990 u72 72),(R (R Z7505 u24 24) u88 88),Z87⟩,⟨Z1048,(R Z4782 u72 72),Z1048,Z1048⟩,⟨Z2024,(R (R Z5665 u100 100) u106 106),Z2024,Z2024⟩,⟨Z2977,Z6650,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),Z4232,Z7663,(R u79 Z344 79)⟩,⟨(R u26 Z1302 26),(R Z5081 u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2217 108),(R Z5802 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3177,Z6866,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1502,Z5235,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6122,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R (R Z7068 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z767 15),(R Z4600 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1788,(R Z5365 u96 96),Z1788,Z1788⟩,⟨Z2700,(R (R Z6378 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3684,Z7217,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,(R Z4028 u72 72),(R (R Z7525 u24 24) u88 88),Z139⟩,⟨Z1107,(R Z4848 u72 72),Z1107,Z1107⟩,⟨Z2041,(R (R Z5715 u96 96) u100 100),Z2041,Z2041⟩,⟨(R u127 Z3049 127),Z6748,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4272 u96 96),Z7714,(R u65 Z440 65)⟩,⟨Z1370,(R (R Z5138 u96 96) u100 100),Z1370,Z1370⟩,⟨Z2327,(R Z5850 u106 106),Z2327,Z2327⟩,⟨(R u118 Z3221 118),Z6920,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z695,(R Z4488 u106 106),Z695,Z695⟩,⟨(R u26 Z1519 26),(R (R Z5261 u96 96) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2535 113),Z6186,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,Z7100,Z3465,Z3465⟩⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z4640,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1830,(R Z5385 u102 102),Z1830,Z1830⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6428,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,⟨Z3756,Z7256,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,Z7334,(R u65 Z26 65)⟩,⟨Z972,Z4706,Z972,Z972⟩,⟨Z1923,(R Z5476 u102 102),Z1923,Z1923⟩,⟨Z2859,Z6496,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),(R Z4154 u102 102),(R (R Z7561 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R (R Z4874 u72 72) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2096,(R (R Z5753 u100 100) u102 102),Z2096,Z2096⟩,⟨Z3106,(R (R Z6796 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4328 u96 96),Z7778,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1409 26),(R Z5164 u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2356,Z5996,Z2356,Z2356⟩,⟨(R u127 Z3260 127),Z6981,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z721,(R Z4536 u96 96),Z721,Z721⟩,⟨(R Z1628 u24 24),Z5289,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),Z6256,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3593,Z7152,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R (R Z7410 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1010,(R (R Z4759 u72 72) u102 102),Z1010,Z1010⟩,⟨Z1978,(R Z5628 u112 112),Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z6572,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4206,Z7642,(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1290 26),(R Z5066 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2153,(R (R Z5783 u100 100) u112 112),Z2153,Z2153⟩,⟨(R u63 Z3138 63),Z6830,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4362,Z7839,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1479,(R Z5197 u96 96),Z1479,Z1479⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6074,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3295 127),Z7040,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4572 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1734,(R Z5323 u112 112),Z1734,Z1734⟩,⟨Z2671,(R (R Z6352 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3651,(R (R Z7203 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4002 u72 72),(R (R Z7511 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1058,(R (R Z4789 u72 72) u100 100),Z1058,Z1058⟩,⟨Z2029,(R (R Z5676 u102 102) u112 112),Z2029,Z2029⟩,⟨Z2986,Z6706,Z2986,Z2986⟩⟩,⟨⟨(R Z374 u24 24),(R Z4240 u112 112),Z7675,(R Z374 u24 24)⟩,⟨(R u26 Z1306 26),Z5085,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u108 Z2224 108),(R Z5809 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3200,Z6884,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4454 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1506 26),(R Z5240 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2478,Z6132,Z2478,Z2478⟩,⟨Z3380,(R (R Z7085 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4608 u102 102) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R (R Z5369 u96 96) u112 112),Z1810,Z1810⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6390 u24 24) u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3710,Z7227,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4036 u72 72) u112 112),(R (R Z7532 u24 24) u88 88),(R Z165 u12 12)⟩,⟨(R u118 Z1112 118),(R (R Z4856 u72 72) u96 96),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2045,(R (R Z5719 u96 96) u102 102),Z2045,Z2045⟩,⟨(R u127 Z3057 127),Z6753,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4280 u102 102),Z7734,(R u65 Z449 65)⟩,⟨Z1382,(R Z5145 u96 96),Z1382,Z1382⟩,⟨Z2339,Z5890,Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z703,(R Z4500 u112 112),Z703,Z703⟩,⟨Z1536,(R (R Z5268 u100 100) u102 102),Z1536,Z1536⟩,⟨(R (R u113 Z2540 113) u114 114),Z6196,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3496,Z7108,Z3496,Z3496⟩⟩,⟨⟨Z917,(R Z4656 u106 106),Z917,Z917⟩,⟨(R Z1843 u44 44),(R Z5393 u112 112),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z6446,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩,⟨Z3761,Z7275,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,Z7350,(R u65 Z30 65)⟩,⟨Z979,(R Z4714 u112 112),Z979,Z979⟩,⟨Z1929,(R (R Z5601 u96 96) u106 106),Z1929,Z1929⟩,⟨(R Z2884 u24 24),Z6512,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z250,Z4168,Z7571,Z250⟩,⟨Z1235,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1235,Z1235⟩,⟨Z2125,(R (R Z5758 u100 100) u102 102),Z2125,Z2125⟩,⟨Z3110,(R (R Z6800 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),(R Z4336 u102 102),Z7791,(R u79 Z556 79)⟩,⟨(R u76 Z1430 76),(R Z5177 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2360,Z6028,Z2360,Z2360⟩,⟨(R u63 Z3265 63),Z6994,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4544 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R Z5296 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,Z7162,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R (R Z7490 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R Z1017 u88 88),(R Z4768 u72 72),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2002,(R (R Z5654 u96 96) u102 102),Z2002,Z2002⟩,⟨(R u113 Z2952 113),Z6600,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4214 u100 100),Z7646,(R (R Z299 u72 72) u102 102)⟩,⟨(R u26 Z1294 26),Z5072,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2157 u44 44),(R (R Z5789 u102 102) u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3153 127),Z6839,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4422,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1492,Z5202,Z1492,Z1492⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6098,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3320,Z7046,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),(R Z4580 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R Z5352 u96 96),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨Z2680,(R (R Z6359 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3668,(R (R Z7207 u24 24) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4010 u72 72) u100 100),(R (R Z7515 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1072,(R (R Z4795 u72 72) u112 112),Z1072,Z1072⟩,⟨Z2033,(R Z5704 u112 112),Z2033,Z2033⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R Z6717 u24 24) u88 88),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R Z378 u24 24),Z4250,Z7688,(R Z378 u24 24)⟩,⟨Z1343,(R Z5118 u102 102),Z1343,Z1343⟩,⟨(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R Z5813 u102 102) u112 112),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112)⟩,⟨Z3209,Z6894,Z3209,Z3209⟩⟩,⟨⟨Z684,Z4466,Z684,Z684⟩,⟨(R u26 Z1511 26),(R Z5248 u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2515 49),Z6148,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,(R (R Z7089 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4618 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5374 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6404,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,Z7237,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4046 u72 72),(R (R Z7539 u24 24) u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨(R u118 Z1122 118),(R (R Z4860 u72 72) u100 100),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2049,(R (R Z5723 u96 96) u102 102),Z2049,Z2049⟩,⟨Z3068,(R (R Z6765 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z459,Z4294,Z7741,Z459⟩,⟨Z1390,(R (R Z5150 u100 100) u106 106),Z1390,Z1390⟩,⟨Z2343,Z5960,Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4508,Z708,Z708⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5274 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6208,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7114,Z3506,Z3506⟩⟩,⟨⟨Z948,(R Z4668 u106 106),Z948,Z948⟩,⟨Z1885,(R Z5402 u106 106),Z1885,Z1885⟩,⟨(R u63 Z2820 63),Z6454,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3765,(R (R Z7293 u24 24) u88 88),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29983 ok29983)
