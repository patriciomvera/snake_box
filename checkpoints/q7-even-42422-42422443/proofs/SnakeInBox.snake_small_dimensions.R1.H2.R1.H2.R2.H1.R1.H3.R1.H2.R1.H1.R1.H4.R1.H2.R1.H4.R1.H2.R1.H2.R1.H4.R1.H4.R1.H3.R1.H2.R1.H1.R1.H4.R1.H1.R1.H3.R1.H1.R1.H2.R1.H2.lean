import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116971880478523408) (lf 57349) (lf 57349)) (node (lf 125905692598437) (lf 927841584031465526) (lf 125905692598437) (lf 125905692598437)) (node (lf 133605361344659) (lf 122610311200828) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 1098959680724369428) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624270987) (lf 1080947480969510936) (lf 13624270987) (lf 13624270987)) (node (lf 7315234859) (lf 122607894986760) (lf 7315234859) (lf 7315234859)) (node (lf 8389402717) (lf 115455969452114) (lf 8389402717) (lf 8389402717)) (node (lf 17249018097) (lf 828760195219259442) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182728842672787832836) (lf 819747495453573160) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 1099000914021089292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892455) (lf 101162049536008) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1098999263142838340) (lf 3293509) (lf 3293509))) (node (node (lf 85837127537679366701088780) (lf 688174) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 1004418176765280294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443662547) (lf 990868890010025996) (lf 16443662547) (lf 16443662547)) (lf 3408255))) (node (node (node (lf 1204363) (lf 1008885487811166224) (lf 1204363) (lf 1204363)) (node (lf 1035927981128999074) (lf 1080981565829988416) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12544308438262509879364) (lf 120959097602116) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 114852675792889672658288700) (lf 945846087204765732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 95118293049477) (lf 10469359644) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 122610311200776) (lf 3154468903) (lf 3154468903)) (node (lf 1826911) (lf 134153237332072) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 909828284765208632) (lf 3457297) (lf 3457297))) (node (node (lf 1677910023) (lf 927833887852838952) (lf 1677910023) (lf 1677910023)) (node (lf 66524279136297) (lf 945860935041040404) (lf 66524279136297) (lf 66524279136297)) (node (lf 13282196226605860044840) (lf 990902974870536200) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391829) (lf 9003002015344788996178) (lf 3391829) (lf 3391829))) (node (node (lf 221207) (lf 136347495432238) (lf 221207) (lf 221207)) (node (lf 5302214667) (lf 990896932791222314) (lf 5302214667) (lf 5302214667)) (node (lf 13724936103172250566740) (lf 76973062553612) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 102265520603182))) (node (node (node (lf 10000375941) (lf 702645109048705048) (lf 10000375941) (lf 10000375941)) (node (lf 2751766537) (lf 1080987063388209236) (lf 2751766537) (lf 2751766537)) (node (lf 2039961) (lf 115461539381318) (lf 2039961) (lf 2039961)) (node (lf 974959) (lf 801731997163995174) (lf 974959) (lf 974959))) (node (node (lf 13892722831) (lf 1116978477548437532) (lf 13892722831) (lf 13892722831)) (node (lf 3020234769) (lf 1004393985764278284) (lf 3020234769) (lf 3020234769)) (node (lf 17248821469) (lf 81368424022024) (lf 17248821469) (lf 17248821469)) (node (lf 3309861) (lf 990893080339775544) (lf 3309861) (lf 3309861))) (node (node (lf 18143619751945) (lf 1008900880973807660) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 1004403882979688484) (lf 1531963) (lf 1531963)) (node (lf 8389501029) (lf 7748299120674179547148) (lf 8389501029) (lf 8389501029)) (lf 3514795)) (node (node (lf 1826959) (lf 123157516910646) (lf 1826959) (lf 1826959)) (node (lf 6241689613) (lf 990889780932476978) (lf 6241689613) (lf 6241689613)) (node (lf 16712130791) (lf 7748461254658811691028) (lf 16712130791) (lf 16712130791)) (lf 6346364587667236257808))) (node (node (node (lf 9739988966106397196292) (lf 1134990677302951960) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 105012755791880) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029609626) (lf 1004423676739420234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 91266713436198) (lf 1958079) (lf 1958079))) (node (node (lf 5570207763) (lf 819747494782418984) (lf 5570207763) (lf 5570207763)) (node (lf 133603213631667) (lf 909832137485139980) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925283) (lf 909818389160312840) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 120953527566396) (lf 3522871) (lf 3522871))) (node (node (lf 3959660571) (lf 1008900880973955116) (lf 3959660571) (lf 3959660571)) (node (lf 35738221912093) (lf 105014367158308) (lf 35738221912093) (lf 35738221912093)) (node (lf 7584194665) (lf 801717706465624076) (lf 7584194665) (lf 7584194665)) (lf 3482023)) (node (node (lf 1008894837687255184) (lf 16912449600) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 16174932113) (lf 105015709335608) (lf 16174932113) (lf 16174932113)) (node (lf 13872528070710125199416) (lf 81371108769812) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 7895963147455695224848)))) (node (node (node (node (lf 286727) (lf 9664200720) (lf 286727) (lf 286727)) (node (lf 1026913085091496068) (lf 1135007169977516086) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1089990970752647314) (lf 14966161468) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 747687705345048612) (lf 16846250203) (lf 16846250203))) (node (node (lf 7453250302387237781643) (lf 6715371533333206204444) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 6375899144) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820701) (lf 1099000918718709842) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 97863783186482) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 9297978760649094119464) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 860285395295158292) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274535) (lf 4698112008) (lf 7047274535) (lf 7047274535)) (node (lf 3260743) (lf 990902974870536262) (lf 3260743) (lf 3260743))) (node (node (lf 121506572230797) (lf 16107044910) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 105014501408806) (lf 680003) (lf 680003)) (node (lf 16846315731) (lf 909804095509413900) (lf 16846315731) (lf 16846315731)) (lf 13087408144))) (node (node (node (lf 7158066364012550996100) (lf 1080943082922999824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1080987063388209216) (lf 1384489) (lf 1384489)) (node (lf 47834326425623) (lf 12818645060) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224719069) (lf 1098968476817063972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 774704907479523466) (lf 1080949679992455196) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91277957943849737030778894) (lf 7248535560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 778319) (lf 134155384815724) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 101162318069816) (lf 3326229) (lf 3326229))) (node (node (lf 10268893331) (lf 1116985074618368040) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 105013293416468) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315742795) (lf 990907372917112840) (lf 7315742795) (lf 7315742795)) (node (lf 3490135) (lf 1098999263142936668) (lf 3490135) (lf 3490135))) (node (node (lf 1319063) (lf 131948912214062) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 122606955888682) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135043461982863588) (lf 738671707312914452) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 548928))) (node (node (node (lf 1105927) (lf 6715371531134182948888) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 9298167937122211463254) (lf 57727112224777) (lf 57727112224777)) (node (lf 67626072694859) (lf 120952655151174) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 7453313359374526644262) (lf 2105591) (lf 2105591))) (node (node (lf 1187857) (lf 8265105201110486532124) (lf 1187857) (lf 1187857)) (node (lf 7583670289) (lf 801717705861644300) (lf 7583670289) (lf 7583670289)) (node (lf 942183) (lf 81371108376584) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 1098979471933669432) (lf 3162411) (lf 3162411))) (node (node (lf 10330428900450345598984) (lf 100067101294636) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 90166329376804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584210991) (lf 9002677717688710758412) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 4362346525) (lf 12482773050) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 97863783407666) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 9002839851673342902292) (lf 16577880247) (lf 16577880247)) (lf 8264825971336519286800))) (node (node (node (lf 9740061028098951421956) (lf 113259898847256) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 81370235961352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510321755) (lf 122609103339594) (lf 6510321755) (lf 6510321755)) (node (lf 8658067577) (lf 91266713714726) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013707411) (lf 963862685005758504) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322978) (lf 945832893937762316) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7315726437) (lf 91266713174024) (lf 7315726437) (lf 7315726437)) (node (lf 3440955) (lf 111055641034820) (lf 3440955) (lf 3440955))) (node (node (lf 10537361547) (lf 981879282807242796) (lf 10537361547) (lf 10537361547)) (node (lf 11658900736126696767532) (lf 122606553235492) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 17181843694) (lf 7453313345080875483148) (lf 17181843694) (lf 17181843694)) (lf 3252619)) (node (node (lf 417827) (lf 14630469716) (lf 417827) (lf 417827)) (node (lf 131956429406352) (lf 1098983324787834936) (lf 131956429406352) (lf 131956429406352)) (node (lf 17249018101) (lf 8117477200926966628372) (lf 17249018101) (lf 17249018101)) (lf 774698303832293392)))) (node (node (node (node (lf 1106053) (lf 119856431841296) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 8265123232001670463546) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995624981) (lf 6375915588) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732084845) (lf 7453313358275015016484) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946296333) (lf 8264898035527627112476) (lf 1946296333) (lf 1946296333)) (node (lf 7315365933) (lf 14965850120) (lf 7315365933) (lf 7315365933)) (node (lf 123709890977949) (lf 120953527591004) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326211) (lf 101159633649720) (lf 3326211) (lf 3326211))) (node (node (lf 702645114753925252) (lf 927833887450071080) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925142) (lf 81370236354580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577781927) (lf 7248248840) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 945866979402203210) (lf 3391821) (lf 3391821))) (node (node (lf 121506572181645) (lf 102260219002926) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 860288695306485802) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2007157) (lf 909804097522712588) (lf 2007157) (lf 2007157)) (lf 13087473688))) (node (node (node (lf 2483101701) (lf 8265123208911926280208) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 1135043453861691456) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134423) (lf 7248535620) (lf 14430134423) (lf 14430134423)) (node (lf 140754468946140) (lf 8117513238520078680100) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3154255887) (lf 10469670940) (lf 3154255887) (lf 3154255887)) (node (lf 7583686701) (lf 134155384815624) (lf 7583686701) (lf 7583686701)) (node (lf 1827023) (lf 909804095508938760) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 101162318086200) (lf 3391773) (lf 3391773))) (node (node (lf 12282159251) (lf 8855446054063609479208) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297257) (lf 122605479493652) (lf 136901614297257) (lf 136901614297257)) (node (lf 16040943787) (lf 1098999263142838280) (lf 16040943787) (lf 16040943787)) (lf 3178845)) (node (node (lf 1269911) (lf 1135026961187029038) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 105015306321970) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138555110105316) (lf 747678906030800916) (lf 138555110105316) (lf 138555110105316)) (lf 16107724912))) (node (node (node (lf 4765048839) (lf 94568200896536) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 9298240000213807661152) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357895706) (lf 12818677830) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 91264028999718) (lf 2056439) (lf 2056439))) (node (node (lf 10035172900632860393480) (lf 9298167905236374257692) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7583834129) (lf 76972189777932) (lf 7583834129) (lf 7583834129)) (node (lf 1990885) (lf 90163980304392) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 7248314428) (lf 3326251) (lf 3326251))) (node (node (lf 12416393367) (lf 11543412780) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998078618) (lf 909832139095752740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16175194343) (lf 738667311950757900) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 6509830169) (lf 138550948364346) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339913230) (lf 105015709040696) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2039929) (lf 990873288056471572) (lf 2039929) (lf 2039929)) (lf 702640711002193936))) (node (node (node (lf 5033287691) (lf 136349643374616) (lf 5033287691) (lf 5033287691)) (node (lf 1053944578930204834) (lf 122606552645640) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 68725718605909) (lf 1098989372571549770) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034785) (lf 8117396148228301717546) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 105012756545548) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 93465468026888) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 111057654333508) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 9298122878036193493036) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1004400584578973734) (lf 516155) (lf 516155)) (node (lf 7852679251) (lf 9002839847275296391180) (lf 7852679251) (lf 7852679251)) (lf 3506553)) (node (node (lf 1466531) (lf 119861129461846) (lf 1466531) (lf 1466531)) (node (lf 63228026200147) (lf 14965833788) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153058410315284664) (lf 8117513229723985657876) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 8264916043329066860560)))) (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 123151745450048) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045637) (lf 122609103093828) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366077) (lf 990882084149493796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 95118293049483) (lf 774704900902060060) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119165653132) (lf 115455096930312) (lf 95119165653132) (lf 95119165653132)) (node (lf 123160135155868) (lf 1099000919389798492) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293449) (lf 101162049568824) (lf 3293449) (lf 3293449))) (node (node (lf 85771907383428) (lf 1008898681950699560) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 122605479182356) (lf 35737953558569) (lf 35737953558569)) (node (lf 66528037642281) (lf 120952453627912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162451) (lf 1098989367538286666) (lf 3162451) (lf 3162451))) (node (node (lf 990879889489084556) (lf 5637668910) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 122606955561002) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13724936103172250681444) (lf 9002956940865608237068) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 11544059948))) (node (node (node (lf 4630618117) (lf 9150666003643397701648) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 8265123242996786741326) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761433) (lf 134155384815684) (lf 1761433) (lf 1761433)) (node (lf 1056863) (lf 90167202086948) (lf 1056863) (lf 1056863))) (node (node (lf 5301723143) (lf 819740898383806492) (lf 5301723143) (lf 5301723143)) (node (lf 4362461201) (lf 860277698176778252) (lf 4362461201) (lf 4362461201)) (node (lf 12987084341976450695200) (lf 738671705165299720) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178789) (lf 909828287046959160) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 11543101484) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475176) (lf 860280998322323492) (lf 136351858475176) (lf 136351858475176)) (node (lf 1126030764498567338) (lf 6789068428839538032652) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408225)) (node (node (lf 1237135) (lf 1135039055815114798) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 105015306403890) (lf 7315628107) (lf 7315628107)) (node (lf 8121147479) (lf 9002776801278559600660) (lf 8121147479) (lf 8121147479)) (lf 119857706909760))) (node (node (node (lf 13745036271623) (lf 10200924184) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342758052) (lf 122606552866852) (lf 11342758052) (lf 11342758052)) (node (lf 138003542139083) (lf 134148203995206) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 91266713354278) (lf 2023663) (lf 2023663))) (node (node (lf 1204243) (lf 774711499179786280) (lf 1204243) (lf 1204243)) (node (lf 11289668611578869858322) (lf 122604942295052) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1892547) (lf 765703198936973320) (lf 1892547) (lf 1892547)) (node (lf 3227955) (lf 111057654333500) (lf 3227955) (lf 3227955))) (node (node (lf 12416458905) (lf 138550008840236) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 1004418176631062564) (lf 68723839311931) (lf 68723839311931)) (node (lf 1080995317913796814) (lf 747674511205515276) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3260781)) (node (node (lf 10805813401) (lf 14630469696) (lf 10805813401) (lf 10805813401)) (node (lf 1071978770998050958) (lf 122607895101496) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950943288) (lf 909808493555908628) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 756683905322778640))) (node (node (node (lf 10403029131) (lf 83568521379864) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 105015306240008) (lf 1417261) (lf 1417261)) (node (lf 68725718605853) (lf 1004423677276291154) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657838145) (lf 93465468239914) (lf 8657838145) (lf 8657838145))) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 76973062479884) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564517) (lf 101159096745992) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 115455700910148) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 9150666019036560490540) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 91265841004582) (lf 1564855) (lf 1564855)) (node (lf 8255332403) (lf 76973062193164) (lf 8255332403) (lf 8255332403)) (lf 3391869)) (node (node (lf 88255274378863047984037892) (lf 138553498501216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102158438020455122562727954) (lf 111057050353724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255266907) (lf 990873289130475540) (lf 8255266907) (lf 8255266907)) (lf 79169132544016))))) (node (node (node (node (node (lf 155653) (lf 1134986279256440848) (lf 155653) (lf 155653)) (node (lf 125905424130181) (lf 100061195796534) (lf 125905424130181) (lf 125905424130181)) (node (lf 1089990970954113218) (lf 12818645052) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 6789149506826970382372) (lf 16980598971) (lf 16980598971))) (node (node (lf 11476885643) (lf 1134990677303263256) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898341) (lf 12818284552) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510321693) (lf 122609640243282) (lf 6510321693) (lf 6510321693)) (node (lf 1157563659344281824) (lf 97863514685490) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 83418980732527781374738436) (lf 819747496795750440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 860277698713649172) (lf 101717107957911) (lf 101717107957911)) (node (lf 7449944167) (lf 101162317971464) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 7248609348) (lf 3342661) (lf 3342661))) (node (node (lf 85837127663781805736280076) (lf 14362001454) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 1004423674323501094) (lf 565315) (lf 565315)) (node (lf 16443662515) (lf 76972793823244) (lf 16443662515) (lf 16443662515)) (lf 3441023))) (node (node (node (lf 1335435) (lf 1080943082922835984) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 1008926169741606976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12544308438262509764628) (lf 120952655151172) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792889672121417788) (lf 990882084149559332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6346382602072256233604) (lf 85766202310684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 12818645000) (lf 25841409253391) (lf 25841409253391)) (node (lf 794719) (lf 134148204068959) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 945857082321043512) (lf 3178773) (lf 3178773))) (node (node (lf 3691192343) (lf 7896134297435675148328) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 945837291984273428) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282196226605860028456) (lf 111057654333448) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359063) (lf 115455969525842) (lf 3359063) (lf 3359063))) (node (node (lf 188431) (lf 138546787123246) (lf 188431) (lf 188431)) (node (lf 58829174300683) (lf 1004423674591936554) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104933028083) (lf 1098955282677825548) (lf 139104933028083) (lf 139104933028083)) (lf 10939269166))) (node (node (node (lf 11074117765) (lf 8264843990133075312664) (lf 11074117765) (lf 11074117765)) (node (lf 7046766629) (lf 1135030259721961556) (lf 7046766629) (lf 7046766629)) (node (lf 136354475983000) (lf 115455096930374) (lf 136354475983000) (lf 136354475983000)) (node (lf 909407) (lf 801731997835083814) (lf 909407) (lf 909407))) (node (node (lf 13892706443) (lf 981870486714220572) (lf 13892706443) (lf 13892706443)) (node (lf 7583670313) (lf 860280996711710732) (lf 7583670313) (lf 7583670313)) (node (lf 1843361) (lf 945837291111350280) (lf 1843361) (lf 1843361)) (node (lf 3326245) (lf 9003002001051137835064) (lf 3326245) (lf 3326245))) (node (node (lf 31337759285257) (lf 1080958476085477420) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 105014366797860) (lf 33539064487979) (lf 33539064487979)) (node (lf 110016824881924623630630956) (lf 8117234002149041668108) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539297)) (node (node (lf 8191210140627507527822) (lf 131953610063926) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315431437) (lf 1004423675128807474) (lf 7315431437) (lf 7315431437)) (node (lf 16712130775) (lf 8117396136133673811988) (lf 16712130775) (lf 16712130775)) (lf 684626311284719632))) (node (node (node (lf 9740061023700435124228) (lf 100065759117336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 76972189384712) (lf 32438747504683) (lf 32438747504683)) (node (lf 9224371956382669815962) (lf 111057654333503) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 1098969576328708134) (lf 1827007) (lf 1827007))) (node (node (lf 5570453523) (lf 837761893560336424) (lf 5570453523) (lf 5570453523)) (node (lf 133602945163411) (lf 909804096918732812) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990851) (lf 945847186716147720) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 1098999263142838332) (lf 3277113) (lf 3277113))) (node (node (lf 6107144219) (lf 1080958476085624876) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311917) (lf 90166933577764) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657969261) (lf 801717706734059532) (lf 8657969261) (lf 8657969261)) (lf 3178869)) (node (node (lf 303139) (lf 13825114190) (lf 303139) (lf 303139)) (node (lf 1974497) (lf 101162049855544) (lf 1974497) (lf 1974497)) (node (lf 16712130805) (lf 1098959680724041748) (lf 16712130805) (lf 16712130805)) (lf 8264898028930557345808)))) (node (node (node (node (lf 155659) (lf 113259361976336) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 981886979388473402) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8929206034056095482002) (lf 134153237332028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 765702100633337892) (lf 16846250171) (lf 16846250171))) (node (node (lf 1155085) (lf 6862945485923151052828) (lf 1155085) (lf 1155085)) (node (lf 4094009381) (lf 14965833736) (lf 4094009381) (lf 4094009381)) (node (lf 68725718556701) (lf 120959097700444) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 909824988243640370) (lf 3219847) (lf 3219847))) (node (node (lf 10182981046451145187332) (lf 837761893963087912) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 1004403881905946644) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986798631) (lf 111055640952840) (lf 7986798631) (lf 7986798631)) (node (lf 3293511) (lf 111057654333510) (lf 3293511) (lf 3293511))) (node (node (lf 88521223348365) (lf 16643981358) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 122606687453222) (lf 1663171) (lf 1663171)) (node (lf 16846315699) (lf 76973062275084) (lf 16846315699) (lf 16846315699)) (lf 837759150552727568))) (node (node (node (lf 1089541) (lf 1134986279256752144) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1135030259721961536) (lf 2751782949) (lf 2751782949)) (node (lf 12618104422856248672278) (lf 6980100164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975708) (lf 8117477209723059650596) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 774704907278172292) (lf 100066027552796) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154485289) (lf 14966161416) (lf 3154485289) (lf 3154485289)) (node (lf 1843423) (lf 747674506507681800) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 1098979471933341752) (lf 3375385) (lf 3375385))) (node (node (lf 10268893319) (lf 8043744278822639026216) (lf 10268893319) (lf 10268893319)) (node (lf 66524279021593) (lf 81370840555540) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315742763) (lf 1098993765584617480) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 1098999263142969436) (lf 3359067) (lf 3359067))) (node (node (lf 1319055) (lf 138546787287086) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 1098983323848310826) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138555110105330) (lf 7748371182666264117268) (lf 138555110105330) (lf 138555110105330)) (lf 1597504))) (node (node (node (lf 1006706695) (lf 756688304577249304) (lf 1006706695) (lf 1006706695)) (node (lf 3825541129) (lf 8855446081551400173658) (lf 3825541129) (lf 3825541129)) (node (lf 50033349713947) (lf 122610311200838) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105583) (lf 8117396146029278461990) (lf 2105583) (lf 2105583))) (node (node (lf 1140973577) (lf 8265123215508996046876) (lf 1140973577) (lf 1140973577)) (node (lf 4362412049) (lf 860288693293219852) (lf 4362412049) (lf 4362412049)) (node (lf 106994141370981130044981282) (lf 1098959680723648520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195179) (lf 111055641018428) (lf 3195179) (lf 3195179))) (node (node (lf 10330428900450345582600) (lf 102266124582956) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 122606552907812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449731119) (lf 738667308729532428) (lf 7449731119) (lf 7449731119)) (lf 3342691)) (node (node (lf 6509830173) (lf 12482936890) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 122607492759602) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 81368424349716) (lf 16577781975) (lf 16577781975)) (lf 8855121781696298680336))) (node (node (node (lf 1138699) (lf 10201235480) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 122605478772744) (lf 102815948431499) (lf 102815948431499)) (node (lf 68725987057755) (lf 111063493083210) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 1098969576328986662) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161191059) (lf 1008898681950552104) (lf 14161191059) (lf 14161191059)) (node (lf 1089971177395601554) (lf 1004418175020449804) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852597349) (lf 1098969576328445960) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 120952453644356) (lf 3506491) (lf 3506491))) (node (node (lf 12550643867) (lf 1008900880974118956) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227884572) (lf 1098983323445657636) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990771) (lf 8117396131735627300876) (lf 1990771) (lf 1990771)) (lf 3375481)) (node (node (lf 1351843) (lf 15033172052) (lf 1351843) (lf 1351843)) (node (lf 1728595) (lf 1099000916973879352) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 909808495569223700) (lf 141303956283577) (lf 141303956283577)) (lf 94567664025616)))) (node (node (node (node (lf 1138821) (lf 123154966773776) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 9298276008120105762874) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 64327135158341) (lf 14965850180) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084797) (lf 8117396144929766834212) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 80999653353768227677749252) (lf 8855193845887406506012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723173) (lf 111063492804616) (lf 59927477723173) (lf 59927477723173)) (node (lf 139103053766813) (lf 122610311331932) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178761) (lf 101159767867448) (lf 3178761) (lf 3178761))) (node (node (lf 702645114753925252) (lf 92364614402088) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 122605479165972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135255904018598) (lf 134148203708424) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359055) (lf 990902975675990090) (lf 3359055) (lf 3359055))) (node (node (lf 720662262378037388) (lf 981886979388424238) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 105014769451050) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528306159701) (lf 909804097791148044) (lf 66528306159701) (lf 66528306159701)) (lf 89620667170844))) (node (node (node (lf 4630585349) (lf 8855419019271705673744) (lf 4630585349) (lf 4630585349)) (node (lf 3825541159) (lf 1008919572671791182) (lf 3825541159) (lf 3825541159)) (node (lf 1108007568553951382) (lf 14966161476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105000128732) (lf 9002956954059747770404) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5301739535) (lf 123155772080156) (lf 5301739535) (lf 5301739535)) (node (lf 4362461225) (lf 860268902083624972) (lf 4362461225) (lf 4362461225)) (node (lf 1843297) (lf 76972793364488) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 1098979471933358136) (lf 3359007) (lf 3359007))) (node (node (lf 14429642899) (lf 9150593959243499175976) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 1098983322371915796) (lf 136901614297241) (lf 136901614297241)) (node (lf 16846250187) (lf 7248609288) (lf 16846250187) (lf 16846250187)) (lf 3342685)) (node (node (lf 1269903) (lf 1080987063388209198) (lf 1269903) (lf 1269903)) (node (lf 6241738821) (lf 105015306387506) (lf 6241738821) (lf 6241738821)) (node (lf 2023543) (lf 747678906701889556) (lf 2023543) (lf 2023543)) (lf 102265520652346))) (node (node (node (lf 11208351879) (lf 774702703086764056) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 14965792776) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510733439179) (lf 7248535622) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 91264163217446) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 9298275991627431346204) (lf 9731956877) (lf 9731956877)) (node (lf 11216124825265393434640) (lf 122604942229516) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1876163) (lf 90164517175304) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 134148203774012) (lf 3359023) (lf 3359023))) (node (node (lf 101715631349909) (lf 117659287601196) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998013082) (lf 909817291058266148) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16175194319) (lf 747674508521160716) (lf 16175194319) (lf 16175194319)) (lf 3342697)) (node (node (lf 4362346513) (lf 13825065024) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 101161445654584) (lf 16040714443) (lf 16040714443)) (node (lf 70926621122665) (lf 81370840268820) (lf 70926621122665) (lf 70926621122665)) (lf 8264843985735028801552))) (node (node (node (lf 2885902347) (lf 138548666662936) (lf 2885902347) (lf 2885902347)) (node (lf 1053936882281627786) (lf 105014500835336) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 51133398294557) (lf 1098989367538212938) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 828755797172748330) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161240211) (lf 102265856147496) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 76972794044428) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 97860561813512) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 111057922768964) (lf 3506497) (lf 3506497))) (node (node (lf 12550627467) (lf 8265123224305089069100) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 1004403883113906214) (lf 516151) (lf 516151)) (node (lf 7852679219) (lf 76970377838604) (lf 7852679219) (lf 7852679219)) (lf 3539321)) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (node (lf 102158438020456222141603906) (lf 12818366524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 945837292588253204) (lf 2056315) (lf 2056315)) (lf 8855211853688846254096)))) (node (node (node (node (lf 1204359) (lf 7896026197850478526480) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 131948912214080) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995510293) (lf 115461539381316) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329235005) (lf 90166933291044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321394720901) (lf 94568469331996) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611226252) (lf 122609640030216) (lf 11611226252) (lf 11611226252)) (node (lf 1135030266232520860) (lf 12818677864) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326217) (lf 101162318004280) (lf 3326217) (lf 3326217))) (node (node (lf 85772108734596) (lf 1080956277062369320) (lf 85772108734596) (lf 85772108734596)) (node (lf 35737953558553) (lf 909832138022010900) (lf 35737953558553) (lf 35737953558553)) (node (lf 108807751488355205487820840) (lf 6979878920) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195219) (lf 1098989367538319434) (lf 3195219) (lf 3195219))) (node (node (lf 990878240020267148) (lf 117653516058670) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 105014769532970) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681428) (lf 990868890815528972) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 94568939257900))) (node (node (node (lf 2483200005) (lf 9298239956233342550032) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 9298167932724164952142) (lf 57728185999399) (lf 57728185999399)) (node (lf 16711868569) (lf 111063492804678) (lf 16711868569) (lf 16711868569)) (node (lf 1007735) (lf 1098968476817358884) (lf 1007735) (lf 1007735))) (node (node (lf 5301985295) (lf 9150422815860589019164) (lf 5301985295) (lf 5301985295)) (node (lf 7583834159) (lf 738667311078342668) (lf 7583834159) (lf 7583834159)) (node (lf 12987084341976450695200) (lf 747678904554258440) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195173) (lf 8117513249515194957880) (lf 3195173) (lf 3195173))) (node (node (lf 1253401) (lf 837764092583591980) (lf 1253401) (lf 1253401)) (node (lf 136351858475160) (lf 860285396368900132) (lf 136351858475160) (lf 136351858475160)) (node (lf 7584194667) (lf 666609714691473420) (lf 7584194667) (lf 7584194667)) (lf 3440993)) (node (node (lf 1564823) (lf 102266795671606) (lf 1564823) (lf 1564823)) (node (lf 6241738765) (lf 122607492448306) (lf 6241738765) (lf 6241738765)) (node (lf 8121147447) (lf 828743699860488212) (lf 8121147447) (lf 8121147447)) (lf 123156241842240))) (node (node (node (lf 13745036271621) (lf 83567179055128) (lf 13745036271621) (lf 13745036271621)) (node (lf 101166412513444) (lf 12818571332) (lf 101166412513444) (lf 101166412513444)) (node (lf 121510733373595) (lf 134155384815686) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 1098969576328626214) (lf 2023647) (lf 2023647))) (node (node (lf 1543675923) (lf 774711500521963560) (lf 1543675923) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 105012756267020) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892515) (lf 828753594659684360) (lf 1892515) (lf 1892515)) (node (lf 3326259) (lf 111057922768956) (lf 3326259) (lf 3326259))) (node (node (lf 828750302635278484) (lf 819749694476828716) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064438813) (lf 990896932388569124) (lf 33539064438813) (lf 33539064438813)) (node (lf 1974385) (lf 765688906493804556) (lf 1974385) (lf 1974385)) (lf 3211631)) (node (node (lf 10805813393) (lf 15033172032) (lf 10805813393) (lf 10805813393)) (node (lf 1843407) (lf 909832140437930040) (lf 1843407) (lf 1843407)) (node (lf 13872528070710259515448) (lf 945837291111743508) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 92368640737296))) (node (node (node (lf 11476770955) (lf 1008889885857677336) (lf 11476770955) (lf 11476770955)) (node (lf 3020251173) (lf 122607492284424) (lf 3020251173) (lf 3020251173)) (node (lf 6510321749) (lf 115461539561554) (lf 6510321749) (lf 6510321749)) (node (lf 17249050873) (lf 909820590197129258) (lf 17249050873) (lf 17249050873))) (node (node (lf 15944596496403) (lf 131952670539816) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855654) (lf 122604942622732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6778560549) (lf 101159633616904) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 1098993765584617540) (lf 3195205) (lf 3195205))) (node (node (lf 33537051025429) (lf 12214255662) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362575929) (lf 122606687125542) (lf 4362575929) (lf 4362575929)) (node (lf 7718199347) (lf 76970512121868) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 10773348921001831055364) (lf 136355548954736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222074355730) (lf 115461539381308) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 9003001981259928535060) (lf 8255135803) (lf 8255135803)) (lf 963849490866225168))))) (node (node (node (node (node (lf 90119) (lf 100065222246416) (lf 90119) (lf 90119)) (node (lf 774711505958748292) (lf 981884780365217846) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 981902380672499858) (lf 12818677820) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 747687702123823140) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624369291) (lf 756690502392545308) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964965) (lf 14965768200) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725987057693) (lf 1098993770618060882) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 945853783786160178) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046451145187346) (lf 8264961092519480180776) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135802102669491) (lf 1004392886789505044) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986815079) (lf 1098979471933243400) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 134148204068932) (lf 3162439) (lf 3162439))) (node (node (lf 86322065875085) (lf 14630469678) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 105014501376038) (lf 581699) (lf 581699)) (node (lf 16577880275) (lf 76973062258700) (lf 16577880275) (lf 16577880275)) (lf 3506559))) (node (node (node (lf 1597579) (lf 1116971880478670864) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1080983764853276736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761367) (lf 122610311200836) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 90166933356580) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 702640716170477700) (lf 85767544487964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026049810471) (lf 6980100104) (lf 61026049810471) (lf 61026049810471)) (node (lf 778331) (lf 134153237332076) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 990893079265837112) (lf 3277077) (lf 3277077))) (node (node (lf 5838675991) (lf 963862685006069800) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 990873288258060308) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925227) (lf 111057922768904) (lf 1925227) (lf 1925227)) (node (lf 3408215) (lf 1098993765584797778) (lf 3408215) (lf 3408215))) (node (node (lf 86441664369572614215221262) (lf 1080977167783411758) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979607051) (lf 105014769811498) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104933028069) (lf 1098955282677858316) (lf 139104933028069) (lf 139104933028069)) (lf 138549404860462))) (node (node (node (lf 11074183301) (lf 6346436649659320827928) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 1135039055815114836) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794139) (lf 122609640030278) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 801732000116785190) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892706439) (lf 1008892084881096732) (lf 13892706439) (lf 13892706439)) (node (lf 4362444817) (lf 765688908842614796) (lf 4362444817) (lf 4362444817)) (node (lf 843877) (lf 990873288056143880) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 101162318364728) (lf 3162407) (lf 3162407))) (node (node (lf 10330428900450345598996) (lf 1116987273641312300) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487963) (lf 122606552842276) (lf 33539064487963) (lf 33539064487963)) (node (lf 1957999) (lf 666609717644263436) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 2214830105) (lf 136351656640566) (lf 2214830105) (lf 2214830105)) (node (lf 7315628045) (lf 105015306682418) (lf 7315628045) (lf 7315628045)) (node (lf 16712130743) (lf 828743702276407316) (lf 16712130743) (lf 16712130743)) (lf 83572547584016))) (node (node (node (lf 9740061028098481635332) (lf 102264782405656) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90068884532267570048622626) (lf 122604941836296) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1810525) (lf 111063493050442) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 909818391173873702) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10134659219) (lf 92363272077352) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 1004413776973873164) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990819) (lf 990883183660941320) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 7248609340) (lf 3359035) (lf 3359035))) (node (node (lf 6107389979) (lf 1116987273641459756) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 105014367191076) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657969257) (lf 828739301277106188) (lf 8657969257) (lf 8657969257)) (lf 3277173)) (node (node (lf 319523) (lf 117661569302606) (lf 319523) (lf 319523)) (node (lf 1843345) (lf 105015709368376) (lf 1843345) (lf 1843345)) (node (lf 136905775554745) (lf 990873288056553492) (lf 136905775554745) (lf 136905775554745)) (lf 8855193839290336739344)))) (node (node (node (node (lf 548875) (lf 9664364560) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1080966172667019322) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 134155384815676) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 828752495416639524) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140957195) (lf 756690503600504860) (lf 1140957195) (lf 1140957195)) (node (lf 3020201997) (lf 12818366472) (lf 3020201997) (lf 3020201997)) (node (lf 8389369885) (lf 120953259155548) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 909824988512075826) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657363) (lf 9150422822457658785832) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 105013293056020) (lf 135801968418983) (lf 135801968418983)) (node (lf 6912794663) (lf 120952453562376) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 120953527566406) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682645) (lf 16912449582) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 1099000915765919782) (lf 1728707) (lf 1728707)) (node (lf 16309182643) (lf 1098955282677547020) (lf 16309182643) (lf 16309182643)) (lf 89619861864464))) (node (node (node (lf 872488965) (lf 8265105194513416765456) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 1117024657037197376) (lf 31338833174565) (lf 31338833174565)) (node (lf 12618104422856248573974) (lf 14966128708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468946164) (lf 909817291662245924) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 774704907479523460) (lf 102265050841116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362461229) (lf 134153237331976) (lf 4362461229) (lf 4362461229)) (node (lf 1827035) (lf 76969840574472) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 909828284765225016) (lf 3424537) (lf 3424537))) (node (node (lf 12282175639) (lf 8265105207707556298792) (lf 12282175639) (lf 12282175639)) (node (lf 11511056563710617518104) (lf 105013293449236) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7181262891) (lf 120953259130888) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 134148204101736) (lf 3391835) (lf 3391835))) (node (node (lf 1564833) (lf 1080981565829988398) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 1099000916034355242) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355885498596) (lf 8117306064141126238228) (lf 136355885498596) (lf 136355885498596)) (lf 688163))) (node (node (node (lf 2617319431) (lf 9150341748868272947224) (lf 2617319431) (lf 2617319431)) (node (lf 7046897705) (lf 9298167939321234718810) (lf 7046897705) (lf 7046897705)) (node (lf 67626072694811) (lf 12818645062) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105567) (lf 828753597881057318) (lf 2105567) (lf 2105567))) (node (node (lf 1140957193) (lf 9298140883638609985564) (lf 1140957193) (lf 1140957193)) (node (lf 7583834153) (lf 828739303625916428) (lf 7583834153) (lf 7583834153)) (node (lf 1892581) (lf 747687700647411720) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 120952453627964) (lf 3244331) (lf 3244331))) (node (node (lf 101715094462613) (lf 11543248940) (lf 101715094462613) (lf 101715094462613)) (node (lf 855786745484361882) (lf 105014366879780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 110620845065368920025317422) (lf 738667309266403340) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178857)) (node (node (lf 2214797329) (lf 123157785346106) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 1098983324385181746) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781943) (lf 81368558567444) (lf 16577781943) (lf 16577781943)) (lf 6346382602065745772560))) (node (node (node (lf 2885787659) (lf 123155503644696) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 105014366601224) (lf 129205167038635) (lf 129205167038635)) (node (lf 53332555816989) (lf 111057922941002) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 828755794488393770) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013723795) (lf 1080956277062221864) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 990868890211549196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7047258181) (lf 93462515236872) (lf 7047258181) (lf 7047258181)) (node (lf 3178813) (lf 6979895364) (lf 3178813) (lf 3178813))) (node (node (lf 14698127515) (lf 1135001672419541036) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 1098968476817285156) (lf 1564735) (lf 1564735)) (node (lf 7986913395) (lf 828739304229896204) (lf 7986913395) (lf 7986913395)) (lf 3424633)) (node (node (lf 1368227) (lf 16107044948) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 12818350140) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114361) (lf 909808495837659156) (lf 16712114361) (lf 16712114361)) (lf 774698305040252944)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 963883575726948416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 111063492804676) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926889558125) (lf 828752498369429540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86321394720907) (lf 9150341751067296202780) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119232770189) (lf 122609103093768) (lf 95119232770189) (lf 95119232770189)) (node (lf 139103322218653) (lf 1098999268176199772) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211529) (lf 909828284765143096) (lf 3211529) (lf 3211529))) (node (node (lf 85772108734610) (lf 963862685005905960) (lf 85772108734610) (lf 85772108734610)) (node (lf 9076653868811560468630) (lf 105013293137940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642343) (lf 111055641018376) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408207) (lf 990902975944425546) (lf 3408207) (lf 3408207))) (node (node (lf 8117288054694580748428) (lf 1008908577555300398) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 122606955495466) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727597867093) (lf 9002920912068589207564) (lf 68727597867093) (lf 68727597867093)) (lf 92364614205475))) (node (node (node (lf 1409392645) (lf 8855446040869469945872) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 8043744299713359953998) (lf 2751782921) (lf 2751782921)) (node (lf 1843415) (lf 134153237332036) (lf 1843415) (lf 1843415)) (node (lf 140754468896988) (lf 990882084955062308) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3154239499) (lf 131951865233436) (lf 3154239499) (lf 3154239499)) (node (lf 3154452497) (lf 666609717040283660) (lf 3154452497) (lf 3154452497)) (node (lf 1585337444088922204) (lf 76973061799944) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490079) (lf 8117477220718175928376) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 9150666016837537234984) (lf 12282159239) (lf 12282159239)) (node (lf 136901614182553) (lf 1099000914557960212) (lf 136901614182553) (lf 136901614182553)) (node (lf 16846250155) (lf 134148204068872) (lf 16846250155) (lf 16846250155)) (lf 3318163)) (node (node (lf 1564827) (lf 1135030259721961518) (lf 1564827) (lf 1564827)) (node (lf 7315480645) (lf 97862910771250) (lf 7315480645) (lf 7315480645)) (node (lf 8121147507) (lf 747678908983590932) (lf 8121147507) (lf 8121147507)) (lf 1080966176089964602))) (node (node (node (lf 11208417415) (lf 774702704428941336) (lf 11208417415) (lf 11208417415)) (node (lf 101166412513444) (lf 122604942254092) (lf 101166412513444) (lf 101166412513444)) (node (lf 138003542139091) (lf 14966161478) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 990883183661121574) (lf 2056415) (lf 2056415))) (node (node (lf 10805715085) (lf 774711497971826728) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 105012756250636) (lf 1466419) (lf 1466419)) (node (lf 1925351) (lf 990882084149297160) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 120952453644348) (lf 3211569) (lf 3211569))) (node (node (lf 10805780629) (lf 119858310889516) (lf 10805780629) (lf 10805780629)) (node (lf 35738222026797) (lf 1004413778584485924) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040943823) (lf 747674508655378444) (lf 16040943823) (lf 16040943823)) (lf 3178861)) (node (node (lf 6509830161) (lf 688192) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 122607895085112) (lf 13893197967) (lf 13893197967)) (node (lf 66528306077753) (lf 81371108704276) (lf 66528306077753) (lf 66528306077753)) (lf 9297861653864642740240))) (node (node (node (lf 5033517067) (lf 819738699360550936) (lf 5033517067) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 105014769303560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8389369947) (lf 1099000918181838922) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 990885382684377130) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161436819) (lf 11274813480) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508531) (lf 122604942589964) (lf 65424767508531) (lf 65424767508531)) (node (lf 7315693605) (lf 990889780730806280) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 1098989367538040900) (lf 3522881) (lf 3522881))) (node (node (lf 14698111115) (lf 8855446056262632734764) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 105014501015590) (lf 516143) (lf 516143)) (node (lf 7986896947) (lf 909804095509331980) (lf 7986896947) (lf 7986896947)) (lf 3187075)) (node (node (lf 10773096719422698307588) (lf 131955757547606) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 102157552558725185994768402) (lf 14965850172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615707) (lf 9002956945263654748180) (lf 8389615707) (lf 8389615707)) (lf 9150359758868735950864)))) (node (node (node (node (lf 1335431) (lf 837748699823554576) (lf 1335431) (lf 1335431)) (node (lf 127004935774343) (lf 138546787287104) (lf 127004935774343) (lf 127004935774343)) (node (lf 64327672045589) (lf 115455096930372) (lf 64327672045589) (lf 64327672045589)) (node (lf 68726792364093) (lf 90167201726500) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 95117487743109) (lf 774704902110019612) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 120959097602056) (lf 95119165653132) (lf 95119165653132)) (node (lf 1135030266232520860) (lf 7248609375) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178765) (lf 1098979471933276216) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 1116985074618204200) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 909808494965243924) (lf 66524816023607) (lf 66524816023607)) (node (lf 13282160193960349040680) (lf 7248314376) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277139) (lf 990907373722501202) (lf 3277139) (lf 3277139))) (node (node (lf 990879889489035404) (lf 123151745286190) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6107553867) (lf 909832139498405930) (lf 6107553867) (lf 6107553867)) (node (lf 13724918087124272316500) (lf 990868891083964428) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1080958479508570156))) (node (node (node (lf 4630683653) (lf 702645107840745496) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 1008926169741606996) (lf 57727112241161) (lf 57727112241161)) (node (lf 2040033) (lf 111057050353734) (lf 2040033) (lf 2040033)) (node (lf 1007727) (lf 765703200816054310) (lf 1007727) (lf 1007727))) (node (node (lf 9731956875) (lf 1008892084880932892) (lf 9731956875) (lf 9731956875)) (node (lf 7583686673) (lf 1004392886252634124) (lf 7583686673) (lf 7583686673)) (node (lf 1585337444088922144) (lf 828743699054886920) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3227941) (lf 9002956965054864048184) (lf 3227941) (lf 3227941))) (node (node (lf 13745439023113) (lf 94562295332908) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116994424628641944) (lf 1004400584444756004) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8389501035) (lf 666609715228344332) (lf 8389501035) (lf 8389501035)) (lf 3473761)) (node (node (lf 1826967) (lf 12214337590) (lf 1826967) (lf 1826967)) (node (lf 7315480589) (lf 1004413779524010034) (lf 7315480589) (lf 7315480589)) (node (lf 7986667575) (lf 828743699994705940) (lf 7986667575) (lf 7986667575)) (lf 131952334995520))) (node (node (node (lf 22541666230281) (lf 927825091356901400) (lf 22541666230281) (lf 22541666230281)) (node (lf 12349415590) (lf 14965850175) (lf 12349415590) (lf 12349415590)) (node (lf 8191345281055680184474) (lf 1004418179181199434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 909818389160558630) (lf 2023615) (lf 2023615))) (node (node (lf 1812111379) (lf 8855211866882985787432) (lf 1812111379) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 76972189859852) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990891) (lf 91263491948552) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 115455700910140) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 9150404810258172526636) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 990882084351082532) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129856946281) (lf 7453250294686092181516) (lf 62129856946281) (lf 62129856946281)) (lf 3285391)) (node (node (lf 15100813469) (lf 16107044928) (lf 15100813469) (lf 15100813469)) (node (lf 1974479) (lf 945860937456959544) (lf 1974479) (lf 1974479)) (node (lf 13872496543863466164280) (lf 990873288056537108) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 6715371526736136437776))) (node (node (node (lf 13624254603) (lf 1080947480969347096) (lf 13624254603) (lf 13624254603)) (node (lf 4094009387) (lf 105015708942344) (lf 4094009387) (lf 4094009387)) (node (lf 68725987057749) (lf 115455701016658) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050865) (lf 93465736970282) (lf 17249050865) (lf 17249050865))) (node (node (lf 46730922074131) (lf 138549740404776) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 1098983321835044876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443547813) (lf 909828284765110280) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 120953259130948) (lf 3227973) (lf 3227973))) (node (node (lf 33537319477269) (lf 12482723886) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362575905) (lf 122606687141926) (lf 4362575905) (lf 4362575905)) (node (lf 16577896691) (lf 909804095509397516) (lf 16577896691) (lf 16577896691)) (lf 3359103)) (node (node (lf 10773348923200854310916) (lf 138554572243056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 133605361377491) (lf 120959097602108) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 81371109064724) (lf 16980599027) (lf 16980599027)) (lf 1008885487811018768))))) (node (node (node (node (node (lf 155655) (lf 102264245534736) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 1116992771199598646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1089988771729391762) (lf 7248535612) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 747687705076613156) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624500363) (lf 92369446043676) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 12818350088) (lf 59927477723179) (lf 59927477723179)) (node (lf 8389369941) (lf 1098993765584724050) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 97863514751026) (lf 3187075) (lf 3187075))) (node (node (lf 10182981044251920580612) (lf 9150404808059149271080) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 860280997248581652) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047274567) (lf 4563894280) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 134148204101700) (lf 3211591) (lf 3211591))) (node (node (lf 121506572230805) (lf 15033172014) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 122606687420454) (lf 614467) (lf 614467)) (node (lf 16577880243) (lf 1098955282677530636) (lf 16577880243) (lf 16577880243)) (lf 774708755769425936))) (node (node (node (lf 1597587) (lf 1134986279256588304) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 1135026961187029056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 65426781003847) (lf 6979878975) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245789) (lf 90167201792036) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 774698310208405636) (lf 1008892084880785436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049777679) (lf 12818677768) (lf 61026049777679) (lf 61026049777679)) (node (lf 778327) (lf 134148204101727) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 101162049634360) (lf 3293461) (lf 3293461))) (node (node (lf 5838921751) (lf 1080956277062533160) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 1004423673115541524) (lf 66524816023593) (lf 66524816023593)) (node (lf 7449976939) (lf 1098989367538040840) (lf 7449976939) (lf 7449976939)) (node (lf 3424599) (lf 120953527664732) (lf 3424599) (lf 3424599))) (node (node (lf 1319067) (lf 123151745450030) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 105014769844266) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135043461982863588) (lf 738671706776043540) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 524323))) (node (node (node (lf 90169886736517) (lf 92369177608216) (lf 90169886736517) (lf 90169886736517)) (node (lf 57728185999397) (lf 8265123247394833252438) (lf 57728185999397) (lf 57728185999397)) (node (lf 51133398278219) (lf 120959097602118) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 828753595465138214) (lf 2105595) (lf 2105595))) (node (node (lf 927820697673220230) (lf 1134992876326518812) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583834157) (lf 860285394758287372) (lf 7583834157) (lf 7583834157)) (node (lf 942181) (lf 81370839941128) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 1098979471933636664) (lf 3211559) (lf 3211559))) (node (node (lf 10330428896601853558792) (lf 1135001672419229740) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624059232307) (lf 105014366863396) (lf 67624059232307) (lf 67624059232307)) (node (lf 7584211023) (lf 666609717912698892) (lf 7584211023) (lf 7584211023)) (lf 3195235)) (node (node (lf 2214830097) (lf 138550679928886) (lf 2214830097) (lf 2214830097)) (node (lf 1495254456089526284) (lf 105015306715186) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577880279) (lf 828743702544842772) (lf 16577880279) (lf 16577880279)) (lf 684626312492679184))) (node (node (node (lf 9740061028098951421958) (lf 10201071640) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 105013292728328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332555817045) (lf 111057654505546) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105473) (lf 990883184466690086) (lf 2105473) (lf 2105473))) (node (node (lf 10403094675) (lf 92364614254632) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 945860934504169484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929278100447367282850) (lf 91266444738568) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 134148204068924) (lf 3391803) (lf 3391803))) (node (node (lf 10537361555) (lf 963864884029325356) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 90167202013220) (lf 68723570745373) (lf 68723570745373)) (node (lf 13577380161132323242088) (lf 828739301813977100) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309941)) (node (node (lf 352291) (lf 119860592590926) (lf 352291) (lf 352291)) (node (lf 1974417) (lf 122607895412792) (lf 1974417) (lf 1974417)) (node (lf 16712130745) (lf 1098959680724058132) (lf 16712130745) (lf 16712130745)) (lf 9150341744470226436112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117657408552976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1116994970222854202) (lf 30239724199943) (lf 30239724199943)) (node (lf 64327672045651) (lf 12818366532) (lf 64327672045651) (lf 64327672045651)) (node (lf 2072701) (lf 828752495953510436) (lf 2072701) (lf 2072701))) (node (node (lf 1140957189) (lf 756690504942682140) (lf 1140957189) (lf 1140957189)) (node (lf 7315234853) (lf 6375915528) (lf 7315234853) (lf 7315234853)) (node (lf 105181121531399715726983196) (lf 120959097733212) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3293443) (lf 97863783481394) (lf 3293443) (lf 3293443))) (node (node (lf 86321931657349) (lf 9297996775047603634216) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 105013293121556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040911015) (lf 6979813384) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 7248609350) (lf 3162443) (lf 3162443))) (node (node (lf 121506840682637) (lf 100059853537326) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 860285396771553322) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224480056519836713138) (lf 8117477196528920117260) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080953530431176720))) (node (node (node (lf 1409359877) (lf 8855401004873196158992) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1135039055815114816) (lf 22542605918217) (lf 22542605918217)) (node (lf 16577650899) (lf 12818677828) (lf 16577650899) (lf 16577650899)) (node (lf 1153060609606975708) (lf 909817291930681380) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1171471) (lf 10469507100) (lf 1171471) (lf 1171471)) (node (lf 3154485265) (lf 134148203995144) (lf 3154485265) (lf 3154485265)) (node (lf 1827031) (lf 76970377445384) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 990893079265853496) (lf 3490073) (lf 3490073))) (node (node (lf 14429659287) (lf 8855401018067335692328) (lf 14429659287) (lf 14429659287)) (node (lf 101717107875993) (lf 81371108990996) (lf 101717107875993) (lf 101717107875993)) (node (lf 16040943819) (lf 120953527566344) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 1826977) (lf 1080983764853276718) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 860288695843356722) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554908754148) (lf 9002749779680795328532) (lf 138554908754148) (lf 138554908754148)) (lf 14630469667))) (node (node (node (lf 4764803079) (lf 774702701878804504) (lf 4764803079) (lf 4764803079)) (node (lf 7046766601) (lf 9298239996915272777818) (lf 7046766601) (lf 7046766601)) (node (lf 104576584825608357357961242) (lf 6980100166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 828753598149492774) (lf 2105535) (lf 2105535))) (node (node (lf 2214731785) (lf 8855446047466539712540) (lf 2214731785) (lf 2214731785)) (node (lf 7583637521) (lf 1004403881369075724) (lf 7583637521) (lf 7583637521)) (node (lf 1925349) (lf 828752495148040200) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 6979878972) (lf 3309867) (lf 3309867))) (node (node (lf 10268893333) (lf 113261241024556) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078634) (lf 122606552924196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16175194347) (lf 7453223273088327909388) (lf 16175194347) (lf 16175194347)) (lf 3211625)) (node (node (lf 4362346521) (lf 131953878499386) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339945998) (lf 105015708975160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577650871) (lf 909808493555843092) (lf 16577650871) (lf 16577650871)) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 131951596797976) (lf 2885804043) (lf 2885804043)) (node (lf 837764100167843978) (lf 90166329114632) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6241869909) (lf 122609103372362) (lf 6241869909) (lf 6241869909)) (node (lf 8658034801) (lf 7453313361573549899818) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161207443) (lf 1116985074618056744) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 1004423672578670604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047258149) (lf 990885382684229640) (lf 7047258149) (lf 7047258149)) (node (lf 3277117) (lf 990902974870536260) (lf 3277117) (lf 3277117))) (node (node (lf 12550627475) (lf 8265105209906579554348) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 1099000915631702052) (lf 532543) (lf 532543)) (node (lf 8255348851) (lf 828739304498331660) (lf 8255348851) (lf 8255348851)) (lf 3449251)) (node (node (lf 1400995) (lf 16912449620) (lf 1400995) (lf 1400995)) (node (lf 63227757764691) (lf 6375899196) (lf 63227757764691) (lf 63227757764691)) (node (lf 17249018041) (lf 9002920916466635718676) (lf 17249018041) (lf 17249018041)) (lf 774698306382430224)))) (node (node (node (node (lf 1335429) (lf 136349106503696) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1135020364117164096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158293) (lf 111057050353732) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366109) (lf 828752498637864996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 95117487743115) (lf 9297915703657241051164) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611226276) (lf 115461539381256) (lf 11611226276) (lf 11611226276)) (node (lf 138553499295962) (lf 1098999263142862940) (lf 138553499295962) (lf 138553499295962)) (node (lf 3260681) (lf 990893079265771576) (lf 3260681) (lf 3260681))) (node (node (lf 83572884127876) (lf 981877083783823400) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515577) (lf 81370236370964) (lf 1515577) (lf 1515577)) (node (lf 66527500754985) (lf 115454224400392) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457359) (lf 111057923014730) (lf 3457359) (lf 3457359))) (node (node (lf 990879889489084564) (lf 1080966172666970158) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504384708614) (lf 105014769516586) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 112434676557187077582389332) (lf 945832894541742092) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 94568939110444))) (node (node (node (lf 2483134469) (lf 9298167898639304491024) (lf 2483134469) (lf 2483134469)) (node (lf 7046766631) (lf 8265105228598277226574) (lf 7046766631) (lf 7046766631)) (node (lf 2040023) (lf 134148203995204) (lf 2040023) (lf 2040023)) (node (lf 1056887) (lf 990882085223497764) (lf 1056887) (lf 1056887))) (node (node (lf 5301723147) (lf 138548935098396) (lf 5301723147) (lf 5301723147)) (node (lf 7583686697) (lf 1004384090159480844) (lf 7583686697) (lf 7583686697)) (node (lf 1585320401457348640) (lf 1098955282677071880) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522847) (lf 909828286778523704) (lf 3522847) (lf 3522847))) (node (node (lf 14429642887) (lf 9298275998224501112872) (lf 14429642887) (lf 14429642887)) (node (lf 101717040758936) (lf 1004393987374891044) (lf 101717040758936) (lf 101717040758936)) (node (lf 15772246187) (lf 134148204101640) (lf 15772246187) (lf 15772246187)) (lf 3375457)) (node (node (lf 1826971) (lf 1117024657037197358) (lf 1826971) (lf 1826971)) (node (lf 5033730061) (lf 122607492431922) (lf 5033730061) (lf 5033730061)) (node (lf 8121147495) (lf 765693304540315668) (lf 8121147495) (lf 8121147495)) (lf 113260637044800))) (node (node (node (lf 91269532598407) (lf 8855211858086892765208) (lf 91269532598407) (lf 91269532598407)) (node (lf 101166412513444) (lf 105012756471820) (lf 101166412513444) (lf 101166412513444)) (node (lf 121510733439131) (lf 134153237332038) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 91266444918822) (lf 2056383) (lf 2056383))) (node (node (lf 87970662170764) (lf 94569274638376) (lf 87970662170764) (lf 87970662170764)) (node (lf 63225878437907) (lf 76972189843468) (lf 63225878437907) (lf 63225878437907)) (node (lf 1990887) (lf 90166933094408) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 990902974870536252) (lf 3162419) (lf 3162419))) (node (node (lf 12416393365) (lf 131952938975276) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026781) (lf 945860936114782244) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911055) (lf 747674510937079820) (lf 16040911055) (lf 16040911055)) (lf 3244397)) (node (node (lf 6510092321) (lf 14362001472) (lf 6510092321) (lf 6510092321)) (node (lf 16040714383) (lf 105015709057080) (lf 16040714383) (lf 16040714383)) (node (lf 70926621024313) (lf 1098959680723976212) (lf 70926621024313) (lf 70926621024313)) (lf 6346436645261274316816))) (node (node (node (lf 9597722763) (lf 9150404799263056248856) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 122606955347976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241869853) (lf 990907373118521426) (lf 6241869853) (lf 6241869853)) (node (lf 8657969217) (lf 93465736609834) (lf 8657969217) (lf 8657969217))) (node (node (lf 7748434236364146507923) (lf 11274977320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 105012756578316) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852564549) (lf 97863783038984) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 990907372917112900) (lf 3547567) (lf 3547567))) (node (node (lf 14698373275) (lf 9298167914032467279916) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 122606687060006) (lf 1564859) (lf 1564859)) (node (lf 8255332435) (lf 76972793757708) (lf 8255332435) (lf 8255332435)) (lf 3219847)) (node (node (lf 10773348923201055662114) (lf 131956428636256) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 102158438002440724053245970) (lf 111063492804668) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 990873288862040084) (lf 8389615675) (lf 8389615675)) (lf 9664053264)))) (node (node (node (node (lf 1597575) (lf 963849490866372624) (lf 1597575) (lf 1597575)) (node (lf 819747502366670982) (lf 981902372551442496) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 64327135043605) (lf 122609640030276) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419804) (lf 909817289648930852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 95118293082253) (lf 8855211860285916020764) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611177100) (lf 120952655151112) (lf 11611177100) (lf 11611177100)) (node (lf 138553499295900) (lf 14966161512) (lf 138553499295900) (lf 138553499295900)) (node (lf 3293453) (lf 101159767932984) (lf 3293453) (lf 3293453))) (node (node (lf 1677910035) (lf 1134999473396121640) (lf 1677910035) (lf 1677910035)) (node (lf 31339772715033) (lf 1004413777510744084) (lf 31339772715033) (lf 31339772715033)) (node (lf 13282196222757368004648) (lf 134148203773960) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375445) (lf 990907373990936658) (lf 3375445) (lf 3375445))) (node (node (lf 270359) (lf 131948912050222) (lf 270359) (lf 270359)) (node (lf 7181295691) (lf 945860936517435434) (lf 7181295691) (lf 7181295691)) (node (lf 13724936101522781798484) (lf 9003001976861882023948) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1597486))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (node (lf 3825541157) (lf 1135026961187029076) (lf 3825541157) (lf 3825541157)) (node (lf 1843353) (lf 122609103093830) (lf 1843353) (lf 1843353)) (node (lf 1007711) (lf 765703203097755686) (lf 1007711) (lf 1007711))) (node (node (lf 9731956871) (lf 1080949679992602652) (lf 9731956871) (lf 9731956871)) (node (lf 4362444841) (lf 860278797688422412) (lf 4362444841) (lf 4362444841)) (node (lf 1843421) (lf 81367887151112) (lf 1843421) (lf 1843421)) (node (lf 3260709) (lf 990893080071340088) (lf 3260709) (lf 3260709))) (node (node (lf 31337759301641) (lf 94563637510188) (lf 31337759301641) (lf 31337759301641)) (node (lf 136351858360472) (lf 828752497765449764) (lf 136351858360472) (lf 136351858360472)) (node (lf 8389533805) (lf 7453151215494289850380) (lf 8389533805) (lf 8389533805)) (lf 3490145)) (node (node (lf 1564815) (lf 12214501430) (lf 1564815) (lf 1564815)) (node (lf 7315628101) (lf 990896933328093234) (lf 7315628101) (lf 7315628101)) (node (lf 16712130803) (lf 7453313349478921994260) (lf 16712130803) (lf 16712130803)) (lf 138549404860480))) (node (node (node (lf 79790579942186610048679940) (lf 1080947480969199640) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12349415588) (lf 134153237332063) (lf 12349415588) (lf 12349415588)) (node (lf 9224371956933029675162) (lf 990902975072010314) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 91266444984358) (lf 1958111) (lf 1958111))) (node (node (lf 3422724115) (lf 11274666024) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 122604942311436) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925315) (lf 91264028819464) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 120953259130940) (lf 3506487) (lf 3506487))) (node (node (lf 1946378251) (lf 94563637657644) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 1004423674189283364) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211053) (lf 765688909446594572) (lf 7584211053) (lf 7584211053)) (lf 3408241)) (node (node (lf 10805780625) (lf 16643981376) (lf 10805780625) (lf 10805780625)) (node (lf 1695889) (lf 1004418177973239864) (lf 1695889) (lf 1695889)) (node (lf 13872528070710259417144) (lf 81370840334356) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 756683906530738192))) (node (node (node (lf 11476787339) (lf 1116976278525181976) (lf 11476787339) (lf 11476787339)) (node (lf 3020251149) (lf 101161445556232) (lf 3020251149) (lf 3020251149)) (node (lf 53332555767837) (lf 115461539594322) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050849) (lf 828760191998033970) (lf 17249050849) (lf 17249050849))) (node (node (lf 46731190542357) (lf 6863008542915004121128) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 1098955282677751820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16376438948) (lf 990893079265738760) (lf 16376438948) (lf 16376438948)) (node (lf 3260741) (lf 120953527566404) (lf 3260741) (lf 3260741))) (node (node (lf 33537050976269) (lf 524334) (lf 33537050976269) (lf 33537050976269)) (node (lf 8657575997) (lf 1004413778718703654) (lf 8657575997) (lf 8657575997)) (node (lf 16846332147) (lf 945832893065232396) (lf 16846332147) (lf 16846332147)) (lf 3383707)) (node (node (lf 95119098552453) (lf 837769590544482358) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410953375891) (lf 120952655151164) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 1098959680724336660) (lf 16980599019) (lf 16980599019)) (lf 1080943082922688528))))))
set_option maxRecDepth 524288 in
private def p24145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c26547458e8a132a35bc74b09951ad63a484ca834b1ad40d246b38d6e0692348c6b30349003e348800e8d1f1a3c00746898d12003a342c685001d0d261b8834886970dc41a5442b894e10aa216c4a708590f4625483d087f30e241fc500d894612e225ac4a3096912de25184b69fdb075c7f64dad86ee36b2718c3771c613f761c68fdc9f6707ac7d94fb583d63ed27dcc52d1f713e861c58fa09f470e2c7d14fa58b1a3e927cac38b1f293e761c58f9c9f0b0e147c24f4b89263d2a7a4c0451e9108260f58208840b07ac10243d989620f62137c1ef04dd09ce0f7827284e307bc13843b187160ec21d5c38b07550ea61c583a88b6307c42d8430f86f20c3a189c37906250c561bc831488070e34201434f86ee0d3a1a6c377069908960f68224844307b4110422783da089a173c1f105cd0bae0f882ea88170e342054405871a101210fc1ed043d10ce257843286230de418842ef83e20bba174c1f105d10bb60f882ec84ef07bc13b43ad87160eb21d7c38b075d10261c6840888c712b4231445f895a117a22ec4ad08b9118625684609fdf0ccc7f74fd9871a3f6213ac1ef04e9402e27e8fa89f1707c47c54f6f86f23dba804c145200f1cec356c76f0d59401601e838ea0070424800cfb1071d3ffe26b85a88e531d0439446dd8ede1b727fec05303853fee0b581929ff3087c1108011099a08227fbc59d1feb0e3c38087669fe7037c43f4ff18d4e1d9a288c5110be10e3e1c1838e9fdf0de42e2812d06213fb6251867909713cee0b98f3a9fd70b041618822880f0e342034fe9899a02b277bc4171ded3f9e20f84171df13f960ba80bd0385113e0b285fb07da113a7f1c1df02b536b6301834e920336b47108da90822388a25ec4a3097921d62a8854f09cd212e39d876d8ede1db2424c8751202212c18e884892030ca4191890090eb0cac190832710e9289650d8a2107da2892790c3b507863652780cdfb1e021054790487f870600f40838fb1071d101e2c68406909b21fc4264fe182d202640c94fdf8cfa18b259acb351912105461c440781ea101a1a8c37706a1281e0d381b102b5241e21c84028da31bc4368487f90fe0c9418d890690ff247418f8a0690ef06bc0de815a909b21dc426831910fd3f7607584089fb712bc25584429fb312b425784029faf1444287866485b707a416d4fd583b2056a7e9c2bd13413f461c680eb080d38c630183509b5b38c46d5840d1b5938c620d84151c613e3e33e8f8e9f9f0e342034fcd8a0e013c28f8fcb80ca3f263a886998e6a1a621a9c37706a53f1e1bb860306a53f160b5819884eb14dc0438274841707ac27e820a9b3b13b428f4d8f83ce01b413449c5938a363c6c083b51b39363e4e28d8f076636127e1c4ed071d3f060f582530622089a6c7c3b9138b364c6c783bf1af921c64388fc1137a0ca44e24fc186360c8c4ef487190e2218c18e88669f7f01140884fbd849e08d46ab4fbb99d208dc69943bb87760edc77f4fb983ce01d413447018e6a1c027dbc4fd0b511a9e39a86a69f6b010c1024fb38086082a7d8c7030d531bc4354475f8ef21dec3af4faf8cda0e0231ac09f013218d402980289ef713c40188f7a9f5b17f433d86649f5701d413346d78eea1b5a7d4c1eb008a08227d3c2b7059a1fe27d2c0f508150bf61b982fc8d2b1a5437d42e380523d3c17183109f4701f41d54fa182da05a41d546d38efe1b4a25dc4a3097606047cfc7390d631dec35845fd8bfe17f427342078a5e1562056c1eb040d02a605480130159088e0f682229f3b01f41d64f9b8a660eb41d480230c0a139a7ccc601092618c27cbc16308a13e5603e83ae9f27124c3194f918de61cfe3a0873e9f1f153c3324f8d895a0ddc30686649f17163407a82ea833b15f427385c10b59066e0cd81a703393e2620f80df02113e1e27781fa9f0b143402883969f0708bc7c0c1f91eff018c7bec6bb0d2b1ddc34a4f7b83c60a4c0fe4f79809e04ec0324f7783c61ae40fd46ab8e461dfc3554f75849207e27b9c6870df11da6121827b03f11bf637e87578ed21d5a7b8c6190b3d1a3634687650b3d3dbe2e7813906213db620b80e102113dae27c81fc9ed3072c0d284b90d661dfc39b46af8d7e1a963ae86a4823704942dc81490bbe1abc3a08770822b046c00a81149ecf01ec0514f65871614dc04383ac9cb33a6c1298e589ec3039c07281c29e9307ac12982049e6b147c362cf610d8918d60c2818b0132070c0728f348c6718cc32386349e6b07b40528029030a062c79a470f83e23d22385c7350e151c163ba870e8d0f1a1c3824f638e0a3d863ba874c8d931dd4364471d8d1a1c723a7c50707291a2e345874e8e0f1a2c38346c78eee1b1a7afc6c70eee1b2a7aec66f0bb53d6e3ba86c49eb31b64366c7690d993d5e0f5820a9eab03ac08c4f538e7a1a863b086a09ea304cc09b80289e9f04d409880289e9b04ac09480289e9718040b6845e8b6303a417545ab8b6213442d54f4981d2160c1754f47835206c40cc4f459e8a3ae41e18ea09e8b0ef41db8ea89e870f0c7654f418c9e19340c3818d0385007e0f6801f09b2089a79fc301067507e60f181f89e7b07b426b82e1044d3cee327864704d60d4a79cc0e90052138c1764f3780a63cd602a81c290030aec16888009e67094c14f4f3180820462797c1d70701) (q (ReplayFast.packedGroup 6 0x156c294874507d215ac2bd84bf1836118420150d58062141c02790d49fa300c4283804f070a3f443bd90d58e061bec34d86c30d16018c0fc82c90a393f460188fd121a71d0484fc507213d3f460188507009e43443438397084a1d0436086bb0d321a2c032851f0276174422184bf191e106c2068b2d1fa231fa868c0310d721d02867c377219b14dc0438276a19707e484fc6bb16d71a2c52fc5610a391d2e1bb836d186a315c52f8b6b194a0e0c01f872917560f0c1da8afd18e201f484f47298a0e013c0f4852b050a07e435c86c10d761a1c3a286990d161d3c1cb857b0af215d4032851d0a3e151c83a866f0e521d2a864c507070a1a1c3a2874f0a5a14ac1e490c7875a31aa862c52b0e89430e3538108a183094c7d450bf89ae0bba819c4ef20661d0285ecf7d00c942ee7be81f8a1732d841298be0a16f09bc5c750b584e22e3a859c37907520eac858c4d50032089a857c019014942b614b80aaa15740640fe43918a0e0e4284cc4531f29425e20f838e97130de44c7832310b5169e2c085a6970b0ddc1bc8b7581ea16341774a7386ee425a4aec37912ca0c6c4ae429186ee19843278b8916ea29cc1488b850ad242642b0895713ba273c04f8357116942665c486610c9e2e142b49098957f277415c898894e72afc5c48661037e193c0d68a7301ae2e142b480cd0ac22052854c58305d1429e1ab89d0a14b0f7c7ce50a386f62722850c4bf093d427e29b8276a13b0de40ab909b8bda0cea84cc56113ba262415c8814915b22bc4568359116d425e03d826ea12b141c0278396a12700ec08386af03f542462838d9ca11f03ac08b508d86ee0de417482e72117134400a8208a11316047ee5087a10e0c6418f8866a10f211c18d88f4a10b13f4104508386e217dc3a350818d0215a22c3c58b0b0d188e2fb8622a0ff00ec0fa5039817640e283ec6490cb215a2216c5b9024a10b21e7c1d501660f3c25e507b9efa07ea83cc1770c1a117a310c66b0c4141de05e80bf00510d260b085f7069141d609285b9085541ce27d838e9f1f3e3c12782411c293e3e6808243199d1b8625e82ff0dc21d0a236c1cb02c611b47c742ff8646048c2dd82fe9e2b04e42194eef8b72176a079c9c507763bbc1e18f1481df03cc07781c2a0e31204241847b118d41be338901f83a2407a836c37702d6070a822c16b06a53cf679e9044a0cb049c832506b82d638c2834c5830b590bf636f82fc842f013410b43cf879e1c5e38b873ca0cf03a41734621a01a3e1c31050658b7a0bf2831c01b0221418617184e6a0bf05c40e1505d8a3e416e34586faa0b3083412e50578cae18c281bc377206d41567c3900ca0a705dc1a85051899e13742d6504f8be60d4a4efc26b13bd41361308352a09713f42d65019a0320e3a4c5c13b1f99205e40b83e71315412639189fb8e6e12f24efc2df0051262e4fd89df0576262a0b3c16702d200a27e8c5811fa1411e1768faea08b0c2c17547158e5a1c52821c16b1f8d410632486510c61205e40b89df0572262a81fc67d0ad140f638983ce8b8f171c332503b873a40e62a583cea06f181c1a885878b0e199281ac0451ead40ce28f90318d161aea817c53504ed40b63058352a057071c8128fc386be3f0a814c6a10e7a12da813c04502b5409624290238cd64032810c10f021a00a280fc4bd200e052280ec1830d621ce425b501b83f640663618702a02f077c7e090158372056a809c5fb073a1142808cf4f0625403e30684629fd7027404b80289fcb127c2304fc382c212140e587390d6202440c14fc183be035a7d7c12d06213eae02080a49f4f09dc14c4f9f825a0c4a7cdc16d08c13e5e0bb860d08c11bce379873f09793e3e0c18f9f20193e2638e86fe9f0f1d7439c4f838e021ad27bbc7470e6d3dae0d2874a9ed313dc7fb47658bea1d9279cc0f50b1a0bb231ac0410c693cbe27b8f76920f0e34483484d9f82088a171c37905c521262518f688977072c25d478580623e0a25cc67109711e0e27c8f708f0307c479c477f857e3faa3bec4ad1fc9113e252844e87770ef41dd477b80663f0a3bcc5ff1f1d1dde424884c8eeb0b3c7d3476f86de3eba3b4c52d1f551d962528f968e9f0e143a7476180763daa3a0c1e31f0d0e2e1c58f9a8e6b00f47c4472f89de1da216cc1e905b107d60f181f484cb079c132426983ce09a2133c1e704cd0e9e1c383a687230e141c84397870a0e5a17fc37305fd085e0f28216842b079410a421383ca084a17dc37305f50aa61ba82a883f7078c0fd41f783c607da0fec1e303f90b760f482dc8def0dbc797438186de0e021fbc38907ed0e4e1c28392872b0e141ca4399870a0e621f9c38907e50fee1c483fa87eb0e241fa4451894a11421e7c4a9079d1ace37b86b28deb1bdc37a46e18dee1b820d2c74103491bc63a0872e801f1bc400746c38de21b0a34dc6f10d351b6e37886da8d1f1cd4347469f8e6a1a7a38bc7610e2d1c9e3b787268ebb1dec3bc472d8ef61cb2390c77b0e411c463bd87108dcf1dec37347478efe1d1a348c77f0d211cae3bf872a8e471dfc39147138efe1c4a372c77f0dc91d6e3ae87648ddf1d7437746e38eba1b8a2a6c7770a991b563bb86d48e8b1dd43a246858eea1a1238cc7750e3119163c086448e971e1432247498f0619123a3c77d0c8915363ad854c8997) (ReplayFast.packedGroup 6 0x80c1298229015a132c0198b1512b62f5c55c804f00c60324053807d17b60ed45f2495b815a080c12984cb162a00cc114826f06f2256c5cd895d00ca01a402480cd044e2b6c2668fb292bb193c32e820b0be2315c2ea895d04fa2fca4adc64f0cba013c5ad806312b6082c2f8495b82760de44d0895d06460ca44ad49a1858a0abc5c489a0962b00cc1018253045201140218ab9162a033455990e115b52c560318069009e050c58a4ab997ae2b2c0278a8c84070de410f80110405132e265820b04de29d40df81ad0086298406b827f15471fac533c93905722532265c64f0cba17c45a6881684070de47f48220815b1a6c3a980ad005600cc01e8ab914ce3d2453e820b169a09346ce40ad8d361d4c381838f040602b411482530b2602b412982290d361d4c26590910ba206ec0d683791545132e0568253037606b41bc84cb0ba22a8e7ab902710e1132e05682290a46158462842038376193c0d683790cba133427e8221044e08a41298203003617c42c9887102b604642658be1078632945518c5097c32b6c57e8aa38baa42422c9cbe517ae141c52f44cb837606b41bc887102b606442658ca50832323a265c3bf0ac232542ea8522815b0de410f8011015909c664d90a3185209c45d281e7189a2a8c027838306f214ac8588be10452087c1108593003213542808bc5076a31941d683af07920e5438384cb0af60efc63d8453191542c66148271174a3134551804f03e60de4349868707860ed45788c65152e300c11090b921be1d3c5e24be1989a2a8c027803300ca018c06490b115e2010c1df83b51916319485a807d17c202940a18191165142c60668aa284e3433c63283b5193509be1bb837904e242c413750a3a14630a42798c9aa16b07b41bc82531ff1428e27484ed185d0a161428b6196c213bc2768b4696c330a427d8b60850b0a14148508791aa0ae446c4ff3897e0fa27e8c55b0a393cbe22984029883421c4784c3b883e3fca536c03f14da07ea5adc04f00c92d3655685d514f92a4e2ea8816951b0334031474f86ee0d0c851474b89ae16ba29dc4dd0b510bbe008801b022d0a161428c0f18522d1c6178507150e09240188a8c850b0a141778573187614ec5a68c510e9609245ad474b98a20ed43a78a930a56433c5cd453b987614ec5b2874b154d29b635d868b21211d2e01f85070ae607a41c1804f0492434486a86870e8a0e3c1ca841908260f241cf8c8f18fe31ac22990b28a7730ec283857303d20e0c1bb83790a7629b40278c410452087c110801909aa09dc59c852b076a1ad45a8870b0e960eb2620c50703d20e0c1da8b51219e2ce42958fd10d6914ee2b9837706f214ec1148249043e08843a7801909aa14ac13b8a7485df0a141778b61178a00fc5c2859318f608a479742ef87060bbc5a68bb918a2078c01f8b850b2631041148571082607ec35c86c10d7e1c043ad877b0b3e2ae429e874485df42d45c2859304520bbc5b28c7f007e3cbe2098729a03207ea177c59304522e14283838306ee0de429d8b570ae2104c394822709aa135c177802101d209dc5818b39007a079c2958f83071d1ca61c1837706f2012400c801b05de29b426e877b04ee1be459c81e72191164e1bb8379043e088400d90be8a7700fc0f18507070607ec79786c10d761c04345838f212214742c9853b0e890a1639482852195438602790d98286019285bc41520312dae01e838f16d61bea85ac37917662ee459d8bc7007e438410f822921c61d02142c37706f2436486d90df16762f1c01f90b709aa438410f822921c607e413c82852169438e114909ea1c342dc26a803f06ee006413b8a79171e092484f828503f142de01f837706f2088411382290032427c0fc8279050a42da86fc37706f20ba417384d721bb006c11350db86ee0de461a90a9176543661bb8379177242a462b50d784ee0a5a865c37706f232848548bc48e531ca46148c3b98762a8a623c07b04ed30ee626804f16c200fc64d837904820a3c0fc86b90d821a1c34c8063019203341da8af118ca01f48678a97044e004414b80a6952f13542808f9d0e970f241ca47298e521d2c5438aa7076a2a4c8678a970a5629d254bc3b515261d3c2bd8379187608a410f82210032135454b83af08a60efc54e4c3b807e2ae4546c28f21951d3e1da803f07062ae40f484cb0d6e1c1c361874f04520a3c0fc474f86f2087c1108049003213545468a93075a0f243a74ab98a0e2a323a5ca6d0e5307a41bb83790e5208a4124821f04422d1c5a68b650092006426a84d70a020e0c13b8b390a560ed45a883ad07921d3c3838ab909951ca63a58729181e2d346288b5b96b60ed461d4b5b807e433c5cd828503f21b0435e86bb0d321d5c34583bf188e15848678b9b0a5606ec1bc865d0a3a148c2a185010ba2183c113804900ca04ec25f8443092e114c21947298e522d1c5b283b516a2141c1c281e9219e2ce42958fd10d6a15ac55cc57b16ae0de41df83c316b62ae4229807d08120ebc00d84d5044d3f468678b390a5600cc283804f070a07a438586990e9e0e5c03283c9084a04ec1df90b316b6114c25f8b57088615ec2e887450e9a4242394c507009e0e140f486570cc206fc1b681b500623f4452d8c2f0e821ca435c86c10d762e5c34386990d16433c1cb80630a3a0f6460a84250192))) (q (ReplayFast.packedGroup 6 0x2ca41da8b1a96670d644a64b1b994a2f9463f8ba70b0217b458d8a7496532ca48678a7518e22f6c26784dd165b17b42d64b2997562e7c5c88ba1173a160484c85ed1637133c2d64b078bda16aa581cb07219e2c6c1da8b2c95fb02b41bb8ab895cf1bd43b94ab986862ae2559c377168601c459d8b4715662ce41a180ad15730a844be46db85ba1b6c35b4ab3a19e2d441da8b6494af3fd42cf46f186f626f229dc4cf0a75046e1bb8379137626f41ab88aa80e301c408d86f08ecf1bfc1c7472f8d0a1a8a378cb8506ee0de4173906705d200841bb84dd04ee2ce45ab8b471606105405682718542260208dc11b170a02b40f2837706f22ae40b1827105ce0ba4010856b09ba09dc3788b89166632145d58383082a14ac556872f19411bc61bb837905ce0ba426e802104ee09c40b18ab9015a195c330864f0de22c1c3168b0d165215a430c82a10ac226e2378c37706f20b9c17484dd004209dc2b580d904e2058c08d8b85015a195c32786f1172e18b43b38bec8de302b432b864f0c5a1bc45fd8b9f0ecf0a8430c898c8de3107c1c180ad03ca195c327862d0de22e4c2958a8318061cbe3bd85091f051bc620f803d06ee18645a689d113c21d9c1ab90c284e3058c6528ab9185e2cb457b841f04e111e614a8a7288a30dec4bf4271870602b41bb837905d2423426e822914ea2a9c64d8ba7009a1dec28482a10df23d6c10a411b823613dc2788c2e82372e242798163194901c603884fb09ea30ba038cab9023609c423c811b15721cbc1388ab3170a2b9c20a80e114ae00fc2b8845103f601c436086bf0d4e1d6c08386f10b3909c61388b8515fa105420f816319092c8600c80a695fb11441014a03802a0084052427186ee0de41748b851642058c599841309ba29d4583803f015a08ac13d827093ff0d7c4ff46f186f20c8c1948a0288f3058c57e407180e207ea228c22b0159058e1bb83792151046e3978c2880e315c420b80e1071202b40f2836d0d721b0435f87190d4e1d6c1fb83f91eda041c2ce859f0b7204942fa847902c6071433485df02361dc402686f1034a1a14038845097130b5486d4b4d882e2c562b88f7095b7098414b4ab986ee0de48334a8d845607ea53ac377188d298602680649317104c5ee472f86ee0de4833872e8e83018c4c582148e5f29845c2837706f21d04590872f082642a4599472f807e0ddc1bc82e705d2008426e8277160e0e3c38186c30e5d1d06530803f015a08c43a086c10e02425c01f80ad04621d045c2837706f242dc8548c8494c32e1460d8389015a142411881e506ee0de4173906705d20084587856b09ba00ec13b8741172e1ae43a2852b185d26861508b9693170af428e497980c625767e4851c90b70abc162899e8e9f2b0c8678ae08d2b141c28e4593857a0b4442d44cb8b023f3a16bc4dd04ed0a4634a838e850b00fc138d01903f109be019838f0d2a018a101c03f0e5102b61488379050a428c13880ad04f2080c137822904a62f4453e8bd721be0e0c283804f175e07a42c98687072e109416b852509aa13743a282270af6006c3a742d797ae29f40278687072e10940f48bd100660e0c1bc895d17ae1a1c1ca83c90d9207a41bb827709960eb45c8874517b601d47dc82d70d09257603580190042089c26b868501c61d3e7e78bdc8b271d342c9452d827621fa265c37704ee2f5c5c883950a5a0f241d68bda843b10e47e7420383da0de47fc84cb015a437c1018a79043a298414a8a750e9e2a0a10ec3c3154d080e05690df04e219840df864f035a080c5dc856918a2158410e80d715b6256e0668814843b0a545cd874f17e5080e86f8271040619843278569178e2ec42b0837b13b9080e2658033214609c411480ad009e141c1008383040607a44ad829512ba087406480630d261a6c4bc87530b5a17446ce495d862e193c1bc865d0be221c409d8fcd0baa302c3a78baa843b07a40198229009e141c86f838312ba17448488fcd0e9a04ec0a18687072a0e5c1e4842512f216bc10e898b00d6008434281171f9e038c590498b8c9e195c3188379003e07b40dd81b5005202940c88f99080603da10ec379003e07b432b86610cc6006400d821d014a3f3c2738f4b216614e24bcc5070d0e0e541e4837909ae15ac26e82270e8a3e7400c839f21922e724aec3170376195c32781ad06f221c42d685ab02b6135c3188227032242ba4adc033037e06b406b895b12f2013c283803307060de44c585d110e216b409d856b00ca1a4c34d86870e8a1d4c1ca839f0a3a0f242b0895c9317013c283803307060de48488fcd0e9a04ec0a1868715660e5408b83c901b2008400d8685044e0e8426a83ad15c125e618b864f06f219742f88afd10e217544c5495b809e141c019837912b6367428e85d10baa156c438813b00ca1a4c343839507920f0c1e083b712ba3fcc64a495d86f216b426b84dd044e0064863495b809e00cc3a886991519132e0568271181e2a1c027825104de132c86f875117661a644ad8ad5005a2a324adc29517da1d3c5cb426f83da0de47fc420386f200440ff821e815b09c4851826f040608a412980ad17a2303c543804f09961d4434c895b005601140328143161d256e5cb8bd10cc2193c32e820b186a17c42ea8c2f0ad2158414089788997303c2838229214614742b08c2e815b) (q (ReplayFast.packedGroup 6 0x184e3098bf49363131426489b0944b141c41484c50992040c2248c571612198c01f8c4518b6104c4d8cff7071e145c80d49af832212624d2c64d0cb617c44cac4ab095e03e443b84429053141c5ec882918a22a440a188770c9a196c7ed85f110d6141c58d8c45082a30b24c9c25f044920a628380f901262b7c6508c2d095a12c41da8fa3187d1ade2f884428d3f3d6c349421183ce09f4108469d80f609ca331c5ed18991126598809308922ada225c4ad096201f41d841038416040c5988449962612b42588fa3076a2c7a105c20b02060dfe0c884ab095a12621bec62d0939040e1058093156e2bd456f8afb16122bac52a83cd0cbe070432684af035e128425684b116762b4c2b480d705361584512882917360df41bf82b915ca26944d689af08961124081444783ce13a4862420b8caa1934318869d01260f3432f86550c9a12ac0db84ad088e198c4d8820b052a15a41a9869f0d6e13f45f090c1149e324c5c58c0917522f2c1508343132611ac4ca4a4f836e19541a98a4f178630045d18b830ac20d0c1508996949f12ac256861d16ee2e541508561135e11ac4d949b195de2bec30e8ad28417011410589b08cc7198c12e869f20161ada331c9b10b5613f42d784d70b0611040228663037a196c08b801b109926c634f86b79952326430e8c0c8d3f1a7c30b861b18111a7e64986191801111e34e8093079a197c32685690d3e111c649856113f91a7e2568a4f1362289a223c69f0ac22bec5eb8b09088d1a7e255846914a1111e637844719051a765938b3101262adc25684b11f460ee458f4093973e024c1e18b1281270f345cf8c710d3e2c242748b9b095612b425883c3173230b460f81e700da0a2429583890d6e1a743aa849709322a2c3078179005a150c5f98092973f0f345cf84ed18652e7e1e68c71166200dc5b48a1d19062e6c5d48ca1011612b425883a90a4a133c6198039193e1be41c78413173e32a264fc1e7193e09e481a4ca18a0e315264fc3890d921d146c7857b0ae20d045e58be119511e1602687848d6f14ac36487450d6e15ec2b88341176e2f8461c403798e200dc34f8c93078230ca34fc3c3078a309201bc65f0c9a15a41e68c7b0d821a7c1468037095612b425883ab093201ac0bc8093190b03241f44c7f81d2044263dc03709de0a3412181f8905312bc256882898e331ec6388c6e98f70ef41e18c1890671424026823d042920a6414883307da20ba638c3b7186531a62778f7498af141c5a74c518a0e2c62626c1571fb530fe2838c3e986b13b4124851e985b141c6094bfb961231e25fbc4ab096209bc28e8bf38192156c1f44be18b062f7607482ec86d713ec1b54bd7895a12c47d14bd18eda1d225e6c58316592f1e028850d07292ee62b88b511ed92eae09d8baa9763212c2ef4bab8ba23f6a587c12503a219ac804900c879b0f346348c9f076a30b257ac6550c9a12ac256862d092d28fe2238617147d1a3634686fe948b12ac0d781b7095a2c3a50ec4af095a12c41d583a90042137420543cd895a12c41e68fa315e926c615d89b09357287452282bb13552e7e14d8b3a973b12ac2568496973712b425880870a6e0ec2214c58305d90f3664f83c318590f2e0248684820710a421383cd07963daa05cc0e12002040a05bc0b701721a125c4c4fd1f652e1625784ad16052d9618a833a96af03a408b4b519fe2167a5a1c5830b5d2cee022820a961312bc2568b089673037c43f8b2982763f6a580c41f082a2c045758b1b8b023f62587c19309312c26075840496070e347d246258cd61892463c8c708d6230a57ec60d02ee0d4a57bc1ed03d6095a563c4a308fa165425c884b0bb52a360778fce94bf093c52f4a7980a20852351c10907f21c643514a758a6e0eba530c13b0885296e0ac815103851d3e24b816d093d1bc624b849f02da118a377c507009e0e5235bc52b0512363a344c3010449085e28482168cef141c28f45798d8e1a222bac30105d50db62e78f1486d700fc0fe42f984d605cc1a6426581c60b7413281fc85b3114c7ee42a58ce60e0457385da85470084053428389f215cc0fd82db04cb1b5c35c417d876a2bda039cab300e62fb401f84fb0de21b04380838f161a107c605841517f6160420d8bfd180a00fc27d86f10d721a1c0be421185421da20bec0ad076a2fdc2298403084a3e145f94073956601c40398ad5158e00fc27d826503fa1ae457b86c902fa0ed43a7420f815a07941bb8211041e1adc342852500d609da132c29315ed01ce559807105062c3c0388bb3015a0ddc0398ab9172d01ce06f803b219e29d460a8c2f0a4a133c26e838709ea1bc435c86c30dae0994307807284cb02b40f285af186a15cc30c86b705b608444c6417d815a0d0c2958a6080e700ec52d84f505261bc435c86bf0d7a1b2436b86ef0eae01cc5cb8a750a4a150c2b08c2880e7037c056836d068614ac132826905ba0da41b582d90a860a9415180730aea15e433b817d05f23daa005c00b05b9298615082648de32a340564283850613ec01f8377139627541aa90aa850713ec01f80ad06f21bc45848415083e106c5e68afd175e2c6c2f6828306760ce40fe813b04521b0453c869914c12bf658484fb007e02b411681fb0d821a6453c804d21b11bc6056837915fa2c0c20a841f08362c6c17986f09637) (ReplayFast.packedGroup 6 0x246198009020e2d2c17d8a251515041e08183a307e2002458d859d0a0a307c0708a8b005e109c5ea814321c21a5c3528106884f040c225825300862b6407c81af036e2fc40c9817f111d0fc6004824f151500d646388c4801313b400486ff07e2109c123844d168a2af4049803502fe0e8c0709002889b09442768103074600f407084a0884f0fc437f800909da113408183a3007a038421384a1871e1c0c3548a8509422992226c6ff00121414276844d01262af457d803f21a5113627683a3007a03841c787030d521b0c0fd844c884f00cc28284ed07460a4487043f18dfe0fc4331844901c20e8c2f6842709da08a4296833e889b2af42508b4487e30fc4213c00909da109c01f844d159e024c1d1838f0e061b0c63d444d884e00fc276866308920e8c3944427801214142768427157a040c1d1803d14ca0e3c38186fb0d361a2c391442781260e8c213844c894305fc084444d85f613b40498035071e1bec345851f0ba22652213c50505f613b4049803507460e3c37d868b0a3e147433787030d361be438c86870dfe03842c884a10bf22964538804f0dde2d6c1cb826f0a8e04f40a084271dde02cc3b587730d661d1c226857707f117e628282fb09da024c01a83a3071e1bec345851f0a3a1c0c34d86f90dfe03842c8859d070a094c3918a530bf219bc25784a1096224844928547084e2f4477745f98e3215dc1fc85f90f2a1d12391c2fb0a3e17445948b5a8dff002428284ed1636164417d8aeb012600d41d1838f0df21c0c37d86870d361a2c37f87af0a3e14743378a9b009e2d6c1cb90751dde1c8c3b547af9636093c54d46ff812600d428284ed07460e3c381869b0dfe094454d46ff806a438454d40098a0a002437f803d07462c6c54d84ed071e1bec34582fb009e093c5fb46ff89da040c2248b090cc6320c5ac8bdf007e091c86940098a0a002437f88770892198c5b48be7048e1eba43bc6ff001221dc1218b6890ef13b401e83a3071e1c0c36181fb16d11ebe27684ab095e2da401f81fb14da1b042e88699088604ec5ad8aaa8dff002428284ed0b3a040c1d1803d071e1c0c34d8043089613f41048229155643845f3444b89fa094c10440098012198c22480e1089518ae338846c8897198c224803d09da0e8c1c787030d5217b425584af14c2041a004c009049a0fc61278a80801313b417d800902060e8c5b540098a0a0024276820307e213b417d838f0e061bec34d868b0a3e17447ed813b16b629c2004c5050746112400483f1806600fc5384009881a13b41c282fb095a112c315868707e21d14004839707da1eba1f8c4af095a0fbc1f889f08c5712ac25686b903f626bc5af444b89da1494294844b21a62d522cec505070a0bec0de865b0b3a024c081844915822cdc58481e309de2e0431586ff0cc62dcc18982470e1e2dc42bd8b7b10ee07ec5c586b913621d1237fcb8d081e2bd45c1462b8b3a11240498ac10dfe2e345848b810caa19342568bd715ea2dfc5c18b8b0c5628fa37fc59d0892040c59b84ef0cc62dcc1238b7b10ee1ca22cec3a3134a2dec276887f0b3a2e341d1850516f621dc276838f0df61a2c0de865b02763f6c2e885ed21222dcc189831f137d16761d18b7b10ee13b41c786ff0eb629745c089a50ae221fc5d5859c94bb2dec25789a5074612ac276887716363f645c6856b1fee21fc2e88a60934b12bc25680e101be2e045818b7090ef00f401f8103166d0e8e1d189a5007613bc28284ab095e21dc54582490ba61b0454886990bda29845ad4877963600ec27784ab095e105454d88770492174c2f686c108861a647bc43a3934a00ec28282fb095e12b42588a5d1872105c60f84051fb20364010856b09ba0ec460c83a3151529764d2803b01f2141417d84af095a12c420f8b35080a3f6406c80210ad613741d88c7515620e8e27781e3070a013c2e986b90d0e1a143a283a30ddd26965698a5d134a2d2c20f8b6e934b03e425784ad134a2ce420f8b35165a2e3259cc4af095a2dec60f8b2d84a610148458fd895cb13441044a5d95a6141458d8c1f16b22e04276803d15ca21de5ef80f9153621dc52e4ae5963613f412982090086320c56fc3c316012b4e2828415082e2d2c5bd8c3909fa2a441298ab70412135c008822295232a442748c32956f13f45964a91951600bc07c887717aa29767ed8251028617447e64a558dde293e38586c08e9300bc870437d83260df235bc64d095612bc32d88770d6d141628284ed182514165278b4f02061d242828c128e93304c1c18a910ef61bec34582fb095612bc3a484430ba2093c6ce4749949e2d3c08187490a59293e54882fb18aa289601884ef14be0a3c3a986c318d126c6292852908962dfa414c0e902311d2607080df0e9231142c68bba8e9312bc25680d901c2102c62246139fa20fa217dc2fb1859174e12481fa85f7141c51282fb0a0b107c20a8c5b1636311217dca25007a131441485070a120bec62d85ed071e1c0c36186f90dae13242808b7d0a0a2ce45dd858305d6205c00d8517044a07ec1298c568a0b0bc41808bbb01be0b6a17dca25007a26c462b85070a1220a42828503098a13247fb85d30a2e2df401e838f0dfe1d6c2cf8ff7062e297425082530c261d2436e82ff17760bec18088f085ff00f41c786f90dae037c16d82ff10fd)))) (q (q (ReplayFast.packedGroup 6 0x3c5612f8259065e3d7a50fcf531e2928564cd8a150972287a7b8c6610cbe3dae03c807703853d9e0088013018d067e1f3819e9ebf3f5c1134f538a1e09727a5c3fd08653d260c280aa9e8b072c6064eef8a5e3e725b8c7eb0341206e77785bb1035213e2fb8f77097906865b8884e83031ce40d086b103013cf607f88f69763010c7b34b698502382a25dc4830975163e0e88d730e761db43298659020e163c7774ae79ae616e45d84aa392720acc4a6496587ce0aaa4afc1d5097924fe4a689390566235a3b7c1c906ca1dbc57389449133135c26e85588f9b22643e647ef92be24fc15c87ee92af0c4418781350445213e5b4895707ce2a8a2c7c3eb0b1d1f0642787c08feb1fd44b24f1b8ce207442518d73172a2ea439b817b0d21226644e82b9113118de33886369e2b089c12e44df89be156276bc1ed03e20c3a425c84b0bb93b2e24a86308aaf0aec44c45558aae15524a0c1d70cf20c7425e89410e75251633485950bb525063b685e10b223bba43bc0410225163e2c8858e8dc3194c325862c871b07c41c6858d09cd18de82c86e08bc316f409386530cb21c9c36e842b20ca0fac16a858e8bbb178431b85dc849b21dc12647f58fea0ae44a247f192821fc225ac66b096939ae06381c28fa3072c3e844b5890212d23f5c3e70fd538de1f584629c5f3f3c231416582ca1c5638a84b89c5703fc4504e238b2a23da70fc32917713696121822b19cd363e335901e9af32534194885094cf093c11a82411c0d1fae5338d790fd60ab43fb4d799012299e53382c5055e25fa429c4931f35213e42782b910a525064b082b9128135d62dd90829ae719c425e47ed8042006c06347e989fa097a160d02901a10afe80484b685570b046b987e9057e0aac3fc47e98fda0acc3f44d7385821f5c3ec82ad0fbd0b066b982c105960ad449e4d73a10e0b1415788e49ad304e418a4625a0aa18926a8c1270855353e45a80ff13d93536335847d201934d635080d08d57076c37f41498d560522654c48506ca1bda650ce250482346a370c1d10dc1327e33a84bc90af214c42782bb10ad31ee83d805e98e3013c634cb870d290c8e2dd83230bbd25b6240896c98af03c40e14c559e8a35bc6b383b51ad12e0e30e86191d852dde15d894096e70a843158f5f0ed12a46286839894f305dc0b7840892c700c44d8804f1efd237626784cd0ab1235609c831290b700fc0fd4811851e09ec73b47f38ca6192c31842c7858e2e0c5b989628eff3d4c068462b8a1a29e2161cf171b420edc781419f858623520a5c03b03f1051e0a5819f028d0b3e3bf82cf11ba2a443f942c9902e204c408862b0f9d0b1e42d82c705920ac43fc4b7196e22dda628cc511a0208dc66d4c51849e08d47264c0980fa029a46cce271aa20edc717477f91b21dfc16382c90fbd0b0e1618c0896fb2df47178e27076638da604cc0912360ab44764c3f999a08dc66b4c2d8bda0cfa362c50910661b1428e4c1393ba2e544fb4c0d8b76297a42dc85b10460ab43ff4c09857e0aac4cf48d991b21dfc3f24bf79bbe1e546ff4bf58b76048c7b54bf38ce2074425e4be79ebe08525ecc43f087a0cea5ddc02f19a52ee60e786f29753402425e4b9f8a1214725cac1d70de52e367b0811096ff2dfc5c5c1b901ad1bde7f68f910ded1bce33c86f30ded2e1e7e4806297072e0c15e82bb0fd92e0e49e82d10fd1102e077840a9703093c7dd4b7f899e13343308b390dfe15625becb7d1c460ee470f4b7d876a0efc71548d9858a0b0448d42cf859e1fb416687d6859f0b3c16888d896f7212c25e49439cd608d469a48d591aa23744b182b3128523565bd82cd057623525bdc8d9056e24f257acaf50ac22dde4ee82ad13112dce3f982b912852dc616382b112fd0b0e16382b1058623925b5c95716d3253415d893896ab35d41da8d72969f2d3c70f83bd1a992d3e1e183b51a9d2cb65968ed0968b01ec053472f8e5e042259cc1a70366035a59bcf071e360edc6d24b3392b22ccc4a54b2d9af20edc76d469f80660134419869f00c52ca60ed819295eb15844ab4aeb87a63e72569c03d083e15cc7b44acf824a407a563c57301be0b72102c04504092b060ed80d68747037c1d14a918596258a3a0c04d0df21c0c37d8f5b0d361a2c3a04a8da0b6297231ac1ed0c6929b620b8bb884cb15ec1324a6196362a32171c4e305c5297e3348ac694bb13a452f4a5989e6427a529c4ed14d928fe02a8f3c8ba713bc2e94a25807607ea4f8c4ed200912e605d903a82cb05948094289894612e2036c28900d9223e09a888e936300c46344217847a085a1a4c35f069126be0e590248ef70e0c3bd476983ce1da23b0c1e30ec11bde33c86f6841703e410549a5895a3d2a2cec59d170d09367c7823f049a335a036c06d0a56099a4cac453075d04667b0811887a3403438b83d0924b008400a80d5031e0292490c6590ca6163c43a48c78a5e0ec2447c219062521de1258f8e8f5f076c05f81c28f2b106420f8df68e53142410a47238b0e0bb237fc4b10182070a331c663077e0ed476b46639d9a0ee476545f9915e275407f88668aef14dc0438493075d15562aa84e68a8f021422d83ae8a5b12b482f44a183b2405c04d80951e9a056a226c1cb0305109e3388eee87e331d45cd8bac874715cc16d41078ce2074482490748013) (q (ReplayFast.packedGroup 6 0x209440d8808904b026405086530c9619643188ff10312063c55f481b83ae1bcc40c8359100d02ee4058af718ae154c40b84b308c22dc42a2899b107220d405d82569017202c197831718ae205c2308b710ca63ff48138295208a202421c86710ca615140eb84bd0e761db44128fdf0b22206c2ed48258ce2075c25e88250e6d409e0ec80990cbe3c5412c812b00a641b48134ffd90160c5c62b84b308c22dc441c8f759a6a07ac41ac1ff106a0afa41cc7d110722022405cb711016026405084610ca60cec7ba81eb04a60a5482287890cb23d3c7c88f39096619647e9c43308853dd640584d986762dc404c84d902d6409a26cc09909b1202e2308c57102e2dc419d880b20b212cc0f0831703fe080405280251ee221d409c83031ee920e641c86f29eeb1f142c7880e901711845b88c57102e154c2a28259017708344208671097a1cdc36987f7101602ec56dcadb055126de32c8faf16e2097c10090690dc1209e0508af701323d34330865f136d200e40188269a6b412478a41a38ce212f4837873d034634d23aec75d0c3d315e4178461102926de4db8fd504ba006c31a4ae798ae00a215fc54f15d6194c32581ff04023f7c31880a510ea01e415f4abf9eea2a46330865f1fe63ff411342bf8b02118c24c418183a212dc0c082be945f311c14b477f8efe4032516c67115cd28865018876936f02648108fd4935b0ca415c8858934703d4204499b902e202419487c490fb0ae4430c31d12f5217e4048817063a201241eca2f057a268a41dc05115210f4633583d0907320641b287ce87030ae40e98381107a0d944304835804a029240ac8150fed20be55f82d1057a25fa40ac81505762022412c805101e206440385bb094e420a401c803057620ea3fdc835104a1fea400c801105d20d641a82bd05722882400c80105a2217a41ac99b05a226b2417d05b1069209640f82bb105d200651482b913651f2e3e58801145a0ae44db480190023f4a3e5c82510711f0e85d80648b271f2c2c987c705761f0a42fc2bd13391f460eb87d08f9721f43e582b910bd416e3fe82bb104120964008824a0b3005c01180a49cb319647ba83111cb221d282ac33b0cb23f447a782e1120d412600890aea07716047db502981760aa2334c6691455315e330865f01da315a765c6530c963b2a80dcec51ada0f0c7534fb39e9e0c52798c0831fa10e0633983809d2b03ac08949a78576269a72cc02705d9136680d829688c339641f3846116e20f7c44c84d911ba3cc47a9825f15ee097410385590a623ecc14d80d301aa3a527d9c6530536027c7d98f5f00360bac1a78ff11419406e14a8ff90602096272cc3e716e20f7c7988f530ab214c472c809f053539661ef83e71e623d4c2ac853104ba2bdc12f84d908c22dc472c88711f660a6a7f4c3b71bc13ece06980d51fd139661ef83e71e623d4c2ac853104ba083412f88dd09b222641f284611f663a642b08e589f672dc457b829b01a6035440b8fe91f663de27f4c09703fe198432f8659111e3d3c7f4884c9f673fc480d8fb30c6e276a7f8c6530c9616b43164fb3a03626f24dac2bb13693cc61f383df09b222642308b710cb20cec79881eb03fe094c7f88fb31716241c14d8fc993be3f247e84f3187ce0f7c5b886610ca6197c3258f30a04f3f4414b50258b060baa26fc4df13b9406e15d89f4a02719c43398a28a01302fc02b4ff98ca60d447e84f8f9f1e27727f8c0d301aa3fc27fbc50714b93e3e7c788169f0300c47c041f580623dfc0fa4ff380aa3d7a506c4df141921060eb81cb03a2210274ac097013a198432f865903d63fc474a8871111e3d3c7f483109d2b3a5474d83b51d213fc60f58097013a198432f86590676094c7d98f4f062a3fa662b8fea9fa314c413b48bd94b226c2453c8a711793e9e00981ff1f4d3f360ed809f01ad3f2601082ec971706a45c54fb3817e04d402b4fa5803a006400882191e9e015a7c8cb6504b9283651788bf06be28327bccf7910cd3e3e1948f7990de0aec42c4f75911e0b8a3c8c8710f223d1644790608f231eac40b83290f212dfe43d81c51179163e338858e920f0cec1298314919f080427f478183de07ac14c476f85360d4413b46df81d21e02230c81716e211841f389070cc2197c1ef88990872192c21f86531e62077c32c809f16fe1b7c46783170c96194c55b862d0edd241e40b864b087e0f7c44c86610ca6197c4838f3184b23f5c2ac8531052d241e0ef8659013e2dfc36f88cf062e192c3298ab70c5a241c4ed4b7f865e04b47d7815b01d23cc2467c15b04ba3d7c00d8f30914f229c46748b593fa0d9445a48a78576229a3c0c78120ed241e4ea88af13c23d144de478189c60baa36fc12b02a2287a230c1df16e219647e081b9017e02f406083e71e2a07ac0ff84d9005211841978faf05be1e040ad44619f8202fc5b883e703be2dfc78a81ff017a07ac06084d9005222640dc8b390ca63d7c12e831702ae064c21f84390b5a327c370849f08c2241c07b82d5102e1b7c3b7c76f057627d45ca8f7493eb22841b2898c8edf27d44f688b513fa16e43b746df93ba26f44ed86df13ad273e1ab897c89bf22d41ab89ce89b3136426f4f158cc2194c32f864b1e293d7e33086530cbe192c7af4c9f8a5e0eb236fd0650dbe1cfc64f81cb115d3dd64fb82bb130d) (ReplayFast.packedGroup 6 0x128c4c1898d0dea25f21c0c37518ae04e400f8b710cb20eec1978faf111e176c170878107010eee1ba82bf027210e440b837518ae0eec215c1d50ce2128c2a986530a8a275c4de89d309c616e4093837301660e6c4af873b0e6e0e74393869113b210ac3e8c15d1c6d0eee1ba881716e2007c3c083bb18ad1e46240900c8777176c2c7846d10e90dd6230881302720eec40b843908c20dd440c474383b20e321bac671094615143a187f9103a207c1ba85f70b721d1c39b84b48e8715140eb836f0ce2128c40788070deb16e442746e583b20e3414d43bb98ae15442a78b71003e1e0409c84610cb20eec1978faf05c211b43c484e6877711844048461102e217c4098819100a075c606880c87030e041dd88748ce719c45bd84268cd304ac1008f148b1f0ae44c1894112f5138e15f83cf13a513664098809101e2504402444d8a5e0f4c1d443bb84020a621c6c6610cbe14c413b8f3100fe070a1c0c2e10f020e047e44027804e0b4441e42c98ca6192c316906b0b063fc209fc59508fa1882079c9c501e60eec1e283c11de504e662b83e30c962dc409f8c57003e194c32c813908da3f7c318829f05363fc42bb81ff0b0641ac7988fd10042045c0c981a9120e0c440bdc87118a904e6230817b089a0afc5b8801f071a113440b82c9039a35cc39b87130ce2128c3c08c570aa6151432c85db139227843a189d312fe420c18184b90b723ce44ec89d702720ff47b785ab10ea241c27f42c986520b22226c38d08c2266c4098819100e20241ac8bb8871b11840bd838d0cd104fe230813f02f7163c3e2413f98ae0f8c2a9867309b2205c15f84e30ce207340bd89ad13a625fc4e480b306ea05840488483109204fc3bf417b839a35cc39e86a10e721ac439b863713a625fc4e480b306ea0584048848302f6113231bc2b9139e2e5226cc67318ae0f8c1c644918c96194c318858320a612621c6cb71003e1e0440b82bf0bb6124426c838d0c6e1b92339cc5707c6118440b867310261f3c403880906ae387a339cc5707c619a640b8b7108c2007c3c088130f12124426c86371009176e3cf82b90f55163e42c82b910cd138e45782b91141136662b85510a9e007c5b88659053e0a6c24881ff040209ac7a2449198ae15442a7801f16e20a7c14d81ff040209ac82a84e688db080414f41819e720db20bdc4a3012203440c0817b027a1a421c6c33b0c6e26f21c0c1ff053d0d262488f9a860f1aa43a942d590260afe4ed82b9130d068e3398668803f007c62b81a307c6276a0d1c01f18ae068c15c83e3130d068e2308c57003e0f8c40940bb84be0c1c12c4027907a0ae44dc402580f60a5a00fcb71004a02ec013825f0ca6196400f402781762dc462b8553004e00940ea85510a9e205c045846104be097415f81ff04020a540d18aeb0ce212f439b87130946194c2a286592092029411380791f5e0d4c1c6897f08c60dd41a482d50b7210e450a42d58e8e420c2fa8a0a834719c415c81a306f622844c6846d09c62bf44c240bb96e2315c2a88027004a2bdc05d8817014202641c0825f04ba080441286590a9e1e4414a8653208a1cdc16484d905aa396226cc671094615143a189e0870307546b940bb96e2315c013802515ee205c259846104be07fc14a88350176075433884bd0ca6029403c835309b2278205dc9ad034500960138c57102e11845b880250a9e154c1c08f9d065e0c5c0ea86710ca612f439d87370eda1c4c2c788531fbe16442ed85bb01761b9615c897a8b1f075433884bd0e6e154c1c081d9065e0c5c25186530a8a163c4f086f50dca0a548228743937a35d44e446f58e2605b405d85bb210605ac4e446e5865e154454882588b1f07642a88653059205ac8228a91052a0962271c8a1205625f21c0c4b31eea0c5c2a9854f034625fc69a81ff052a2bac0ea8671097a1cdc3898653014a01e41a9838109b322bc7e189c8870312cc3298fe50691068e15c88a119522632012cc570a9e2dc4012809901420c5c0138551102e194c32c81a303d6094c1008295067641141c086e11fe2138c2c18fb28703075433884bd0e6e128c2a2865905920b547c8838d06050d2650b84b9144d0c0e4f089c921060db42dc89d685ab1eac7a742c983aa0ae4379897d06b226320d1c4d9004902ee4c78a0109722812012c02718ae205c2308b7103460cec10081ff03d6022c2a9831703aa19c425e873d0d4202ec06587430dea12cc0f085510a9e029441a80251ee2139c08e813906060b244eb858f10cd0b261b782b907023c6c45041a3902e315c2a98027062e12cc23081e116e2198432f8259041a0cec10c83071ee2031c0e185530116075433884bd0e7a1a8405d84b30a8a068c2a786530c960a5c3188c4702ee12620d1c15d0196075433884bd0e6e1b4c0d18adb12fd068e06581d50ce212f43a186f50e6e128c1b782b907021a4409e84bb114102ee0ea80d1034602cc058885c804f02ec4058b710ca61964164825f003f0a54822825d104e009c2719047003d0b2605d880b15ee315c40b84b3011611845b8865910360a5441a86710fa212f439b86e5096620e442f8faf05aa20241bd87cf10320b241a48afd100d0afe12e8c5716e22bdc2598461136e007c15f481b9016097a05dc46116e2202c05d899b15ee315c2a8865304be09741008295208a))) (q (q (ReplayFast.packedGroup 6 0xb459344598a6611641d7499781020f541d5420f8542083a4afc58108a610224a3cee3083e3b32199c5c50665060e0b0835f030524f60c08f6e9277133c26e85ae8e97114c844472188f201ca2e3c4af0b8d1a8e26386a28d670dcc09186b28847403421187210e711b96266874a84731b9411c47c99c4623f238bc42b06d90b6e07182da8c5713cc27684f71e5917ee27687168af31714188427590ea15a2115c4bf01e5083e2bc821482c7058c0388bb3041e1f245cb8c2f06ee19843278c290ad215844cb834317d9058e107895f02c5083e6178377219a305413a8c2f06ee433460a838702c609e4056808b052a01ec0388b4700e62ecc11584f5008207dc35c86c10d861b5c34c862b077230840c880a5150e0324026803100be04ec2fd8c1b0af6083a315c0ad02c60a545a3822b04f230bc27a81f70d723d6c3158c0e84eb0ef456a416386ee30bc0b1827514e62b541de8c1482c730bc5cb87c905022fb41bb893b127a195c32783590686251c5d981630c59083e071820f05b51f264d080ac83a7073c0e987c892c72bac612896316be040c01e83cd05f613b41c1838f0df22b6c4988c9915ce2a846308b9b1746111c6494adb984a12b42588adb00d60eac5774aeb92c62d7c0818c2515d610545a68c9895b730944b18b5f020600f456d838303ca1a140288c4a969b2c6c63c4b27819a224a4b1cc2512c612b42588fa315df3184550c3b51925258e4b18aa095d7107c2098bfb164d258e5778aeb04820334625896307992bae1458c0095b7038406f8ada95cf15cc2b88adb97862e1463c46258cd6189255fc0e1082e15c41fc4a7597ce099a310c4ef049226c48188676890b12140e586208e5b01045ab47258e5a1c9250bc1db013e06620bac175142d299e24f9078947f05dc30683509453320420a8c30944f06a40c94a1782e200a250ac177201d1826302860909cd284e0198a0189ee2802505cf7b17dd281620f81049403104c1c78f8913f71294253857107e50e4625484a70721279e7c489e5894a129c07083f4939f013c1c949c58d8626c216dc57b05b526e600d821905cd26de33a900c936718642788542935b168c2d285549353021c53a42a3802a0a8a4d1cf37044d26466fc8de1076637b24c7c595102d246e2c485850cc923b67b186948aff15fc2be8664905f13f42d745c1895e12b425889e513ce0fb44f145bf8b8216fc273433386663e7a183c307021101a6045807280cf1004231400180d2000403347e589ee1cd42b98b508fb31f6447687e50572246a40ac82f10291f664c782d105761f624c7c8e5057a1f7a357c03b03f61abc08049879dfa104477c49858b02100a41ec83d1e09260e29983a892f7194c323856892bf022c14d4941825a0cfa498c0090799042e27d841501c2424a082c10b00060412483c9ed13aa0b444064893809e1584274824f18d12216442889305762232482c0e101be3a12481c35911151516446891f06be242a271c54509c5239e20f874291ab13c45a648d381da28fa402c53110091c4627d87108bf706442fd41a38ce2068a45dc66f2025174e01885d290a7180442948a58b9e235243ec52f15d51b6e0f486da90bb14bc1d4484f88ee120c51e4843882e35fa420c99113320d5c452483d9e4a10546ff4637907a18dc6d7483d8826107c6d5483989ee00f420f8ff50b4120d615982cd1351209e18e8902904b178439d45458a8a0acc16689b289c7138c48c481f89de013c269481d9232241418e8932903707bc0f582968d3f0a8434f480f9e9a3f8a405ca671b4a30fa402c50f0ab11fe647389130576249a3a1c36b09f600fc80c471789ee38ea11ccdbb1b92104c6e0423181c2105443f422d847208b466b8ccd0476333a116c231048e08b467342318462340211cc71704a208e41228e068e2f1c5c701823d1c291c5e124822f1c991c4627984ed1c711bd627784f509f63c0a118c23119b51bce0198f688d3f08f434f46e58dca107c20a8ebc8dcb3aac20b8ea28cd319a46608cc30826332a334c669083e105469546699a3e105c68b4637882a38ca26cc22f09b117ee0208e948bb738846d484171c51163e0e5901c8a8b28a415b899c89c724c415d88ea89b30134269c0311efe07ea248c1f115cd11b6027804d1aa9118601e841f1ed110ae2c689a2877700ec66041c983920eea1e3c71720710eee4208b7e870303bc2024017802e008c05543759be2104c6ee41c99082073c0e48842860740341e387110e710b26050829e827304e41ac8365117504e64698357142504be0ff825e803f315c1f18c570a9e2dc400f87810272194c32c8303025e0cbc0968faf111e0b247d383751cb200842148fde86eb134c3c084d104023f2414c412f86ea0afc5b88139003e1e0462b82c906ea205c1c083bb0ce2075425185450cb2176c4e489bd085621d41b885bb025e12f439b87470bf63d2c4ec43bb870221f415c87810bb621d42c7812f0c6e1b94450437588c2204c2308809102e118409c885f0592315c00f8b71100e075c3c083750de60d5c14d87430f9d0e062a78201053209dc00c8f1486eb1e24097866909b221d2164c01f18ae2dc4181846d0592194c7ef84910b590c0e09c865906ea0e041dd832f1f5e3ce421c8817057e15140ea84e30ce2128c18189fa89c707541b782b90ce2) (ReplayFast.packedGroup 6 0xbec1c284ad096227c45fd86f90e82149438c868507f201ac1d283b11529248e7be89229257174482e838e924700c4026822f00c924862b084de922b1d043bd48eb80860a547ab84cf0d390fc6066869f076e0fc2474c01120c50dfe3d9837f12c521d627e865b037a0c4c2c182eb002a0974104484f909e00f40198a6a909f2c4c0178a8a903f00f4543481b8ac230ca3dfc5710ae61efc5ac47e1895e12b45de8b0318b91efe5c28b3c8f7b12bc25680d901c2101464447b7824a2ea23d9c7b30f6e0ecc1dc8c328a0b013c28247b78f6e31ba3ddc01116411ee62b88573183e2e145db47b7877e0ee460c47b3895a12c47d187b318660f1456c47b3877e0f0457d45bd8b7a35423d2c2b9059623aa199d06901d21c3c19981168b3f15cc27886190a56167c3b186c90dae002a33bd09504a219da1fbc0e1082a0fda306c4fb007e104c52b427382ee183457e835104e61e8e7c58a148f43250418a41c794e60cea0c1c1c7091a060a38ac71508d11e760bb860d20f2101c1a84273810e14dc1394799875e14cc31843e191d224541f082bb125d0f8648a8495125a075c33c8493125611943cc87e107c2248c80687370e2612e447447998f3224523cdc1d9140e064a062c0c500511e6615c88e885a7025404d85fa84ff028404c850e80db09fc169806c87f303841fc47898c0218b2291c54b2051148603c8f48898b196432585f0889f148c262852087db113c1f642818f120a023cbc789164d18263c4860884eb1e2413a41758f1205d20b3c78902cd16fe3c485be8f271e24808478f8f1226b2248c78909211e363c489de8f171e247d245558f121552250c78909411e1e3c489208ecb1e2483b47258f12408236fc7891fd51b6e3c488748c6b1e2431a466d8f123eb20cec789033917f63c485fc8c471e247a745fb8f123d32287c7891ea100a63c4802889cf1e2427344e5877a0f0c72e44e181be15cc36d44758cda188a234c4750ec90d6e03d8ff8851b139414642e3807e2eca0e9c4fb0bf505c60eb81d280cf05c403342b186e62fd2156c1f10dbd0a3e2c08a60851b1724171427d8912213a13dc249103d098e2878a90802f1e5c1468c1b04f6005c131802309c20abc156878d07c61eec1f083ad0f6e214c23487b884f709ec13e801718420ac43ce427b84f61e92146c1f103de098c6d68bb884f70a34147827b05631e5c15d879a851f09ec158879684f709ec14681f103de098c6d683e70e490a3613d8c21002d09ee147827b05190a3e146879710360abc3cd428d851a07ac0f7878d06aa0a5c3c3428d83e207bc1318dad0f161e5c15c87b284fb09f43cb82b905761e3a13ec7970f1a0af43de427b85721e5a00bc81b002e1e6413e827b16d1005e0f581ef052e1e640f881ef04c636b43df81ef03d60a3c1ad8e0b04f2005c146428f8f2e0ab43c942638f2e306c3d182630f4207bc1478e768f471e8c5dccc1b0f7f1e5c15687b2851f07bc0f58c1b0f421e5c131828f1c151e8e3d181f103de0d340b58c1b04f2005a3d1c7a10f46306a3d0c7bf183609e40f881ef06c60d9c3d08bb90f251efe60d8797055a1efa60dc81b0f312da63cb81eb03da07bc70582a11c0920461dc8d188f6b07ac0f682588f431e6c3df835d0f651c963ce87bd06aa1ed2227c725089d1e5e3d0881b0f2e1e960f7881103d607bc5b48e1c8f4707ac0f7828d1a9609fc705428d84f60a346ad47a190361e5c3d1835506c61e8460d87a49843027c3c04c1b83e207bc6d6480f8f12203a606c5e30bd219923ecc07d1f55122e20d84151d7502e601e80b888ff06ac0d9819688e711cc245847f14991ec61af89e08eff072c24180910efd1dd63ba87d888bb118c22e8601093d1eae4f7836511611e2660687888f3f13dc1c747898f621eac1f387890f3d0fb62de83ec982b1c4c25c4c0f8b8a0c4a606c7ab05761e7a600cab7053d188e3118f871fd92cde59b8f211dea0ef46c3413f8bee075c09f46638cc63b6c76883b31dc10fb61f68d508cef3d8c33b4ba983a22ea25fdc4ed13e2141c7c14289a00e0a225f6cb3916511d763ae873897cf15ec5f34765873a1d9242dc4fb10b50c3e2e2830e97cf038c5e1c34305ba3d647dc4bb982d60d32577c0e10d5d0fee25384a507f50dbe1b9836f06590b060ea82c095d72bbc5754bb389f607e25d1c5f1172f1944316446988d205925bfc27705352dee6cf80cd1a61060e048818296bf105478f478985721e225a8c6810be219648404b4f836206a40cb4b4d8c62194c2b44b479e3a10546fb4b27899a135c13a4af183b241b246ccb4f11b12bbe1b288ac95d7429c456413f86b204fa573c91b08112b6e47582b912312b5664d83c315e1188e1ac8622918711a4241847b1185286e1e183b718d5237e47a88fb0576237a4e1cf6b1cd5267e47a87db0572237a142c4fb050926662c085ae906b353c4374729938621bc18d89dc8e23160420446f58dea1c4471384e91c490a062d185a509cd001614082a10a561ca400282669047355c1508d5e8fff20d44cc82b714351dd63ba87ff056a0acc41147ff8ffe0b2c4cf47df818202f41d647dd8fbe0c743ee4025804a0a7a34ec2950d39002e1a1800b04d1080e27d8202829304940a4842c95430c844de4a87a0020412539c5cf1ad11b56229842a85a71b2c36a82d29343)) (q (ReplayFast.packedGroup 6 0x172e1ba841f1e01171e2e385cb09cd248e23d86f68f8f07443e3491b85021312478c043168921fe20a841f1b3121d60778fce90b734f46a484131a81213e7f48dec909334f46a383b51a7d20ce419841b083a3aaa419cea5083e3b0a40dc4191b8517362e685c909cd14ce29981ae8ffb17942f581ae8fc301fc06347c583b2064a3dfc64f0cc215a23dec14f02aa057a3dcc8a508851c8e66e8e511c8236c43918e5a8f6709e45b847af8b9e110a3bcc4310e6b117424c4723806612ba379c20d015a057c31182f68d7719ec31646b7831e06240af46a98a12394a349d031089d0b9617284e68cdb13bc34a87530d86174a332c2fb09cd197e026850912f1196e0fd82268cab0df4053464d82ce057a31ac0e90051184e11f824b19a1183640687c501fe1f3a2a5c949129a0c7440b43cf8a960f3a2ebc50f0865170613685388b3b135413b42cb856a0b2c4bf45878ffa0acc410457f89f2289211dc23b05d5149679c8f97160505ce0b9816f00510f1e1e389ae86c30d844f0450583564052269c05500a6057a258c4f7200912be20f87351f621e7a256c021022d12ae08c8485830a057a1bac375090a37d420c8dda890b10342078de286eb0dd46fd44498106057a205c5f706be12121fcc3ad075614cc22f41f789ea07da1fbc8f1102e0c7447a4009801230321f8c00917190f3600489c28763002457343a580122bc21cec00914b50e06004838086ff0024391437d80123daa1b7c00912350bee004857e85ef00244d1411980120462145c0090f5d08ee0048586841f002483640ef801203ba105c009206d080e004877883f700247eb41c3801218d20e0c0090cd906de0048f60835f0024332415f8012070a081c0091236102a049c009030a2e3201bc50d0e8900260498103006e00220a4c2472065040e1458a648127024c0818009048a00c418b815f10b61b0434c8149035e04ec5ad8c5a835f193432d81b68293040c0048245040612b425587b312c6125c3078093062e193432d8149083e06bc09d81b78be23f6a0d7c85b0d821a640188b5b188a2c2458c415f895a12ac3d98963092e183c0498103001209140188c390f7213e40fd86bf0eb616642ea83cc829315c430640938012052407c837f079a024c0e08ad882931ecc4b18b1b0206002412284ab035e06dc256814909f612640bc819317ae24b40a187e10d5d052600481031626050c0af4009801229c408181490286082c1e6414980122c1400480f901260dfc55e41038012040c5a5820f0012040c55e8a71029208ec2e885ed01262dbc3df841f0de508ee004810302920f346268b05041604ec11d4103841e05243d9896305ee040c6268a4485ef083c3d9896305ee03e452242f7841e024c532420f841e0a2e545837f14d60bdc0048a71150a0bec360828b06d50bee01f870120e50bde20f841515622c6c54d420f801205241e682fb095612bc107837f109e112411d824908861744819423b96961ecc4b184ab095e12b422184970ba217b4307883916dd083e1e685050292002409d8157109e11241058249217a174a105cb4b09da08c45ac8b1b170a2dbc48a8b3c838313ec282824909a6032427d84ab09620bec12485d30d761a2c30941bd8d761a2c34a414982922f5407c83cd03821ada0a4c00916822a0425584af1616040c221813b17aa05245f5815f879a24c449185d282932c245ef8413040609241e641038ba200c41e682fb049240ca004c94100120f3205ac327027100260a48103041607045ea81af037a0524105815b020607041078b1b183e002411e81030286141401780650d263d6c10b82f3041a02d42748875179502d607083890286002411e8505005e079417d87b30956019434986970d363d6c34286a50dc61d4c10b8833016a04041b7851f05ee0c740af85d7109221ea107c1490206082c54581c1835e06f40ad800905f62c6c25584af007a13b40e08a81153608ec20a892b0885070601e81af037a056c17d84ab095e141411e84430ba236743a886990e0201943bd8143082a2f7a0a4c14916360df408182530b3a07041e684ad041e2a6c20a85c113d226041508a7717360e7454a420f963613b401e82fb095a12c42928415156e137464183a9076a31720a4c37d0452040c129859d03820f34276803d05f6082c0a485050a4a107c3de8b3507e23f645808a1d09ba1a7463a820f1759052611483171562107c0a48ab109da0fe42b98c3b175611820a4c57101c213b401e82fb0a4a0e3c1d2887f08c21be438187190d520fdc7b681c50291083e1c381e500ea083a0e0c37d0cbe094c2ce83cd0c9a07042b4881b13120a844758b9886fb0df432a83b102060f3410581af036e24c40c98ad917e2295c545437d8caa0df20e0ca8b15b20f3432f81c10c9a06bc06b85691036256a32ac6550c9a24ba1d8c6550c9a0ec4497c043210a24ba3f0c0df01c21f841da8c8293bf0a547da43b187622aac1e18a648763277c57d83b1076e31ba1d8c3b106fb082c3d989630caa193425581af036e12b41be43b1895a12c48428ab7002613741d84a57847a05fc44349df82062b7c1e682fb151a1dea4d6c571088d25063268655125f18b43d98b9d12c524b65898b1f076a2cc248ac4f718751d0626b85ac8a4b08dc48a43f9895e12b453d8b0315350e9602881e501c2) (ReplayFast.packedGroup 6 0x118a1e3c9db13c222bc4e983c712fd218e40b89db063a27023f3c81713aa0c744df420b841627e4431440b80fe1ef2190c8c10fcd08ce44487dd06ce207447f88c10b2a102a09cc5fd0c5902d605a824b0466337205ac139016a0c8444b89ff141125960508099123717ec7ea444980fe1122431c20b10c50aae1f1825d05561a041f3907d0ad217c43dc891b06320c3c2c1882f049a267a48dc25d07ce31444cf48e387aa057a3dcc0170a9e154448d46a98a0e1aa23c9cb831d92186c760475d8cd61d748114777947e125a155c2ab04ba1ee43bb45d784ba2592155c25d07ce175c581829b0555175e12e83dd20fa31441f380170ab62c4c02188f1161601f47d18793014a2bf47d085d707f22dd45848b191d02393c74d8e7306860a844714b19877e3a9c58d8cfa96132c2472582a11ce1175e22985d708852c2e5858ec51d52393c6818e730b421b12585cb0b16323a9c58dce471cda13a43624b198b420ed475b8e491cde1b1615086c4962709741ee8c5107ce1ecc3368297055519b637a855b1eca2c043368b0b99f60ed467e466d8cda3a9c7078e9f138b271434a483383223eaa336c3b51d6e3ab43368e10903720cc6dd881b1b9101b6066806c811306e40444b099d4a3afc67f8e4b09da1b12507ca0f160b2c141e083c31d812c166b783bf1ad52c0e62a83dd1ec9260e8228afd13052b9e40b89db065221b253ecb0315ce0efc53e4b039d523b041d98eb896033ac47628d030cda385a470c2b9063a238257dcfcb0a3927164e2875295e3028404c879295cf3a941dc8ea094630df40524a0f9d523a941e28d66941b3a441df8e9a93f309b427348c1923a0ae447746fd89e61bf41c743198632310209cc139118125360fd8a6485a7005c16947dd8fba1f9a193c327129927361f380a890c740b427347ff87923212030c03300c1168627684f31d89166e019803d19790c960db8876863f1684263859a86330c7c433831910c50c7e192831f137918de2e582ec8a33057c07787fe88e7151450686370a322302233c47308fa119a462c9cd06b227e2460c8c1141e0d7c51847ab8f56275216bc2d7053918de2a28a0d0a3204e22edc6370bb509f613e88c495cb05d453548c182722302513c1b1144d2b7e0ba846288bf182422f43058cb20c1256cc3e70599243e38b844286ff0bb444c837e91f300f480145cb81da243a29cc1b7022d0dd62e58375083a14e2427c8f5172a23e2166c2cd11bd2126424884f077a0f0c6ec4ad38a5e0ea2542c94d10a20c9446b43af8a5e0eba4c4ca85093d0b364c482cd056e25fa551c67b0be11e565fb8795154514ce44c82fa8a5f14bc299438b993e0e2a565c453080928960ed8ffa931327741598988908f289442388f50652205a55ec5a5038114c629a85310ff922a62728d528f2b2fdc3ca841b1e51228e7b2829a87170e2c0d748859152228c16688849563327c22c81ae8fff115c20447f98ffe1fe2555c16b010522fe4d48a3f219922a645f8885056622a2451c885056e228a551cf05083a3bf2495c5cd0f2502e620a80b8895f00f425747e5883e1f92486c0451255242e485890c95430a545d848f1852a23c2302c03f20e5019e30280669537005c27341fb841a07ea362c23d0d891e360f8878c95172a2c24388d0952b41c454588c485cb05bc17241a3834619ac5184a9186223b5c3114a8d802e1c943e2492b95ca2f722c7c6f70b1d14e6208892b1df5148e36987130a4640e4130839b0a7124f649e84428f273b5c3c9492993a640e44bf46fd8dfa150a489c9db10da0c6c4e048279252209c4894a7d876a3ad2172c01705ca0d4a487c0f102bd2436056823514f9242e11980ac92072f940b183c3159522e60b7892e912f230419088b88a8b151444b48ff921623fc18e890c8a8b15141b28357121d225e44b890311192a2e244848d148501b6150806c950f18cc542c78909310b9613682e506a11ec63d889c889231984248446993c211a44ec46218c4234322c7c58f11192a065408cb1076a32d2540c3c3076e3492041c08304ed172e78085cb1dee0dd253dc50f00ad188676f8e190c423b52034c06912c51e5e6bc881685032bdc33e87bf20fa1e5c5a882030501171e2e381ae94ef1a043cb493f8f6624fa44dc95911362532538c7b3154529ae04283aa94cb134c1114a61812a026c014496b92da25aa52dc01705010c9e193881691370d9444d46138c263a64706824919f10886106822103f702b40fd496d88f625b232fc4eb0cbd295e6838e910286372a044c1b10112188a45bc8af06c622da522ccff1d7e0924709489189122242512c81706560c9c4334491892200a40778786943b3b3c7738e8315a6374a466c017050218b208cc041023122560188c7a91132254444831d1119119e23388cc9387188c2fd833c8cbf08f432f4937899a3ffa48fcb55077a3d0a484c81711ea23e470f884687ef0fdc40b832715410d9e484891f063a24da1b0c36706c125764ae8000835b06b40dd815a8bbf19bc2ef49a39c562162055c14f0155148649780410a410c16328830492f314442f885c5044d0c1629c85cc81570df4055423b860a08ea4b1c1ad037e035a182c30d060a09724adc1fb05ed25061fc80f2855b01141564931808a3d5439a492f81aa034c0af492d893e3e5a495c41b06e9))))) (q (q (q (ReplayFast.packedGroup 6 0x126434b845d08021e8c3528ab7020205fc4c68d7b1126361244acd191dd6360477e89a11dfd2216605841f1619176e0da85ab091218c42678603010511ce8428ab709fa1d0400884dd0b06088c4d342e98c9e195c316849f110a11ca0e9c1d305d222542ed489f93aa2c0c4f647178e2e3dba448c47b112102ae02080aa8aaf155c44f4a458f660f9c5b545338a662ada4a0c98f12b124c64988940912b2254334498b93162fa24b5cea50916370a315c62b09d213c47824085810a0eb2243c48712d5175e2eb8a448e8313343a045c78b8e10ca078c58301e12cc6747885b1ac12cb63158b271e0a13c47814b2789d213ac783489b9a6608d473442918c9e415a030c06100660a421b0c3611135116e22d8a6a964307ac472485b90b60ef47784b1f802e23924fec25903da239248fc91f165926366c18d451b4624546b0468d89ee1a321e2c3c51b0636841df8d9a878b0f1478183c11e4d0f161e283c31df92216442848309c521ee4c689fd05762782410c6df17151f1e32b862c88e70ddc5fe8473191505c60b887c6859705c443d81cd10410ace16582b294f3010c104487b82e21f1c43d495592aa3b3a4b6ca791941251e4a3824f046e33924aacf051d0e39e42cf8f02902334744088d14929f0efc1da8de8916f347468a83bd195d1fd63d987f48cab02a40c7865486c30d8445b47c783aa1f1a4a5c2a3162505964a7893912aa05944a5448792da121c4bb47ef8f661fba413c0a90082209a336c4550cd9031e03b80c696370e0c1c28ee8963310447514a37837a07e23eac4a3094e12a451b47d38fa612043ea4b138082045a545c02105ca09da4cfcb1313b511de68782351cad00d623b80348fef2a548388a8a85970b2c4cf42b38fb6202415987f696172c2c40b4a7b821a070a53bc98d05722782512c80d139b0ae44c04983997e374c1248da68baf175c696824719a9233616f89cc88d711ac237c47b08de121c5264093836a024a002c237000911de24184768f333d944c1459f850e167a3bcc09f1449136e26d8a768c6b07c431a423b8c9208ea379c01114f516c60d887788b1707b437944ab808212aa049c1a7012511c603e879888cf19ec4664035806a119c238446b88d627aa175c0e90b62162c173408981120c42174c3670bb6092433440f185d60ba40788fc68f2f1ecc3cb430388f60c0a4a9cbdd0b6204b41d249498f660fb64a5895312a225541f689488387083405681c2844b134c1124257841a095a194c329102d171e32485c696270754404485985d60b94174432992fe0ca442c4b0b915e0ca441f4477891a11da4ffc3311ebe09624e6cf3b0051269e4ff83388d1315d426b868889f310744d341d389f2074c71484eb1c49060619d89cd0302110a584c175055522e61bb88b896070aec4c04b018062017a401c0271005251e69682351ccd11de23b8a4c8f471e8c17442e185c2251a57dc163050a2aca575c47d16f52a8611b824f19d5072e0e584bc94f3093c1218cd294ab33140668d428fbb19a406687dc94a306647e28082943300cc01e8cb890ef02640508028869b010443b8c7f01ce0d32461c87714420394073892e9083210415d89d4891314cc2d6427d9186122413e4a0d94aa26c2470c443038e238419d49b5936a2942504c309067527fe2e687a093f327545ca89ea93d3055c5ab49cd865e0cc40e349c18f5603142c48374934f10646e549659bae106c76941c7838e110a4a3c2f911ad0f661ec83e8922f06cc0d581929223096419882f691e739546868ecd1cea1a7c76f48e58eca3f02471c4ad022e188c0748314915b0ddc06247b18c922d92062caeb0f6222b2061c0c301891e863d083388a8f151c471418d831a061c0af44ad802612b2470c86906d9162e2c5904491af188c18a44f983a613e42778f0487db11bc1f648d19a5233d46868cef17ce3482235c9ef08d627a213ec8c304f92196432887306b2219a462c8c513b5162657e842b069e0d342c48a789113251c6e8448988de1224465447191a211c4465487f9432269c520486988562bf479c45c78ca2196432e85c690b70edc1e18f16864f0c9c46b4843841a02b40c7818909a61f2241ec81710d20ca44e94827831619523e4c18f03120f322ebc24504a238d22a2c8f3110e0d5c47a4367907a3f9c6f984131bbd0aae304846280ff0aac22082ab04ba151403f40b592f63f7a03fc7c9141e0aac05a85d704ba209c4218fa909a2133c0a787c9021a07640c3836712f61efc14d82eb0ede01fc0af48438bae0a7c3e4c0b5104e31440c8825d046616ac42187c9102d210e7648eab077e3b0a413c5d7016a0aac00b881d92ca1e6a3eec85b10fe210c6c3466d885e06ba05ac25d055602d42a2c36707ed12d6026850915f502d605a8b7116060a6a1b3d07d1f3d02d615589c1111202d4119c67d169902d61558a0704ba22241f38367154225ec83e83531f3e12d405a8232896b31442a28a0d1d2d0d9e155825d111208b4336907d1f3e08ce1f387dd06ce10fc21c83dd103a209c25a82330642238439b879d11ca245c60a89108cdb273413c8889045a156c1ee8b010cda2c645844889855622244e0c3e71f5601dc03c87bf0f7923fe03b87bc91130aac444843f093e225e33e887d0ad122261f38a03140e10fc21c849f093219f43c486010996) (q (ReplayFast.packedGroup 6 0x160c4a98b56860f18cc0c68f410f8d0b3e4258bf2858f19245cb422186f24274110807e855b38441da8e1682cb01341178164845740fc33087f30aa2097c14f818f0312299403f41ed83360a74528827703b212b20cbc3e3032d06663a084fd0cc9065e1ed843d0cfe0664261849503da0834056822b032e18cc2ed848909fa0a5a12dc991129e37741dc8dd884570f9416341ed887e19fc24a843d07ca07b419d833f06f20964299863283db09743ba41b58702057a0ccc67f03da06647cc9088833306d433f8495134a11c44d281b5098619fc24a8199052241040b483ae836b08ac1568099030a010421e81b5002e130c33f84951d960a44319863120821d0417d86030bfa2f7427e8a9104b6134c4c9425b84b60fdc53e42ad887a08ac00b867f092a18cc31887410bfa0a2627e829e836b12540da85ed0c6506d6261867f092a06d40cc8ecb052218cc318905105f6180c55b8a2e836b19fc24a81b5030a3b2c31982fb180108ae1f2822a84d3258c034422b84d2055c4a5822a84e70394497426984d20f8c1f2825f059d09a659d81ed892a18ca0e8c069138624ba092c3891359041e10680ad03da2af202dc12504d219ac0e884bd0e761c9c216876d020e16e45678a2d0f6e109c52f805b09d61a54070830684d301741958d8e83df1f341f38400828b07441448144839f14ac13441c7961212620beca1b02fa2b82028c50d00a106b61f387da82cb00c43e14103821e04340f7802902ce102a07bcb811135035e23b824f046e3372060c3e5008e110a034c0690662040c06080d70d7618cc24986030f6610dc1f640d780d20cc408180c101ee10f40b281db0bde179c24b827301ae1ecc1698b33123d059608180f703b62ce40cc40f78206076c041804701a606dc58940c1820601a41988083008e027c7e68b39017a03040b288cf0536285c14f8f65008a0ab484781ad01ee09dc24b85ff0d75059621e80688207020c02381148127040c43681cf13b501a60418047095a0bbc1f2806904a6011431a8047038d01a61f280930106011c08a81db095a01a459c8b8b04b21ecc0cc86ff09fe119402383e706763cfc184821b035a0e2c249816487171a0c599838b123d01a60498b8b1672020c023829f1e660a6c0228201022a12b48478b5703b6066445f80f70956125c3d880688957076c59c84bf033112860d783090cb511ce023827b813e0452049c0170106010402380d301aa230c049815f012a188c19d41758f6625845bb897482df33a47348e0904f63982081c1d103ae219a041c3e5148a11cc0b780830bce17bc14b809f04f2035406982590ba20f9c1ef8437100a262431987f70c4203143d58f8d02060dd2041c16f052e011c239809f013a035412c81ed07ce0cec05d8219061224bc36f81751172020c1c68535035e1a0c24c863288e705bc12c8f33148911762b08d2c88031ecc2ab889c874b26d451541818f161b7a0b7c16f0302291431982530192027c14a89c111e60f943fb418182de0604522809f2141060652284bf02de0a5404f8253008e12644c48afd0cf606021c0c43110e90ba63d9804707ce215a028c2a100a229d20b7cb39165205ba0c0c4bf03010b4e29787de837712fc4c4416f948a0f7c1f2829b1eca05bc2f7898901e505be14d81ff1716094c80483e5008e071c19d878d030104e65c3851e808f04e40dd80ad041a011c169810d002e05bc8048a6085a7011c09c81b50f8a027c04580730cae0ddc3278b8902c618b43d98b33110a25420efc09f1489074e1298fb4835b41ac3bb4139808e077c09c816f05a6034c255416f808e2b0459c80bd017e2a3209cc16f008e027c0cf8139008e2bdc12f84a1008a04340d681d3025629820d6c047021a043c0d6852103a72c844fe41ad808e027c58f4139887204e40a88157008e0cbc0b780d3125e0e940b6894882df2fb4023413982ae011c04f8bec81ef005c51f859d055501a600b8e310b3a04e2023c047015a0834220843f148a09e41f380c900d203dc0d6825d12c6022c485816f20160ba20b7c0ad16c22acc57d878511222a7207bc15700d2011c0b186570c9e110421f8631115a16ac5fe8885152901a602380ad041a0ddc1bc844100d2097448583f70a8a2f3a034c43f093e1264023864f088229140ab80f7002e1e242398068825f23643c2810a81ef055c0dd80ad041a402432e86610a2606fc32781b51f8209643da808b0dbe080403880f708022adc09c4119917624d433a893282172a0445b404795b229140ef87b5008e04bc085809701a60464407410b948a011c0978fc1017a405c7aa8b3904be0f7c21f8931148a0f7c4514047948a05443da804702de1b7c80482530dea012449780d3013a025c0ab81df07be08a421c8441087e09e409d80c9215a3d940e9827702ee0e0424c827d16fa3e0468c8d29021633120e9c1df02760f9c06484cf09ba21d42d681d3113d05be0a88047125e034c522809d02ae1ed40ef83df087e006c0b7852d01de2b9424c827d07ce198c26f817f10822d1c2b08b5f132105fe77e85611dfd011e0ab8a450f6a05fc47281ff008d05fe0bf83e7148a10fc1ef815716720a7c14d8f65109203cc24c845d08022adc59b841f113d05fe522843f07be055c59c829f01b20cbc114813b01920a6c7b288b7109203cc48f8001005e) (ReplayFast.packedGroup 6 0x379a0fac1f51bde38041da8de283eb38040fa8daf07ce23c46dc852b03ce01f46ff84e91996093c2ad8de3070600cc1df8dfb1bce1a541b285070e9a1d441e487450d0e1c041d59095071e114c1f78df483eb37fc3d981f519950dc601f84ef0f66090c51b436589da093c47686ee83eb156c0fa8de685e70d64179430594ee2062179c97d0572201a02ac20d015a412402980550d6d0bbe482810085d716041c042a38a1e171a131c2210546098c0ab8b1284c7098c0c5818504423ed400b802704ba134c17588ff0e490bae110894a84c708840544225832218ca110c81505de0884013804100fe29ec14e4221944202640c5818505de0bac013804120fa2a441108a7900fe1334112422185d601041778a21013241f45488263031606140c8802710e209740e180eb044206da131ca210132062c0c282ef05d60104340907d16a215a4548900b04c60972177c1571442062c0c2815720fa25ec00b802700822c4c29c82ef01ca0bcc34081af07ae0f32179c33b067e094c47142eb852a005c013804101d20bcc4bd872d029a054c175837d121a00a4822904885e703a40138041060a0bcc14e430581d23efc179c1c300fd0bae020814d004e054c14a832f05d628c213dc3051f5d070682087f30381088653e83d507f1009e110837917b2009a110c27b004e058c3df822106f2010484782f3087a21c2179c98b113d09ee21f8027804e0644110864f1311046e179811a82eb011c08940278f7e088432b864f0c5e05d464a8bfd04f60dc4013427b82ea09ec0458ab302c613ec1b243718c32323a1b2c0ad09b22a720bac64f0442195c31787bf06ca0dc40ba83a5013e123445343718f7e193c11086570c5e120423d89aa86cb2004240880284f71efc40a84790f7e0884064827b02c6195c327862f06ca21ec30d861d19490d960568b9318061a7c541427b88f2022c03880ad06ee2e845df82a117fa095e1a1897c84431984327856904422cec23988148443095c13d877504ae195c327822084f7095c023827b127d095e84e8257015908f63c98e9d1d2e185c74d4217847a3cd410b436391ae0c5404e8b8a86bb0acc1f388de86ab27dc1f388128667205c4e3831d13c10cb602284fd16ae1104834430f87923e72185c30b13c225641aa89d08617183c599835d06c62722181c04700d20cfa17ac19f05af01a412f42c99e7a221a156c67b150d0a760238155029e28c2148c41f0961092606482790dbe01247c0422b82860dec19640ab82aa02aa0fac4ef049227120dec4ef037a052a0f6c4531351067602383e70e5105be443836511e9024e550894281130ebc01083b080e7005c044809300e6283c62a84930c4e18a42bb844d053a13f44818169835e0024828819c80e705bc049808904f2065c04f809900e641041488a7d02d20f240fa84fd14f207b47538cfb1d3e141c3778f6314b907b611485a1077e3afc67f8eaf0ac207b20fac1f5077e3afc67f85d71c2622f475741f59d4e33ec74f8a0d1c1d01ce0cb809f0112024c04c80a1002e09e424986270c5206240c7807302c63a9c67d81f508864144212850f1d3e1c5c35b8507009e0e5c4ad870d00fe1b0c1f489b107ae06647074073832e024c04f80890926189c0c88073031e06243148099014205bc00b8279076a2f6c75b8cfd03ea110c82884250a1e3ab438b86b70a0e013c1cb895b0e1a01fc36183e913620f5c0cc82ac83eb16942d180090db604ba039c08b10fa3e5426a84cf20a2178c083800900e6097453c416f812602240b78be51d522c1462a84930c4e18a42bb844d053a002417d904a82df022404f8d031d52024c0cb816f0456097c3ba416f9d8a093c04585a104f213f44788a7902de3ac40f6c507009e1a543a686870dde0e5c1e4842507d20a04221416f9ce6093c019855b0aca0fa41e488011d6205c402786ef0e1a1a1c368869b0df2018c1c782bd0ed20c0a0b4c3e904060eb2049c169013e2fb40b4809f1f26065c1638aa303b6024c0b781f51fa63e2c8478fdd20d607b20fac1b91f9905a60b4867d102907b602282d682df065c1638aa308863e4c38b41698c5a180c2ff81690dc205ae2b4881482d3076c04f8b7f012712b47f04089811221c433d8093174504be2aa83e88127022443885a30b4a04bc26a85ff10b241ac33d863108ca0c640cb891305021ca433a84a302d20a6c2bb891f06f605ac04989c912fe26f48068371068e152417a8f7682d72cc42b08e8d1ac60edc744412f811221c418c8281025e05a604f8814825f02244388319050205ac0b484ad025d05ae044887105360c64140827720d605ac387812f96522052044c1970112110c7b7812f0926243a097c089108e065c22188a50436173c4478f6f002e18cc828858309ce13f4097904305921e32097c089032e24f2044c0170cf617142f885a50b46022430185ff0c4e17f40b7821b025e12b45ee900b152202840f6416f8b8a2bc47a38c0e825f066c6238a79052d022633d85c50be2168c2d28f9906f2005c0cb8631035e1b6c2aa885d025e201482180890af210a400d829b013e1f22044c30b0112028404c8a908113005c044829d008a289a097c5c504f22bc4607830f144e0ccc02286f5045a0fa406488d9021604bc0fa816f09ca11b21c5c6c90dd90e2603f87748657005c13f8a268613))) (q (ReplayFast.packedGroup 6 0x354069896d01de005c124408382c602a406482d712da1ecc1f780ff03dd00a67f38d1b007616440b181f30a52063c76782931ef61ae435e86870eae26cc2ad802905ea3f9c0b18b4505a639e42c680831d0d00a600b818f031212fc0b1809f01320fa41e48eed009e2f1c1c983951cbe1094280805514ca101c17b802904523a1c17880d90505018600083b502c6017c0c882730322058c14e811280bf00041da83b91df9014600083b507723bf400083bd076a38946c18163008601446ef819104c609cc0ba405180020ed41de8d831d9e03e403088f11cf20a1c028805f09fa02bc30780b91d0e2f9c4cc8ef8817313f45a140af9d4e23c473c8b8906f602bc1a083431d0e10a40768a031faa01cc4f040af9f720e2c1b44095892610aa02fc001076a0ef46c18ecf1e0a186403080511d4e03e41bd8d1b028612fc433850513c21b8405a83d880a3346c18b88f11cf201d40f38ecf008630ac6138387005e014404a844b210a397c114804d04220a8436786cb0d321a3c363805f01b6037406f82150426032c06781a50a160bf204ac051005e3b3c4788e79050e3c14315861901063a1c78288f10086058c04a815902a228c40bc8a6d10d23be204ac873016a164a041c0df0105014601788f1008602bc0288229046a421472f809500aa05e407f8a030d122552057c02f11e202a40bc8b890129014625f813b1d9e23c473c828700ea03e402181eb0a5201440bc818f1fc2025427e85ed156e41442218581054502567678e79050e3c14315861914da3be42c48f3912aa3a1c07e80838ae62f0a028c8f11cf23b3c02180a520923bb40288e5f04a6112c10f830112aa3a1c17c80ff0686222a030c3b5077a360c7678043070e032468d802f00c20a5404b809f1cf2079c03a8083012a112c8428e5f0452013410882a10d9e1a64347805f01f6228204ac047015e3b3a041cd1b005e034c06a80471d9e010c0f58095010602be09e8ea6810707ac0218163010502567828e7903ce03e4767816306ce3be44aa80e111aa172c3b183cb0051020e25f81bb093217bc22b81d080c30ba45c48d1b01f2058c0a18ea701063ed2000c00110b63642007c4c10c52127a000c00102763bc41df8f1308e637ac01e806102f23b6404a8e2d05260dac36086a7140a04140808f19082a0364007409582f204ec77884731bd613cc04a8f1909fa10e422080b91e22261442985a6812b05e42398deb09e6107c40f40619de20efc78984bf0002011c00b84731bd613cc63280a91406412413c80611c5a010c47880a51cf601ac03c80770a560e7421c8eb71a463c2c24f84990496180456f80511c5e101c73284d709a209ec113406184f203d409d8231001f3c442c0821c80033bc41df8f1308e637ac2798c6500c202540548a03209209e425f8d23015e000478c849f093218a4313800f1c5a0dac360869904f200f43a180ff02ca39940fd8f0b044608a45ad400f802e010c27e8adf0b023f3c2178275025e06ba000cef1077e3c4c0308095015e348c054827908e637ac01e84f30706107c76c88e70c3238b402188f1014a39ec03581e70a560e3c37e8f0b0df21c0c02786c90d36003c13380fb057a0adc00040f591ce3c62057c4731bd602a469180f51c5a12fc13c836b0d721b04343870111ce3c640f081410bda02bc75b4141897e31946918443084a0fe43028f0b1462050402783a51ecd03d64788e7b015e3adc3e7883f01ea017444340f584a6399415088a0815f050c41f40959de20efc7898ed9031e05e403084731bd600f427984bf012a3c6469180f5082a05047888581058238b4149836b0d721b0434386a7015e110c7e785ed01b23adc0a18100815f3c4c69181b9084a3c2c02780ae85833b642c08ab71d6e04f60a1837b10cd03d66328f131a4612fc0bc82c101ea1adc218813c8583110c2f68eb70286207a07ac03d01e904f678880e111f103d621281b91e263c2c027838f0df21a1c057c3931f0a0f244218e64812b3bc41df8f13097e3b640bc806108e637ac01e84f3011631946318c67083e186453687e51e223a2c07a858d081211c442980af1056220c52181cd096e0b0439b813d11f2037434840619de20efc78984731bd600f42798c6501aa034c69187b3028201840bc809f012a026c35b84bf002e3b6428782eb1e32186453687e51e223a2c2c6847085d7215422181430bda3ada0a0cc65083e105478c8f110b020bac28c40619de20efc78984731bd613cc01e838f0df23c4c69184bf070601840a083e713d627b445887ad07be12dc2af80fb13c61cdc05b903c80c3348c0648061009e3c2a239cc6500820644239811304e7039c1398a0288e706440208c65053911c60c783810d6d0b4e053865500ee0e0200ec019003902ae01380aa837f06fc169446d804e209a165c4ed164d05c616584b302e110b602987e0884f0e1c58d40a38082028c0c580270909102e488825e880327fc12f423b8cb208ea170c01705c1082e00b820a803b007437943f9886a16c21fbc02711850fbe42280470fad0fb65e885d8866f011c034833682df05bc47e43d784b20cfa1e6d09908a613744cb8409124a03ba0facde31c020efc6fd84bf1996379c6ff8e011bc607d41d8c0330ac2224c3ff836487570f241f443a587920e4a0facccb1c0207d46a48dff1342) (q (ReplayFast.packedGroup 6 0x36c20f8cc681db035c003880b04523ef412782350086421404980db083e36d206bc0d7049e08d472f40d79a3608dc66f4007800e035a041c0d7101608a411b8cab1976081411089df01ee0f9c023809f0ac20d3426f4007800e1ecc405822901da08dc655804313be29e407b908519b2133c2b083b5077e024c29589b319c2251c30c808300fa265467140ed800e202c1148ce71966277c1388cf0800f009c40582291f7a093c11a80431cae39a4104908513be133c26880931c7e167c7228007077e3e747ca894707aa2bf431b892505d9037e2c185a901bb1b6c84040af8f1a086405740db804e0104131804701a6045c08a818b036d02e66e580b9197d03665cf874d000b1b247ad80048197005c27382770c0e2a2a05cc0cb1b4e375427980b91ba60f0c2b08d3b077e23c46e88db701b21b146d8805504a6033a06cc0b901b209741c440d9804e005c05c80cb1b4e37541e18d3b077e37441da8dcf008601f40528189031e015406780d90436188c2c583d50f9103666ea8dd301720efc6e883c31a7601541da8dcf0ac2089c6e684d5061e0d92067ca79099a088a065c7b31ba607cc4c18dd5136229646e640b9819232fc6e58dd3006637544498dcc816f27d41f382bb116902be136826b125502b6284821680e3009c034825c809b113c3a986c305c626c440840278cc2193c2b48815017201c4330864f016e009c2b480ad046e058c1bb83790192011c04f833b0ba201345538921150501c6330864f0ad20682013c0270cc2193c0b540278172022c0388027016e0f9c02380cf013e02bc06540cf815a083412e893e81970de45e78c050ac21ca205cc377017243340be81628173058c05c8ac307862e9a05cc0ad05421ecc14d8938816f058c56a8c03015a0ddc045802700e22e9455c8bc4815f02b40578b8f02362e42013c08b004e1c82057c0ad05420ddc2288257175d026e438804710bd0136026803309da142409c40838eb21d6c3aa84eb0ae2049428b8596801b189c31481fa801718642788573050e0d0c2958ac700161b643aa87630d9a150c2cc81cf0a2a0034270404b89e215cc01780830522118430a86110df2012c37d406f9a3e0f0c65b8669155a0ed41e68d26809712bc48a81c50dae2b1c0b083a30ae6037c0f4841f007a0e0c057834b0a561d14025809b0a060ac2025c04b00de1a12057c5bb06e6048c06f81e9007a0e0c37486eb0dce1b743b681a50c8a0bfc19180b70a06157429382a70a99026e3598773064502266898d07095e33ca041c68d0f3d01d6229844d0111002e36486d70ae6002a01bc385006d018e6648cf71a6e12bc68e40618e7e072a02fc301204900ae0748829022e2f743cc80c312a5000600083b5077a003c6c140298bd61a0a007c05103e600041da8163000e01046ef800f0f6600a4023809d01360b5c4b681ef108a03fc46d4029800e00ac02884f500020ed402f80411bbe1ecc0fe86bd0eae1afc3ad86b90dae1a1c0078f051a3600442948ecf11aa26cc77c855b097e0fa41e48eed009e2f1c1c983951cbe10942808407044e3a1c17883a2801f00041da805100be001c01580411bbe346c0f981e3001e011c04e896d0f6607dc42880830d71003e0288001076a003c1498ece801f00041da805100be001c00a802b0082377c68d8013002213d40f1852903fa1ae436086bd0dae1c14353875700523a1c06f8061010604040bc800f1cf201d4057400f89ea07f436086a71d0e1af43ab86b90dae07cc0078062810716440a18ea7097e17b405c8817059e27aa007cecf1d0e0d141a3896d01be164468d8c2b184e020c30680cf0196003c77c82db01b6036417740db8b2230ac0a186b31d4e1dcc2f685dd102d003e007896d1a36058c388845501b6050c1648ea704b23f4425040db820203661ab8866810704ec080854506be0d5c12f832f066a150c4de8317102e157c2b185bb07d9018e0b182651df23f4438884cb001e19b2030ce8706820b742bd8ef9147e1c42014c0070056014427a8001076a00540208ddf03fa1afc3718d1b0b0640941788ecf00523a9c122822a805300041da800700a2005468d81f30aea397c117825906b9001e3d9800700a213d400083b51a3600c40fe86bd0eae1b0434c86b90e0a017c25f80291a3600c40f980c912da018c0278eec805302940358082800f014427a8001076a346c01881fd0052017c1dc81911bbe3c1468d80310d821a9c030817904821b0434c86b900623c146158c2703c612fc05c86af15de001c06d80dd08422c0438f80cf01961a4205cc687070e04ec0a180fd1d4e17b422184251dda013c34283a1072501860bc8109020a038406f81431df23a1c7538095160d00a600083b51856309c02f80510a5201846ef8d1b005202e40bc8ecf05263dec30c86c10d7e1af4353875b0eae04143c1831f1366050c2b7856d0cde157c3a3876b0bbd02e600083b500a216440b181f301720bd405440b980020ed4028805f00c2377c014859102c607cc05c82d712da23da05cc001076a01846ef805104f2017c3b086b9014a01ac35e87570e0a13d4057c4bf010714a424f84990c1e11142a183a70ab60eaa014c59109ea07cc2948fe7097e00a424f84990c1e111404182790ec21ae435e87050eae150c2ad80af07d202941e4806b074d02be68d816303e6) (ReplayFast.packedGroup 6 0x38c1fd411b803a129c2e885ed0cee2b3201ccaf300722bb456e8ad7083601aa01ccad70072105457480ef897e00742c08af9076a2b8c4af84531e5e008424b842f0c52074201cc03914c501ae13d89f080732b7456b826b0d0e1be44f88af2804702940a6815302c5007601c825700460074120806b01de2b5c6188c23083a103c5888c1d04c62d2408d86b91415046e343811b0772305a08dc0eb008230243ec81c318220a1c5bc40ef80d6090400e80230072095c20c827119222bb41318b5d01de1ae4343826b189103be7bd8bfe80d70074011806b02c203bc131811b03da0efc10a83b318d908560208257094a128c60487d904f205e4603861b091e09cc1b541ed804601ac0b0801d01de098c08d804119220ed462f8c0904f21d0a077c02300d6090412b828301dd046e5ae83bf16cd03be0778b2480d70074011803904ae12942518ad71862308c30b83b9182e01f408d86b90e62123c0bc87d9014a02a4588804304f201aa08dc687048209ac60840ef877e2cba00ec02303da008c12780ef00722b5c3d98b1101a6035408d8c3104ae308c30b8047094e005c10a81851f9a29843198175003a25c2077c0470072095c253828b051e1064209827115da31dc02080d501a6005c74a80ef030a3f3453086330f662ffc0ba801d0c3225c2147c03304ae0efc624826b1ee61e7a145cb2f00722be43d982571922106402080d301aa011c25284a70516320474a81851f9a04144b483fd12cd0a2e5098256849f008c12b8241050609041278143008e0f9c6188c2b0ac221ba127c24107ce008c12b828b1862308c5e9841d00d230ac2b0824f124d0a2e12b82838506314c1df8c48850709ac7b982908483008c0f6c12f1511058601c8af9077e2bb2097ca9f077e2aa2011c25703da30c40b0802317de186400b8217162212fc25484a5094e128c3d9812f013e0264050824114762934524850f1486079c20b80c307fe3072120c4a50946124c4188a23016a0b44525412f894a128c4b9849312ed008e0f68161042e2c4425f8257186213c4252802300862a245a4849f0c1e04bc35c86bd0e321d5c55f8c1d045e305c29487b30a861584615412f84ae09042bf406b8ec22d22011c4bf0932127c300860f03da058412b8c3109e212a42528283182e14a4145806b0032008c03b83a715be1c143aa812f015209e42a1855b0dc20f62097c4a709460354097809708621ecc4b7428b897e12640f68161042e2c4412b84a3014a0354069828b082e307422b810507fa0f7c3ea428b87ce21fa141c1ed02c2085c58884bf04ae12a4251807d045e029460e83df082e28ca0f6c16103da085e0208191042e0fda0f6c16104ae0a2c500828f04ae0a2c50084bf050607b41178b2283db107c14881ed05461be2141c25705160a7420f828285471a1c1358a98853b2cbc1da8b1c8507095c141800f19390a3e25f8257162e310c629841f03da0ed461e428b806600f4534416180722b5c0b08ab5007200f412b841f15ba0a0c57941ed894a128c2298a3c82c300e40b08ae900722b4412b841313f61c643b1803915f213c458a4161807205841458ae282c300e456884a50946114c0f686d505b211345628589159205841a184c114210a2e01c83b515f10a1e25484a7107500e601c8c31182230ac4d08a8880730a2c1438257076e00e41e18c6d18a60a0c20f8419165e32440758453097e2b2c4cb8497093210c4183428b87863272143c257007228041e18c8085071e7c13dcf73072109ce3618732848f091c537825116c5091e1238245154909c620c841f1649099e3d28919056a267212bcca704ce2db41388aff186e0ed412b8c7284e30f0c61b426b8952129c4e74267986e2abc27a826718b107e63d9824103f1099e3d9803f0952129c120804f03f2293c1c942658ac20dc212bcaaf077e325c02184f300fa095c05280c918b200cc4498ca284af00cc0c881f5045e321c20a89e50e3a1d9a101c0430405092e18c8579108d014602882c284930064081423b93aa272c1ac89ee846f194c43e8348826704cc36f4231846221aa11ac45d1a5d08c618d89be836f044c30081b680eb138c56d81ac804f009c03a422f804e0f32115c0270d55088601382d6843b009c18141c1804e070210bc02705390666013819882d3009c0b44069804e01a210ac0270649084e01384a08207009c0814211804e0e02102c02714c9080e0138a30831b009c0c641f7804e151a0f7c027081507a601387c883cf009c35b41e3804e25320e8c027075d073e01385308397009c1bf41c5804e14ba0ddc027156106de0138ad2836b009c11d41af804e24ba0d2c0270f790686013895a82fb009c3fe4175804e134a004c027001105ae01383f082cb009c1ce4163804e0df20b0c02706dd057e01382fa8283009c17b413d804e0a2a09cc027051d03be01380ee825f009c3be4125804e080a091c0271099046e01381b68227009c0d74109804e057a082c02703690406013844904ed03f615f835481f7009c19b40f7804e076432640f5803e40fa076c01505be2a4206bc1fb04b9024e35a870b072d020e02382b2800f020c00380d707863eea041c0d7000e093c11a83c31cd1001e06b880b0452001c07680f5046e020c655841f0086421404940f581da035c003880b045232cc02190850126)))) (q (q (ReplayFast.packedGroup 6 0x98c1008275208a019c026831706620cd42f68253092207740c7814d06ea14942378088809b42041468a1e801f05841f387bb086e41248408553001a005c777865302f2006c34085d1001e23c41318201208a09d40b1804d04ba0c5c19883350bda0b9c3c38139080a3e6c232808987ce05c4596855b02aa02e4391808901fa27e450e8923096e02b441289d682ab05c446284b70e760c1417989d70bc226f209cc23708090136824865311e24114131800d1dde1eec13c80190022005c129815500aa26e4262891b02723e6c21e804c82c7412432988f1208a098c3dd8279003606a40d581dd031e076402b8f9b04a626e426284cb009b29f4331825b10ca11ac0a188d0801f05841f387bb209242042a98eef0a9e09e400d82290ba2156c12c825f052e086402a81c30bda2aac1ad8f8b06ea2df40268285001e3c0a0b0c3e70565055602980c6829b08ec33140238082008c510412f801a02a2093c031077503be3e98483091a20da075c361208a0c2a055c0c50cc5028e0a7815502c6005c05580a300a61c9204ac047179a169427e8f3f07ad01d626181e0809707ec11140038006012a035c25f04b205f4504400d96e20034009c01304be01ac03a87f3207e1dd203ac01700260a7c050800d00e600942fd81e703221412009c00d00e603bc00b801320162072009c00d00e603bc0358017002619ec40e905104c6049a009c00d00e60764077806b002e3e64009881d04c60cb414d89a901e6189c0c381a1024e3fbc828401384ba0036077800d156e004c07580ef0c52168c00f815e8027003407784fd01d6189c314806b210a29e4009829b00ea05342d6906902be41ac7e840758c52005c03a400d81de03ac314806b002e04bc00684cd00eb135c13a8774801b03ac14b80ef0c4e0534075812f00d6003400380ef062e16440cb877500ea41f40d687a1067223040ea80950ce60db41f0414d839e119a097c259001b03ac14f818f031203bc313862900d6003402a8223042607bc00f40eb8fe640fc075412781de0a7c14d832d20d609dc124829a823718d4548410983b2281c0ca40ef816a03ae035881481d32a14220832681c704b407b40a780d2067a035c1df008e2fb456080bd148a01cc14f829b008a2d5c8358277099e082413481cf20a100e627c89648057000c09383730e761cdc39386910fa216f2001c0031822000c627806b0056029c62482170071029e00183bf18a500e658b8039188608bc61e83b518a501ae0018a8e807310544f3877a806703ac02080471d2a005c0c2818b14c21d9409b8108803b01040758fab0386029a001c003003a320454c826b0d0e1d347fb8c7c803b046c0358039003a160401585ad0bda2f8c0778aa50e1a00cc34d80e316b61d2409d8b2b0082423a071c02b045229e4123406b807200742c084ed0a0e0e44343874d0b5a01ac2e885ed0a3e091c59f8c3514fd01ae015801d0b5a29e42e882290a3d00e601c802b193a003c1df822f191900e600e84fd07221c34361803916ce174c554403987221c34361801d09fa0ed41df803916a62fe4149836a80730e4438686c3003a13f4015822f16ba174c0974003800600e40358b10807300e44f2871b0e0e000c074403980060074251806b162203842088c23097e00e45da858301c603a4544870d0e1200bc361871d07f6131c0a68b49156e2f4c0a1886c829b05340fe40e3800601ac5888411184600e45da84bf01c212a425380e3169205340b0803b03fa1ae4343871907f61324544804f0731058627a8c30829b2fbc1498c3081c700742c184a7094613f42d6843b13e501ae00183eb0056085c03580e30e361c1c074c26b151101ae07c801d094a129c2518bb50e1e03a45f0836d00d641e421f8a4680d700ac5898b108007000c206841507d601ac01cc03901c501ae035814d02c209ac34385070e9a297459741618056007425484a5094e010410b8bc103e21c3c0748be103a20db483c80c3146905360158b2b042e3232035c02b14d2085c54f400380061be434380ee80071294253803907ea0fcc00184c7071d00e638d870701dd00ae01584bf03d900ae25284a3033600ac46584a9147200e41ef8160805700e40a683c303da00ac1228453165e314c514806b1939066e015819b042a00ac0a68039003a129425384a3049e291c1e18245165e0f4c24b86270c5228f4089842f1451093e1228493042a0f742328039029a114c1e1802b029a00742c886430c7e18e42518b2f18a628a40358a411486159c3af861e842b00ac0a68039095212942518a39048a0f0c0f68453146628a4597402b829a00e40158214848b053401c8215876e0f0c63640918a760eb2015c1ed003a1d2c015814d00720f0c6298c811792038c38d870704d62aa2015c039003a129425384a303e21c3c2c18be103da1d2c015801308b208541e983db07be0db4523882d012223242498241801216aa10ac45b075a3d9481641ed829a00e41e183c119210746184882882c30244418415388b200220a6cc11023730ac1c886870e9a141c5448a5d186103be1c8826b154900e656b8039156a007456e8a63006609ac386869b01de04ec0ab8b5b159a08a4122900b157503be579801d15f20efc5768add14c609ac384871d097e13cc01c8ab501de2ba408d844306da1c3c56480e38af6) (q (ReplayFast.packedGroup 6 0x67403a825a80330f940568067148a2bdc081804701da0f7c12f81ff04ba168c03983e71ea6081c402813501e200640578ff281e3169407881c1111e071a00cc0ad148a019c7a983e707ca2bdc08180470cf603b41ef820701f2168c12e825f026a15642d280730622048c00c8137011606bc0ae819d0266244c33a8075097503e6522804701f104de1f28b3903161cd40a241358336132c203801b0245040e21b806781da2bdc02380ad07ca097c27e80c100ce16b42c08fd280cf019c52240ed815a03b42be904b04bd03b62f180ad82060c5c02380ed015a21c2076c00d07ca0ab41638017008e040c18b8a4507ca211c05783111fa63ce4203842b0f12223c7b780ed02c207fc0d3410395b22914023806901f301cc1f380f9022a04dc0818090815f04d405740ff81fe27aa0b6c8a302d5021629d89370752021422f416b80020b0a0b0c0170dbe0a7a06cc56109d203620a7c0450c69051646380f2827f18cc4014109809a042209cc161059904ce457883f063622aa07fc86d01fe22ca08ec04502d5046e31485aa821f046c048403b807636a2086c00d0b55040e15d808081f3045441a809081c701347ea40b18c1e04ca056c67b174502ae026879a814f00747d5408387ce2772040c9a31301014e313849a80a30c5c0088041809a2072019cb3718aa2a4c028401d809a0074019800f015500ce0198815003a01341f28442806717b4019809f014d00ce00e85ed087a0c5c026822501f21fec40088030b26241c23d8b0e803b04e400e803306da03ea00ec435086e007418b87b3001a013407c846d023a121c05681a1028a1fd200ec04d008210dc4f4801d00a6173c19d401d813e098c04c804d003a29cc12c833c80a7005c13f8432809b020c0ab8441087e011c006825d0102013407182d5041a10fc023805313aa20244cf897f131e11f46a680b10eba1cdc2f9863d0bea17dc36989d913920aa40b6904c80a7011c0eb8053144a030e4c7847d14be18ec3ae405383ae04340878047002e0c7408181b30186014c3f0814f101a263c23e813f0eba413c403414f939a075c4c7847d06f61892081c14f021e10fc0ec8017034a03dc107816d043226ec2358474809b011c02683dd0f95013612e804d029e0764081805302ea06340b68a6b01e5040e12e804d008e040c14d87f48103038c040825d001a16ac0268185030e10fc4f5418584ba01340718081001a16ac0d189d5030a186430b86f6834701340c3c98f030b3acc6828ec7134235c2071c00d008e0c12040c047001a0c1400b825d030a0864392810f01c60204026800d0b5610fc0d581ad0346061c0d8898f13a906c600b82190e4a043c0718081009a2cda0c3c1d701f2011c0c3880d131e11f41e18422830f013416282b91302061c49c41ad887e06b40238813001a09740c2804d0432005c392810f01c602040d585ab019a0ef469341ad931e27aa0d5c5ab087e06ac4f5898f166d06ae2d58229087e011c09d81a3035620344c78d8d1b4632dc28384e90ac225720d5c5ab01f207540d58981057227520d5c98f08fa36541da8422830b097400685ab087e011c42f87e710c60ccc0c2804d055e152c0c3c1d90356061c0ba8103053506ae4c78aea83531d3428d41a38cf2068a097c3e7025d05c630585c0815b0ba4056404d808e013201bc1e5006d049e305817081131ecc0444031806207e201fc03f024d03b601080ec833706e40cd419983d606620d3c017119906863d987f0833f1724170419b835208420cac1951bee377c2068df2832b261c20d8b46832306540c841978cd61e420cac3e70641064649a891d057623ba0c5c4d5038a0aaa0c2c97f10c2205a022c04500820a7a0b8c26d069d059e21c8437067d058e04f829e82ab25044a8414d9eca14dc0fb413982ae04540068b06826f04542fc8090826716ac4c781f48263260444082bb10f1046e4b5848b1631040601f8a18807700f401d8bba81d3012c00340df80023c9a057c131104102b63d987c0812336ec6e3859b197a371404886fb0d163fdc6de409189e60e3c05681f51b760f0c1da83bf1a7236fc6e1807d08b221f400484bf1b7a32f46e2856107620d9481f83c9012102b62c88dbb0472206c1e183b51a7208bc6df40ab87c6110a008c017062e02ac00880ad07c641f44bd80df111e097c10081ff02ce24f482280af06a1037e0088870815b1e5c008c0ab062e41f40078011015a223c06f84ad053e07fc08d40df862e02ac056801116a2005c007800d04be080406f8a270af102b618b80ab04ba0c5c5a8800d002e1a042b4854f015625ec12f80110402037c0078f5f003202b40d3876e815b1a042b4854f1ebe014c7f98011001e083c080829a80231a042b4831716a202ac056825f09fa3d5c008825c815b0c5c5a88017001e02ac00680ad01be15e412f9035144d02b618b80ab0fd22d42055c317001a211c83e84db16a2003c18c89570b0620bc14f87b301d1028e31386290225028613385870fc5022611f907e80eb17e411882bb134500460088f5e80cf2e2c09b8132809b29ec051400f96e2003c0b083e72102194c2a785510aa63bbc026844107c6119c2008075093e23c410181b106a602aa026c00f02c2420420081612102154c00683e7002e003c43b8099014205e406384371dde194c34085d111e2) (ReplayFast.packedGroup 6 0x1a4c0a5406980ce003c03485ed1a2501a66868d110006164430b813e80cf17440148d0700ce33443098a531a11019e0018263017234440338d131a0e107c00785d1107214fc4f640679a22341c1da83bf1a16343443e807d02a501861e18d108097012c11480031a22341c538805f19da0a541e18cac80bf3444130829b077e343402a80ce809700a41218cd0807b02d4097803d207e21f483e8125001a0f9c8248a0312f60f8c33e8233002e1264025820103fe09d42c08ade8097009414b825904be09dc02f8a3e807b19f400683e7209200f44bd80e8807b225c11983e70116119433e83dd07c6003c0069049018e00f44bd907d009601fc19f8167062e1e840b284070932057450a85450b1d00f61f380a0806304b407140299dca3b3c1e18d7700063b941df8edf000201f441980b9007a13cc3d9808b00523b9c11780311dba3a6420a838f0e061b0c04480611c3500a601488e71c3500c60018ee5077e3b7c000807d106602e401e845910fa13cc117817d1dba10541c787030d8604340528d0f008600c470d406180063b7c03e8833017208bc76e841501c2010c052817911f100a66bb8ee5000623c4131804300020efc03e8edf014a1164822800300fa02940bc80b9083e13dc00b802907aa079c31184af11f23a0c0708b751db900a60bc80b9007a3e8c222845300523b72029c11b20a20662023c00d13c100a620a80e10d4623e200dc7b316e500660848010802b031c48b400980fa029a001cad9002a19443248a4507ca011c014806900e2035c00181db013e3f3459c80bf028225e43d74003803600540148069001201c4522820103d600641f283e700a601840018ea71d52158460980b70105006e00a86510c9200a403480d700e20c3486e81b4800700543288649005201a406b8009148a080432c8019000603141058127069e1a7459c4003802a00240f58a45040200a4038806900a601840338091003608e474e8e9b19f2000c73f4067802a00240f58a4503fe080401480710ca2192403480d700a6018400c80470222039c07281af05ca03146b28e9b07863a42030c04707ca072410686590ca20f9c4388ae71f1e2c2c2e6832907be120c4db87370a4620f2029c0150b8a0f94023805312260f9c394802900e21944324806901ae089c4748049165a08a400d8019019241c424f823502fe0dd41374053802a19242e28009005201c452282010ca201a406b8227008e23a40f585bf00320f940488067093e01ca004c0150cb21944023800900d60882004c0150cb219440438075001200640438047002a01d42be8053049a05bc1f388fb07ca16440e485b3108e064408c8f5d054a1dc444680611231021e0b18a4480eb005400c83e5008e01d42e280fb063209340b7884e80eb011c1f28019067e09340b789088037005421780c1005200542c286490b8a170c07d8ad904ba25e400d8fce80530064014801480a7196432885e5067e3edc03540298cb219441204015803229140298015051226640298075002a2ce45228781010e3f3405e828900320f9424b86e51276182404b8462802b291404380531716076c03a809d148a014c5c58b3900ea021c0ed813d1f9a02f400a80290c8e00641f283e70d0602b4057822103fe011c378908f032502be00c83e5040a087c21b84d50af2101c04b86f0815b0054522808703b601d40298b8b008e0c4c12e831918aa02760a6829a8053005452280871f9a014c5c58047037e00a404e80ad04963152056c01504b902760298b8b002a00a41888a45010e3f340df81db1672011c0a0851102f500a652280871f9a02f40298b39171604f40ed814f0325005600a8029022629140438fcd017a01d4029801907ca125c7c6902f053500a601485ef043900a600a8a4500a600641f283e7051200a40af80190b5d00560298b391716021c115801907ce226446e85af0ca6192c52280871f9a02f40298b39171604f411581db07ce03ec03481e3062a053c3bc88dd0c960e3414c8209002a072a04ac0c50171021e04a807580a603cc0298a45053601d4043809787be0eb203ac053148a03cc29b829a80a7014c03a80ed148a027c00c80c5002e025c04e80d307ca011c24f80ad185a426c31188b9030102b6522809f0032034c02380d5023a0f9405680351f2a29f412d837b015e020c0a1823481db014c07690a50cc503b6522809f012b0f9400c849e80eb014c52280d3008e027c06a811d07ca0f9c03a809501da3a6c7488cf91d260ec474c40ed817202bc0a18a571a220ed48528d0a815f011c1f38f78812b01d452280d3008e027c06a811d00320f94056849d1f2a025412d40ad948a027c00c80c502ee28fc57e81af0d3a234c12a822d02dd025624e8f9514fa0dec2fc407580d22b62033c7f700cd014e52280d3008e027c06a811d00320f941f384cf09ba127c3fb85af00e6222402980690ff101ce26784dd0b5e270413680c480a7011c1f380b91a1a222474b81430261006605680190bda014a033c0ff0dee17e2029c0ad20a2011c00c833f06760254522801f00ce014c5c58f330629019e82886490ca206640354053948a025c04e80ad0032025400b80af06c606bc129821902e6435a00ccad9148a011c03980ad07ca2bdc07680670cf6169408a825d07be00640b48107036e1804029821b01f2))) (q (q (ReplayFast.packedGroup 6 0x14ec14b809701d600e2006c7b300060f747d1803d07c611ac00e80010452156c057400980120544001825900aa0f7403a40098006096402a83dd00ea000c00780bb0675001e129907d065e027c03384431e7210ca001c00d2102154c5b88003114600345a88b7104be08040048581000e0f8c4bd86f101e5000e0068b710ba20004114855b066a00442f682cb119e00242b58003089e109c3a6810b166e1a1c00980190dde006c6ac8d93073e00da00dc10b045200342e8855b0002113c3a686870dde141c3a8870116e200242b590810a9e136c223801b1afa35741488021006a212200dc39f076a00dc45440199b1235ec1da8d8a80270004114855b019a00b432f8c7109ca3982008c00d2102154c008400d87ba0034008c8a316e10036006801f207e02840098011062e0f8c00f903f00322e5407980a502b2055c7fd849e8033156c07e401387c6156c07e800d00220c5c5ca801f067640fc83e8b7101420a7c79980a503fe08040b8819f0a262a6a008c01107c6097c1ee8f65003e40fc2b486670036006400987b305360552009c39b07ba009c012849f092e013401884530025009e7558d7107863b22012c32900d22b9c1e7883c8033007c81f825f07c6004400d8001141e00641ee8f65004a175414d809c804b1fdc44a8d9f07863caa00dc053207613f41ee80848023097c0f9801f01e6014c01940018452156c00883dd16e241f400083350d02003c00183c502d606ec7b28027095a00a400d8f031cfa39a46fe8f2305420092014cd831a8a208c6cb8025882a260200dc3c31cbe346c0368e788007003c799400196e203d44bd83e304f20f7400880011e0600940018f170766037c00d88eb00f638e403f8dfd11ce127c378874f1e5a063c2c081050106096200dc229052e094c00d402596e20f740b6400196e20f740008f650536000e1ee8f6501ea00447d18f9d000600a457e853b04761e54229836680230044045802b2035004e3f387dd013500461ee801100022dc40128013005635b40078f9d005214ec7638619014100ae5b88051004b0f7400880011eca2dc412f81ff0536008e03e806080232dc412f8ec5000e00446d0800f003e00a40288569009e0312008c0071a663b141f180cd0022110404d80310045004600880238112127c793401b80023c3c73e8f17003639a2006c02507c6008c4ed804b007e219c0e683c9016600ec00689e1032e1cdc389801112f625fc49484b90736276409c8047137a00ac0224047801e0cc462a4045886e275a006c00d004500ee0118047009600fc433803b00b20f8c4ed8817004605e42ad87a70f52275400884810166073402d8a5f018619042db85b50a7a150404983d080770f8c4ed803f10ce205c5f9873d0d421cec3568671009602cc0118179039a1e9c3d480d1011a023c006801113c2407c0a38121023e1cbc061898f0b560f0c68f402387c6276c01188170ce222bc01f88670096120c01d805d11ea007c81f8071093e04542fc8a548047008c45783e313b6012c4f090810aa6274c4d7902b078e1cdc4e4839b0e56127c7cb8468807f10fc4ed803f13c219ac022403f887e276c0228671007d0116022802300e5011602581d5096601144578483201a1ce435887370e561c4c1ee89d313c211a40c189c912520e6c496407381ea04e2038c17913b6012c4bf806b007a0f744f089d3078e40ac38a839b1392276400b8f96809f07fc79d8060808b276c04384410872205c4eb89d50ce216e425e873b0eda011418b8945008d0116055804d03b2056c095812901522dc201dc04b115e00ec3bf403f8046205a01dc06b009602cc012c3dd13a5008e00680230cf610f45434023801a009200ec01d0045008601080ca807300e44444035808a045a012c43d006a127c2f185ed087a028c03887b9004900d621e84410bda17a42f18115006a00ec01f86310c0209f201fc0730ba202446f28ddd198a37dc6fc804f0a0e13b4128851f0e9a096c1e18687038a350c54b8a5a807704542d780730b02057c04a8a67089a096a01ac441022a17b421b843d0ba2134427e85a5007601cc05c80950f561e7401a84031bca37dc283803e80e701cc2fc82b9010102d61958432807f24040878149032900ee080803f007502be5be825b037a3bac78483b51e19005e1f1849e8013005c06e40038006002200ac0030029021600b808480a3005c02840ad80061fb2011c003004502a600b88768083005c02040a7802e03da02ac00300a9029600182f28143000c182409f802e235a04ec0030fe9025e00187ee8113000c07740878006267a041c003085901fe001883280eb000c0f4407380061832038c0170f1d01ae001881480d3000c4cd4067802e188a030c0030149017e00180a88097000c404402580060fa2003c28101e90016683800500c232b2002c029000a33446888d0704ca3422002cd11000a342c1da8d06800b001c67c8043000a00a40018017181201f40528561008201447c740078006001c4788cec800f009466e80071a22036401440258006094c0e989df1a0e017c67640078096001a002c0290006174400780671a22009457a829519da0014114800700be341a002cd110052158427488fb04a6337428480050351009666880291a2213a400785d100061ecc121856115ea009403488330172) (ReplayFast.packedGroup 3 0x74114855b07ba001c19d813b02ca0054024800b000a1aa405c851d005e3f2a005c003007a003c00e80090fd616ac0bc897b052a41141f1800d0132010c003833b027606240b283dd015a0b9c00a80490476205c005806300de1654050400b8006156c0048001001e00f43f585ab0596094c14a801d0452004425a80650d361d4c34a8e3d1cc63984721800b1b65004601780b1014100361f1897b000600243f58295208a026400782530086007423f8b4f000e015c053833a8013000c00e803d000208a42ad83dd07c600243fb805f002e09e414b8f65015d0026001803d001e00741ee800912f600347cd8f9d1eca)) (q (ReplayFast.packedGroup 2 0x16ac020805107c6110c05a800700aa125c1ff80a8800f08f405040058006003c01e83e300be127c00282950086036c01185ab1382198a002c25f0003000c00780090fd60a5402182530002018403c807707c605944704001800600340c483e312f600243f58295208a0264000800f007a16ac16582530086) (ReplayFast.packedGroup 0 0x1ac09c907d000600f40078001000a097c12e87eb01b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24145 : (runProg 6 (evenMask 217) (s24145,get4 s24145 0) p24145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4811 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z903,(R Z5600 u96 96),Z903,Z903⟩,⟨Z2128,(R Z6520 u94 94),Z2128,Z2128⟩,⟨(R u127 Z3153 127),(R Z7172 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5039 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1080 24),(R Z5984 u68 68),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u38 Z2362 38),(R Z6667 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3295 127),(R Z7576 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z5236 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1369,Z6100,Z1369,Z1369⟩,⟨Z2594,(R (R Z6826 u68 68) u116 116),Z2594,Z2594⟩,⟨Z3639,(R Z7765 u98 98),Z3639,Z3639⟩⟩,⟨⟨Z693,(R (R (R (R Z5424 u26 26) u87 87) u90 90) u106 106),Z693,Z693⟩,⟨Z1629,Z6272,Z1629,Z1629⟩,⟨(R u113 Z2946 113),(R Z6997 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4855 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u87 87),(R Z5740 u96 96),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R Z2157 u44 44),(R Z6554 u98 98),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3200,(R Z7251 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z290,(R (R (R Z5088 u26 26) u87 87) u90 90),Z290,Z290⟩,⟨(R u24 Z1130 24),(R Z6016 u68 68),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2401,(R Z6706 u116 116),Z2401,Z2401⟩,⟨Z3395,(R Z7644 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z517 15),(R Z5285 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1403,Z6146,Z1403,Z1403⟩,⟨(R Z2672 u36 36),(R Z6859 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3708,Z7839,Z3708,Z3708⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5462 u87 87) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1875 38),Z6334,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2991 u26 26),(R (R Z7034 u116 116) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4322 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4910 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z982 24),(R Z5847 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6578 u99 99),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3241 63),(R Z7321 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5146 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1194 24),Z6040,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u104 Z2494 104),(R (R Z6738 u68 68) u98 98),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3495,(R Z7683 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z576,(R Z5323 u87 87),Z576,Z576⟩,⟨Z1447,Z6188,Z1447,Z1447⟩,⟨(R u38 Z2770 38),Z6895,(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3763⟩,⟨⟨(R u79 Z755 79),(R (R Z5517 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1942 38),Z6435,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3049 127),Z7112,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4735⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4965 u87 87),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,(R Z5954 u68 68),Z1023,Z1023⟩,⟨Z2345,Z6616,Z2345,Z2345⟩,⟨(R u127 Z3261 127),(R (R Z7368 u99 99) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5209 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1274,Z6070,Z1274,Z1274⟩,⟨(R u113 Z2536 113),(R Z6771 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3579,(R (R Z7728 u94 94) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z621 15),(R Z5369 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1514,(R Z6222 u116 116),Z1514,Z1514⟩,⟨(R u24 Z2872 24),(R Z6968 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3830⟩,⟨⟨(R Z810 u96 96),(R (R (R Z5541 u26 26) u90 90) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 Z2066 104),(R Z6482 u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3097 u44 44),(R (R Z7135 u98 98) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4815 u26 26) u90 90) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z914 u90 90),(R Z5607 u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2134 u106 106),(R (R Z6528 u94 94) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),(R Z7186 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z244,Z5060,Z244,Z244⟩,⟨Z1086,(R (R Z5991 u68 68) u98 98),Z1086,Z1086⟩,⟨(R u38 Z2366 38),Z6672,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3319,(R (R Z7595 u98 98) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z484 u26 26),Z5246,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1376,Z6118,Z1376,Z1376⟩,⟨(R u49 Z2598 49),(R (R (R Z6830 u68 68) u94 94) u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3647,(R Z7772 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z706,(R (R (R Z5428 u26 26) u87 87) u90 90),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6286 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2955 113),(R Z7001 u99 99),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z3996 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4886 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z5747 u96 96),Z970,Z970⟩,⟨Z2204,(R (R Z6558 u98 98) u116 116),Z2204,Z2204⟩,⟨Z3215,(R Z7256 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R Z297 u102 102),(R Z5099 u87 87),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1155,(R (R Z6023 u68 68) u118 118),Z1155,Z1155⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6712 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R (R Z7650 u98 98) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z539 79),(R Z5296 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,(R Z6158 u116 116),Z1413,Z1413⟩,⟨(R u49 Z2706 49),(R Z6870 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3722,(R Z7850 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5491 u87 87) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R Z6344 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3013 u90 90),(R Z7043 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R (R Z4379 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨Z88,Z4924,Z88,Z88⟩,⟨Z986,Z5859,Z986,Z986⟩,⟨Z2312,(R Z6587 u99 99),Z2312,Z2312⟩,⟨(R u127 Z3249 127),Z7335,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z353,Z5179,Z353,Z353⟩,⟨(R u24 Z1198 24),Z6051,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u49 Z2515 49),(R (R Z6746 u68 68) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3517,(R Z7687 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5327 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,(R Z6195 u98 98),Z1470,Z1470⟩,⟨(R u63 Z2815 63),Z6900,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5521 u26 26) u90 90) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z6443 u118 118),Z1977,Z1977⟩,⟨(R u127 Z3057 127),Z7117,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4747⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4971 u26 26) u90 90),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1048,(R Z5959 u68 68),Z1048,Z1048⟩,⟨(R u38 Z2350 38),(R Z6620 u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3265 63),(R (R Z7395 u116 116) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5216 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),Z6079,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2542 49),(R (R Z6777 u68 68) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3593,(R (R Z7733 u98 98) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z646 79),(R Z5398 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1522 u26 26),(R Z6228 u118 118),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6974,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6490,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u108 Z3109 108),Z7148,(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4784 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4821 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5698,Z935,Z935⟩,⟨Z2143,(R (R Z6535 u98 98) u99 99),Z2143,Z2143⟩,⟨Z3182,Z7230,Z3182,Z3182⟩⟩,⟨⟨(R u38 Z262 38),Z5069,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1091 24),(R (R Z5996 u68 68) u99 99),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2378,(R Z6695 u118 118),Z2378,Z2378⟩,⟨Z3327,(R (R Z7633 u94 94) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z506 u90 90),(R Z5260 u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1390,(R Z6131 u98 98),Z1390,Z1390⟩,⟨(R u113 Z2635 113),(R (R (R Z6837 u68 68) u94 94) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3672,(R Z7805 u116 116),Z3672,Z3672⟩⟩,⟨⟨Z715,(R (R Z5447 u87 87) u106 106),Z715,Z715⟩,⟨(R Z1786 u36 36),Z6302,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2965,(R Z7013 u116 116),Z2965,Z2965⟩,(R (R Z4068 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4894,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z5752 u96 96),Z974,Z974⟩,⟨(R u108 Z2219 108),(R (R Z6563 u98 98) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7279,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1186 24),(R Z6028 u68 68),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6723 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R (R Z7658 u99 99) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z550 79),Z5307,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1429,(R Z6164 u118 118),Z1429,Z1429⟩,⟨(R u113 Z2739 113),(R Z6880 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3742⟩,⟨⟨(R u79 Z747 79),(R Z5502 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z6406 u94 94),Z1923,Z1923⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7057 u94 94),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4938 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,Z5870,Z990,Z990⟩,⟨Z2319,(R (R Z6594 u99 99) u118 118),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R (R Z7343 u94 94) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z375 u40 40),Z5189,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u24 Z1202 24),(R Z6059 u94 94),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u113 Z2527 113),(R (R Z6753 u68 68) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3525,(R (R (R Z7695 u94 94) u98 98) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z5333 u26 26) u90 90) u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1496 u94 94),Z6202,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 Z2837 127),(R Z6915 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨(R u15 Z765 15),(R (R Z5531 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2002 u40 40),(R Z6454 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3071,(R Z7124 u94 94),Z3071,Z3071⟩,(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4977 u26 26) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1071 u87 87),(R Z5964 u68 68),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2354,Z6626,Z2354,Z2354⟩,⟨(R u63 Z3270 63),Z7430,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5222 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z6090 u116 116),Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3613,(R (R Z7745 u98 98) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z657 79),Z5407,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6244,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2920 49),Z6981,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5572 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2089,(R (R Z6496 u94 94) u98 98),Z2089,Z2089⟩,⟨(R Z3119 u116 116),Z7159,(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4825 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,(R (R Z5734 u96 96) u106 106),Z951,Z951⟩,⟨Z2153,(R Z6540 u98 98),Z2153,Z2153⟩,⟨Z3195,(R Z7244 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z281,(R Z5073 u87 87),Z281,Z281⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z6007 u68 68),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6700,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3357,(R (R Z7640 u94 94) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5264 u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1399,(R Z6136 u99 99),Z1399,Z1399⟩,⟨Z2665,(R (R Z6844 u68 68) u98 98),Z2665,Z2665⟩,⟨Z3697,(R Z7816 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5457 u87 87) u96 96) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1791,(R Z6312 u98 98),Z1791,Z1791⟩,⟨(R Z2987 u26 26),Z7026,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4901,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z978,Z5828,Z978,Z978⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6568 u98 98),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3235 63),(R (R Z7290 u116 116) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z5116 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1190 24),Z6034,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2477 u44 44),(R Z6731 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3488,(R Z7665 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5313 u26 26) u87 87) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6174,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2750 u118 118),Z6889,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3759⟩,⟨⟨(R u79 Z751 79),(R Z5507 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),(R Z6414 u99 99),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3024 63),Z7081,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4534 u96 96)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4952 u26 26) u87 87) u90 90),Z146,Z146⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5886,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2329,(R Z6599 u99 99),Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z406,(R Z5197 u96 96),Z406,Z406⟩,⟨(R Z1256 u26 26),(R Z6064 u98 98),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2532 113),(R Z6764 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3557,(R (R Z7709 u94 94) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5339 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1504,Z6212,Z1504,Z1504⟩,⟨(R Z2855 u87 87),(R Z6930 u118 118),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3814⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2029 u99 99),(R Z6460 u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z3093,(R Z7129 u98 98),Z3093,Z3093⟩,(R Z4769 u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5005 u96 96) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,(R Z5978 u68 68),Z1076,Z1076⟩,⟨Z2358,Z6660,Z2358,Z2358⟩,⟨(R u63 Z3274 63),(R (R Z7450 u98 98) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z459,(R (R Z5231 u26 26) u90 90),Z459,Z459⟩,⟨Z1355,(R Z6095 u118 118),Z1355,Z1355⟩,⟨(R u49 Z2550 49),(R (R Z6818 u68 68) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3632,(R (R Z7756 u98 98) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z671,Z5415,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6255 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2930 49),(R (R Z6990 u94 94) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3874⟩,⟨⟨Z887,(R (R Z5583 u26 26) u90 90),Z887,Z887⟩,⟨Z2108,(R Z6503 u94 94),Z2108,Z2108⟩,⟨(R u63 Z3138 63),(R Z7168 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4802 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4812 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R (R Z5601 u96 96) u106 106),Z906,Z906⟩,⟨(R Z2130 u106 106),(R (R Z6522 u94 94) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),Z7176,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5041 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1081,(R (R Z5986 u68 68) u94 94),Z1081,Z1081⟩,⟨(R u38 Z2363 38),(R Z6668 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3316 u96 96),(R (R Z7585 u94 94) u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z481,(R Z5240 u106 106),Z481,Z481⟩,⟨Z1370,Z6102,Z1370,Z1370⟩,⟨(R u49 Z2595 49),(R (R Z6827 u68 68) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3641,(R (R (R Z7766 u98 98) u116 116) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z695,(R (R (R Z5425 u26 26) u87 87) u90 90),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6280,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2947 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4856 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u87 87),(R Z5743 u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2162 u44 44),(R Z6555 u98 98),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3201,(R Z7253 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z294,(R (R Z5091 u87 87) u96 96),Z294,Z294⟩,⟨Z1141,(R (R Z6018 u68 68) u116 116),Z1141,Z1141⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6707 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3412,(R Z7646 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z518 15),Z5286,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,Z6147,Z1404,Z1404⟩,⟨(R Z2673 u36 36),(R (R Z6860 u68 68) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3716,(R (R Z7840 u116 116) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5463 u87 87) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1887,Z6336,Z1887,Z1887⟩,⟨Z2992,(R Z7035 u116 116),Z2992,Z2992⟩,(R (R Z4326 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4917,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z983 24),(R Z5849 u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6579 u99 99),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3244 63),(R Z7323 u99 99),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5173 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1195 24),Z6042,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6742 u68 68),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3496,Z7684,Z3496,Z3496⟩⟩,⟨⟨Z579,(R Z5324 u87 87),Z579,Z579⟩,⟨Z1452,(R Z6190 u94 94),Z1452,Z1452⟩,⟨Z2775,Z6897,Z2775,Z2775⟩,Z3764⟩,⟨⟨(R u79 Z757 79),(R (R Z5518 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1943 38),Z6436,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3050 127),Z7114,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4736 u87 87)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4966 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1025,(R Z5955 u68 68),Z1025,Z1025⟩,⟨Z2347,(R Z6617 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3262 127),(R Z7369 u99 99),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5210 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1277,Z6071,Z1277,Z1277⟩,⟨(R u113 Z2537 113),(R Z6773 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3585,(R Z7729 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z622 15),(R Z5370 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1515,(R Z6223 u116 116),Z1515,Z1515⟩,⟨(R u24 Z2874 24),(R Z6969 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6483 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u108 Z3100 108),(R Z7136 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4818 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R Z5658 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2135,(R Z6530 u94 94),Z2135,Z2135⟩,⟨(R u127 Z3165 127),(R Z7191 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z247,Z5061,Z247,Z247⟩,⟨(R u24 Z1087 24),(R (R Z5992 u68 68) u98 98),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2367,(R Z6690 u116 116),Z2367,Z2367⟩,⟨Z3320,(R Z7609 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z485 u26 26),(R Z5247 u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1381,Z6124,Z1381,Z1381⟩,⟨(R u49 Z2609 49),(R (R Z6831 u68 68) u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3649,(R (R Z7773 u99 99) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z708,(R (R (R Z5429 u26 26) u87 87) u90 90),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6288 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2956 113),(R (R Z7007 u99 99) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4002⟩⟩,⟨⟨⟨Z35,(R Z4888 u106 106),Z35,Z35⟩,⟨(R u24 Z971 24),(R Z5749 u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2212 u44 44),(R (R Z6559 u98 98) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3224 u118 118),Z7268,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z5102 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1183 24),(R (R Z6024 u68 68) u118 118),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6715 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z7651 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z543 79),Z5298,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1414,(R Z6159 u116 116),Z1414,Z1414⟩,⟨(R u49 Z2707 49),(R Z6873 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3733,(R Z7851 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5493 u87 87) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),Z6346,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7047,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R (R (R Z4380 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4926 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z987 24),Z5863,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2313,(R Z6588 u99 99),Z2313,Z2313⟩,⟨(R u127 Z3250 127),Z7339,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u24 Z359 24),Z5183,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1199 24),Z6054,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u49 Z2524 49),(R Z6747 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3519,(R (R Z7689 u94 94) u98 98),Z3519,Z3519⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5328 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1471,(R Z6196 u98 98),Z1471,Z1471⟩,⟨(R u63 Z2826 63),(R Z6906 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R Z6444 u118 118),Z1989,Z1989⟩,⟨(R u127 Z3061 127),(R (R Z7118 u94 94) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4748⟩⟩,⟨⟨⟨Z194,(R (R (R Z4972 u26 26) u90 90) u106 106),Z194,Z194⟩,⟨Z1057,(R Z5960 u68 68),Z1057,Z1057⟩,⟨Z2351,(R Z6622 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R Z7396 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5218 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),Z6080,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2543 49),(R Z6778 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3595,(R (R Z7737 u98 98) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z647 79),(R Z5399 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u26 26),Z6230,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2912,Z6978,Z2912,Z2912⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2083,Z6492,Z2083,Z2083⟩,⟨Z3110,(R Z7149 u116 116),Z3110,Z3110⟩,(R (R Z4785 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4822 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z5707,Z938,Z938⟩,⟨Z2144,(R (R Z6536 u98 98) u99 99),Z2144,Z2144⟩,⟨Z3184,Z7234,Z3184,Z3184⟩⟩,⟨⟨Z268,Z5070,Z268,Z268⟩,⟨Z1094,(R Z5998 u68 68),Z1094,Z1094⟩,⟨Z2384,(R Z6696 u118 118),Z2384,Z2384⟩,⟨Z3351,(R (R Z7634 u94 94) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z5261 u96 96) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1392,(R Z6132 u98 98),Z1392,Z1392⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6838 u68 68) u94 94),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3680,(R Z7812 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R Z718 u94 94),(R Z5449 u87 87),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1787 u36 36),(R Z6306 u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2968,(R Z7014 u118 118),Z2968,Z2968⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4895,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z975 24),(R Z5819 u106 106),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2241 u99 99),(R (R Z6564 u98 98) u118 118),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7282,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5111 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1187 24),Z6030,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2454,(R (R Z6728 u68 68) u116 116),Z2454,Z2454⟩,⟨Z3460,(R Z7659 u99 99),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z551 79),Z5308,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,Z6166,Z1430,Z1430⟩,⟨(R u113 Z2743 113),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3749⟩,⟨⟨(R u79 Z748 79),(R Z5503 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),(R Z6410 u98 98),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3018,(R Z7059 u99 99),Z3018,Z3018⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4941 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R Z5874 u68 68),Z998,Z998⟩,⟨Z2326,(R (R Z6595 u99 99) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R (R Z7344 u94 94) u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u104 Z383 104),Z5192,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u24 Z1205 24),(R Z6060 u94 94),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u113 Z2528 113),(R (R Z6754 u68 68) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3536,(R (R Z7696 u94 94) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z603,(R (R Z5334 u26 26) u90 90),Z603,Z603⟩,⟨(R Z1497 u94 94),Z6203,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 Z2840 127),(R Z6922 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3800⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5534 u26 26) u90 90) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),(R Z6455 u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3082,(R (R Z7125 u94 94) u116 116),Z3082,Z3082⟩,Z4764⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4978 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1072 u87 87),(R Z5966 u68 68),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2355,Z6627,Z2355,Z2355⟩,⟨(R u63 Z3271 63),(R Z7432 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5223 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z6091 u116 116),Z1343,Z1343⟩,⟨(R u49 Z2547 49),(R (R Z6807 u68 68) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3618,(R (R Z7746 u98 98) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z658 79),Z5408,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6248,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2921 49),(R (R Z6982 u94 94) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩,⟨⟨Z864,(R (R Z5573 u26 26) u90 90),Z864,Z864⟩,⟨Z2104,(R (R Z6498 u94 94) u99 99),Z2104,Z2104⟩,⟨Z3124,(R Z7160 u116 116),Z3124,Z3124⟩,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R (R Z5735 u96 96) u106 106),Z952,Z952⟩,⟨Z2154,(R Z6546 u98 98),Z2154,Z2154⟩,⟨Z3196,(R (R Z7245 u94 94) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z284,(R (R Z5074 u26 26) u90 90),Z284,Z284⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z6008 u68 68),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R Z2397 u106 106),(R (R Z6702 u116 116) u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3359,(R (R Z7641 u94 94) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5265 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1400,Z6138,Z1400,Z1400⟩,⟨Z2669,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2669,Z2669⟩,⟨Z3699,(R Z7817 u118 118),Z3699,Z3699⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5458 u87 87) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,(R Z6314 u99 99),Z1871,Z1871⟩,⟨(R Z2988 u26 26),(R Z7031 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4902,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,Z5834,Z979,Z979⟩,⟨(R u108 Z2278 108),(R Z6570 u99 99),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3237 63),(R Z7291 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z320 15),Z5136,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1191 24),Z6035,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2478 u40 40),(R Z6732 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3489,Z7674,Z3489,Z3489⟩⟩,⟨⟨Z565,(R Z5315 u87 87),Z565,Z565⟩,⟨(R (R Z1443 u90 90) u96 96),Z6182,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u38 Z2756 38),(R Z6890 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3760⟩,⟨⟨(R u79 Z752 79),(R (R Z5509 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1933 38),(R Z6416 u99 99),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3025 63),(R Z7108 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4538 u96 96)⟩⟩,⟨⟨⟨Z152,(R (R Z4955 u87 87) u96 96),Z152,Z152⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z5915 u98 98),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2330,(R Z6600 u99 99),Z2330,Z2330⟩,⟨(R u127 Z3258 127),(R Z7352 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5201 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1259 u26 26),(R Z6066 u99 99),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2533 113),(R Z6767 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3561,(R (R Z7710 u94 94) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R Z612 u68 68),(R Z5341 u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1508,Z6218,Z1508,Z1508⟩,⟨Z2859,(R Z6935 u94 94),Z2859,Z2859⟩,Z3820⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5538 u26 26) u90 90) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6462,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z3094 u44 44),(R Z7131 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5008 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1077 24),(R Z5980 u68 68),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z2359 38),(R Z6662 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3291 127),(R Z7465 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z460,(R (R Z5232 u26 26) u90 90),Z460,Z460⟩,⟨Z1363,(R Z6096 u118 118),Z1363,Z1363⟩,⟨(R u49 Z2551 49),(R (R Z6819 u68 68) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3633,(R Z7758 u98 98),Z3633,Z3633⟩⟩,⟨⟨Z677,(R (R (R Z5418 u26 26) u87 87) u90 90),Z677,Z677⟩,⟨(R u24 Z1617 24),(R Z6256 u98 98),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2932 49),(R (R Z6992 u98 98) u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨(R Z888 u26 26),(R (R Z5584 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2109,(R Z6510 u94 94),Z2109,Z2109⟩,⟨(R u63 Z3140 63),Z7169,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4807 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4813 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z911 u90 90),(R Z5603 u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z2131 u106 106),(R (R Z6526 u94 94) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),(R Z7177 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z5058 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1083,(R (R Z5988 u68 68) u94 94),Z1083,Z1083⟩,⟨Z2364,Z6670,Z2364,Z2364⟩,⟨Z3317,(R Z7591 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z482 u26 26),Z5243,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1371,Z6104,Z1371,Z1371⟩,⟨(R u49 Z2596 49),(R Z6828 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3642,(R (R Z7767 u98 98) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z702,(R (R (R Z5426 u26 26) u87 87) u90 90),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6282 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2952 113),(R (R Z6999 u98 98) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4857 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R Z5744 u96 96),Z967,Z967⟩,⟨Z2189,(R Z6556 u98 98),Z2189,Z2189⟩,⟨Z3203,(R (R Z7254 u98 98) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5095 u87 87) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1142,(R (R Z6019 u68 68) u116 116),Z1142,Z1142⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6710 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z7648 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z519 15),(R Z5292 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,Z6155,Z1411,Z1411⟩,⟨Z2700,(R (R Z6861 u68 68) u118 118),Z2700,Z2700⟩,⟨Z3718,(R Z7841 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z741 15),(R Z5485 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1891,(R Z6338 u116 116),Z1891,Z1891⟩,⟨Z3002,(R Z7036 u118 118),Z3002,Z3002⟩,(R Z4366 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4921,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,(R Z5851 u106 106),Z984,Z984⟩,⟨Z2295,(R Z6580 u99 99),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7329 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5174 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1196 24),Z6043,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u49 Z2509 49),(R Z6744 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,(R (R Z7685 u116 116) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z588 u44 44),(R Z5325 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1453,(R Z6192 u94 94),Z1453,Z1453⟩,⟨Z2806,(R Z6898 u116 116),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u15 Z759 15),(R (R Z5519 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1944 38),(R Z6438 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3051 127),(R Z7115 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4737 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4967 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1045,(R Z5956 u68 68),Z1045,Z1045⟩,⟨Z2348,(R Z6618 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3263 127),(R Z7374 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5211 u87 87) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1280,Z6072,Z1280,Z1280⟩,⟨(R u113 Z2538 113),(R Z6775 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,(R (R (R Z7730 u94 94) u116 116) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z634 15),(R Z5371 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,(R Z6226 u118 118),Z1516,Z1516⟩,⟨(R u24 Z2877 24),(R Z6971 u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5560 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6486 u118 118),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3101,(R Z7141 u99 99),Z3101,Z3101⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5660 u96 96),Z917,Z917⟩,⟨Z2141,(R Z6532 u94 94),Z2141,Z2141⟩,⟨(R u127 Z3166 127),(R Z7227 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z5062 u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u24 Z1088 24),(R (R Z5994 u68 68) u99 99),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u38 Z2368 38),(R Z6691 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3324,(R Z7610 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z486,Z5256,Z486,Z486⟩,⟨Z1382,(R Z6126 u94 94),Z1382,Z1382⟩,⟨(R u49 Z2610 49),(R (R Z6835 u68 68) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3651,(R (R Z7792 u99 99) u118 118),Z3651,Z3651⟩⟩,⟨⟨Z710,(R (R (R Z5430 u26 26) u87 87) u90 90),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6292,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2958 113),(R Z7008 u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4890,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,(R Z5750 u96 96),Z972,Z972⟩,⟨(R Z2214 u44 44),(R (R Z6560 u98 98) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7269 u116 116),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z5103 u26 26) u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1184 24),(R Z6026 u68 68),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6720 u68 68) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7652 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z544 79),Z5299,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1415 u26 26),(R Z6162 u118 118),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2719 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,(R (R Z7852 u116 116) u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z745 79),(R Z5496 u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z6348,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7049,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R (R (R Z4393 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4935,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z988 24),Z5865,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2314,(R (R Z6590 u99 99) u116 116),Z2314,Z2314⟩,⟨(R u127 Z3251 127),(R Z7340 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u24 Z365 24),Z5186,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1200 24),Z6055,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u113 Z2525 113),(R Z6748 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3521,(R (R Z7693 u94 94) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z594,(R (R (R Z5329 u26 26) u90 90) u96 96),Z594,Z594⟩,⟨(R Z1494 u94 94),(R Z6198 u99 99),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2829,(R Z6907 u98 98),Z2829,Z2829⟩,Z3793⟩,⟨⟨(R u15 Z763 15),(R (R Z5528 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z6446,Z1990,Z1990⟩,⟨(R u127 Z3062 127),(R (R Z7119 u94 94) u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4752⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4975 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1058,(R Z5962 u68 68),Z1058,Z1058⟩,⟨Z2352,(R Z6623 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R Z7424 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5219 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),Z6087,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2544 49),(R (R Z6782 u68 68) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3598,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z648 79),(R Z5402 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,Z6231,Z1553,Z1553⟩,⟨(R u49 Z2914 49),(R Z6979 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,(R (R Z6494 u94 94) u98 98),Z2084,Z2084⟩,⟨(R u108 Z3113 108),(R Z7150 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4788 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4823 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R Z5726 u96 96),Z940,Z940⟩,⟨Z2145,(R Z6538 u98 98),Z2145,Z2145⟩,⟨Z3188,(R Z7235 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z275,Z5071,Z275,Z275⟩,⟨Z1108,(R Z6000 u68 68),Z1108,Z1108⟩,⟨Z2390,Z6698,Z2390,Z2390⟩,⟨Z3352,(R Z7635 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z5262 u96 96),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1393,(R Z6134 u99 99),Z1393,Z1393⟩,⟨Z2652,(R (R Z6840 u68 68) u98 98),Z2652,Z2652⟩,⟨Z3682,(R Z7813 u118 118),Z3682,Z3682⟩⟩,⟨⟨Z719,(R Z5450 u87 87),Z719,Z719⟩,⟨(R Z1788 u36 36),(R Z6308 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2977,Z7015,Z2977,Z2977⟩,(R Z4225 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4898,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z976 24),Z5823,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6566 u98 98),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7287 u116 116),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z5112 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1188 24),Z6031,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6729 u68 68) u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3465,Z7663,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),Z5310,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1440,Z6168,Z1440,Z1440⟩,⟨(R u113 Z2744 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩,⟨⟨(R u79 Z749 79),(R Z5505 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1930 38),(R Z6411 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3019 63),(R Z7065 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4945 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z5878,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2327,(R (R Z6596 u99 99) u118 118),Z2327,Z2327⟩,⟨(R u127 Z3255 127),(R Z7349 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z5193 u87 87),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1235,(R Z6062 u98 98),Z1235,Z1235⟩,⟨(R u113 Z2530 113),(R Z6760 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3546,(R (R Z7701 u94 94) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z5335 u26 26) u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1502,Z6204,Z1502,Z1502⟩,⟨(R u127 Z2846 127),(R Z6923 u99 99),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3810⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z5535 u26 26) u90 90) u96 96) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),(R Z6456 u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3086,(R (R Z7126 u94 94) u118 118),Z3086,Z3086⟩,Z4767⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4980 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1074,(R Z5970 u68 68),Z1074,Z1074⟩,⟨(R u38 Z2356 38),Z6628,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),(R Z7440 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5224 u26 26) u90 90) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,(R Z6092 u116 116),Z1345,Z1345⟩,⟨(R u49 Z2548 49),(R Z6814 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3619,(R Z7747 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z659 79),Z5412,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2927 49),(R Z6984 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3866⟩,⟨⟨(R Z885 u26 26),(R (R Z5574 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2105,(R (R Z6500 u94 94) u99 99),Z2105,Z2105⟩,⟨(R u63 Z3127 63),Z7162,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4838 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,(R (R Z5737 u96 96) u106 106),Z953,Z953⟩,⟨Z2155,(R Z6547 u98 98),Z2155,Z2155⟩,⟨Z3197,(R (R Z7246 u94 94) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z285,(R Z5077 u96 96),Z285,Z285⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6014 u68 68),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2398 u102 102),(R (R Z6703 u116 116) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3372,(R Z7642 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z512,(R Z5266 u96 96),Z512,Z512⟩,⟨Z1401,Z6139,Z1401,Z1401⟩,⟨(R Z2670 u36 36),(R (R (R Z6846 u68 68) u98 98) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3703,(R Z7837 u116 116),Z3703,Z3703⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5460 u87 87) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u38 Z1873 38),Z6318,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2989 u26 26),(R Z7032 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4906 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z5843 u106 106),Z980,Z980⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6571 u99 99),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3238 63),(R Z7298 u99 99),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z5144 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1192 24),Z6036,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6736 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3491,Z7677,Z3491,Z3491⟩⟩,⟨⟨Z567,(R (R Z5316 u87 87) u96 96),Z567,Z567⟩,⟨(R Z1445 u96 96),Z6184,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u38 Z2761 38),(R Z6891 u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3761⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5510 u26 26) u90 90) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1934 38),Z6420,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3037 63),(R Z7109 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4542 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4958 u87 87),Z158,Z158⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5918 u99 99),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2343,Z6608,Z2343,Z2343⟩,⟨(R u127 Z3259 127),(R Z7354 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z411 1),Z5205,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1260 u26 26),(R Z6067 u99 99),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2534 113),(R (R Z6768 u68 68) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,(R (R Z7720 u94 94) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z618,Z5350,Z618,Z618⟩,⟨Z1509,Z6219,Z1509,Z1509⟩,⟨Z2860,Z6938,Z2860,Z2860⟩,Z3823⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5539 u26 26) u90 90) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6470,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z3095 u44 44),(R Z7133 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5009 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1078 24),(R Z5982 u68 68),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2360,(R Z6663 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3292 127),(R (R Z7486 u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z463,(R (R Z5234 u26 26) u90 90),Z463,Z463⟩,⟨Z1364,Z6098,Z1364,Z1364⟩,⟨(R u113 Z2576 113),(R Z6821 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3635,(R (R Z7763 u98 98) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z683,(R (R (R Z5419 u26 26) u87 87) u90 90),Z683,Z683⟩,⟨(R u24 Z1620 24),(R Z6260 u99 99),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2940 113),(R Z6993 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩,⟨⟨(R Z889 u26 26),(R (R Z5585 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2121,(R Z6518 u94 94),Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R (R Z7170 u116 116) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4809 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4814 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,(R Z5606 u96 96),Z913,Z913⟩,⟨(R Z2133 u106 106),(R (R Z6527 u94 94) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7185 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5059 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1085,(R (R Z5990 u68 68) u98 98),Z1085,Z1085⟩,⟨(R u38 Z2365 38),Z6671,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3318,(R (R Z7594 u98 98) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z483 u26 26),Z5245,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1375,Z6110,Z1375,Z1375⟩,⟨(R u49 Z2597 49),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3644,(R (R Z7768 u98 98) u118 118),Z3644,Z3644⟩⟩,⟨⟨Z704,(R (R (R Z5427 u26 26) u87 87) u90 90),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6284 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2953 113),(R Z7000 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4858 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u87 87),(R Z5746 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2203,(R (R Z6557 u98 98) u116 116),Z2203,Z2203⟩,⟨Z3209,(R (R Z7255 u98 98) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R Z296 u102 102),(R Z5098 u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1148,(R (R Z6022 u68 68) u118 118),Z1148,Z1148⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6711 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R (R Z7649 u98 98) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z531 15),(R Z5295 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,Z6156,Z1412,Z1412⟩,⟨(R u49 Z2701 49),(R Z6862 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3719,(R (R Z7849 u116 116) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5490 u87 87) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z6342 u118 118),Z1897,Z1897⟩,⟨(R Z3012 u106 106),(R Z7042 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R (R Z4377 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4923 u26 26) u90 90),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z985,Z5853,Z985,Z985⟩,⟨Z2300,(R Z6586 u99 99),Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7333 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z349 u87 87),(R Z5177 u106 106),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u24 Z1197 24),Z6050,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u49 Z2511 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,(R Z7686 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z589 u44 44),(R Z5326 u87 87),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1454,(R Z6194 u98 98),Z1454,Z1454⟩,⟨(R u63 Z2814 63),(R Z6899 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩,⟨⟨(R u15 Z760 15),(R (R Z5520 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6442 u118 118),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z3056 127),(R Z7116 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4740 u96 96)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4968 u26 26) u90 90) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1046,(R Z5958 u68 68),Z1046,Z1046⟩,⟨Z2349,(R Z6619 u116 116),Z2349,Z2349⟩,⟨Z3264,(R Z7392 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5215 u87 87) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),Z6078,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,(R (R Z7731 u94 94) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z645 79),(R Z5397 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R Z6227 u118 118),Z1520,Z1520⟩,⟨(R Z2880 u40 40),(R Z6972 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5561 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6488 u118 118),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u108 Z3107 108),(R Z7144 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4820 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R Z5661 u96 96),Z934,Z934⟩,⟨Z2142,(R (R Z6534 u98 98) u99 99),Z2142,Z2142⟩,⟨Z3177,(R Z7228 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u38 Z260 38),(R Z5066 u106 106),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u24 Z1089 24),(R (R Z5995 u68 68) u99 99),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2371,(R Z6694 u118 118),Z2371,Z2371⟩,⟨Z3325,(R (R Z7630 u116 116) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z496,Z5257,Z496,Z496⟩,⟨Z1389,(R Z6130 u98 98),Z1389,Z1389⟩,⟨(R u113 Z2633 113),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3661,(R (R (R Z7794 u99 99) u116 116) u118 118),Z3661,Z3661⟩⟩,⟨⟨Z712,(R (R Z5432 u87 87) u96 96),Z712,Z712⟩,⟨(R Z1736 u36 36),Z6298,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2961,Z7012,Z2961,Z2961⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4891,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5751 u96 96),Z973,Z973⟩,⟨(R u108 Z2218 108),(R (R Z6562 u98 98) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3226 u94 94),(R Z7270 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z300,(R (R (R Z5104 u26 26) u90 90) u96 96),Z300,Z300⟩,⟨(R u24 Z1185 24),(R Z6027 u68 68),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6721 u68 68) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,(R Z7656 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z545 79),Z5300,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1428,(R Z6163 u118 118),Z1428,Z1428⟩,⟨(R u113 Z2738 113),(R (R Z6879 u68 68) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩,⟨⟨(R u79 Z746 79),(R Z5500 u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),Z6402,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7052,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R Z4401 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4937 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z989 24),Z5867,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2318,(R (R Z6591 u99 99) u116 116),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R Z7341 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u24 Z370 24),Z5187,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1201 24),Z6056,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 Z2526 113),(R Z6752 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3524,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z5332 u26 26) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1495 u94 94),(R Z6200 u99 99),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 Z2834 127),Z6909,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3794⟩,⟨⟨(R u15 Z764 15),(R (R Z5529 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2001 u40 40),(R Z6450 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3063 127),(R Z7120 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4754 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4976 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1070 u87 87),(R Z5963 u68 68),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u38 Z2353 38),(R Z6624 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3269 63),Z7426,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5220 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1287,Z6088,Z1287,Z1287⟩,⟨(R u49 Z2545 49),(R Z6789 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3602,(R Z7744 u98 98),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z656 79),Z5404,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6232,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2917 49),(R Z6980 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2086,(R (R Z6495 u94 94) u98 98),Z2086,Z2086⟩,⟨(R u108 Z3116 108),Z7151,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4792 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4824 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5731 u96 96),Z941,Z941⟩,⟨Z2146,(R Z6539 u98 98),Z2146,Z2146⟩,⟨Z3194,(R Z7236 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z276,Z5072,Z276,Z276⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z6006 u68 68),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6699,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3355,(R Z7639 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z5263 u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1394,(R Z6135 u99 99),Z1394,Z1394⟩,⟨Z2656,(R (R Z6842 u68 68) u98 98),Z2656,Z2656⟩,⟨Z3684,(R (R Z7815 u116 116) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R Z720 u94 94),(R Z5451 u87 87),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1789 u36 36),(R Z6310 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2986,(R Z7024 u116 116),Z2986,Z2986⟩,(R Z4254 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4900,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z977 24),Z5824,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6567 u98 98),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3233 63),(R Z7288 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5114 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1189 24),Z6032,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6730 u68 68),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3467,(R Z7664 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z556 79),Z5312,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1441 u90 90) u96 96),Z6172,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u113 Z2745 113),(R (R Z6883 u68 68) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3758⟩,⟨⟨(R u79 Z750 79),(R Z5506 u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1931 38),(R Z6412 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3023 63),(R Z7071 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4949,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5879,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2328,(R Z6598 u99 99),Z2328,Z2328⟩,⟨(R u127 Z3256 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5194 u26 26) u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1254,(R Z6063 u98 98),Z1254,Z1254⟩,⟨(R u113 Z2531 113),(R (R Z6761 u68 68) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,(R Z7708 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5337 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1503,Z6210,Z1503,Z1503⟩,⟨(R u127 Z2849 127),(R Z6929 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2013 104),(R Z6458 u99 99),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3089,(R Z7127 u94 94),Z3089,Z3089⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4989,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1075 u87 87),(R Z5972 u68 68),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u38 Z2357 38),Z6659,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3273 63),(R (R Z7442 u94 94) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z455,(R (R (R Z5228 u26 26) u90 90) u106 106),Z455,Z455⟩,⟨Z1349,(R Z6094 u118 118),Z1349,Z1349⟩,⟨(R u49 Z2549 49),(R (R Z6816 u68 68) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3620,(R Z7755 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z660 79),Z5414,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6252 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2929 49),(R (R Z6989 u94 94) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3868⟩,⟨⟨(R Z886 u26 26),(R (R Z5581 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2107,(R Z6502 u94 94),Z2107,Z2107⟩,⟨(R u63 Z3128 63),(R Z7167 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4799 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4853 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u87 87),(R Z5738 u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2156,(R Z6548 u98 98),Z2156,Z2156⟩,⟨Z3198,(R Z7249 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z287,Z5085,Z287,Z287⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z6015 u68 68),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6704 u116 116) u118 118),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3378,(R (R Z7643 u98 98) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z513 15),(R Z5267 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1402,Z6140,Z1402,Z1402⟩,⟨(R Z2671 u36 36),(R (R Z6847 u68 68) u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3707,(R Z7838 u118 118),Z3707,Z3707⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5461 u87 87) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1874 38),Z6326,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2990 u26 26),Z7033,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R (R Z4316 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4907 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z981 24),(R Z5846 u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6572 u99 99),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3239 63),(R Z7304 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5145 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1193 24),Z6038,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z6737 u68 68) u94 94),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3493,(R Z7682 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z573,(R (R Z5320 u87 87) u106 106),Z573,Z573⟩,⟨(R (R Z1446 u90 90) u96 96),Z6187,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u38 Z2767 38),Z6893,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3762⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1941 38),Z6434,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3045 127),Z7110,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨Z162,(R Z4963 u87 87),Z162,Z162⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z5951,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2344,Z6615,Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R (R Z7359 u98 98) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5208 u26 26) u87 87) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,(R Z6068 u99 99),Z1273,Z1273⟩,⟨(R u113 Z2535 113),(R (R Z6769 u68 68) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3578,(R (R Z7727 u94 94) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5366 u96 96) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,Z6220,Z1510,Z1510⟩,⟨(R u24 Z2863 24),(R Z6943 u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3827⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6472,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z3096 u44 44),(R (R Z7134 u98 98) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4773 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5010 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1079 24),(R Z5983 u68 68),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2361,(R Z6666 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3293 127),(R Z7567 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z472,Z5235,Z472,Z472⟩,⟨Z1366,Z6099,Z1366,Z1366⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z6825 u68 68),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3637,(R (R Z7764 u98 98) u118 118),Z3637,Z3637⟩⟩,⟨⟨Z688,(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),Z688,Z688⟩,⟨(R u24 Z1621 24),Z6264,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2943 113),(R Z6995 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩,⟨⟨Z902,(R Z5587 u96 96),Z902,Z902⟩,⟨Z2122,(R Z6519 u94 94),Z2122,Z2122⟩,⟨(R u127 Z3152 127),(R Z7171 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4810 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24145 ok24145)
