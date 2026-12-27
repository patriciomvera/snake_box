import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s27576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666974236) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 864790088797028392) (lf 1368227) (lf 1368227)) (node (lf 61028197556239) (lf 9002839845076273135624) (lf 61028197556239) (lf 61028197556239)) (lf 113038991888536552793096246)) (node (node (lf 9597722763) (lf 1080962877555081268) (lf 9597722763) (lf 9597722763)) (node (lf 131954281660560) (lf 1135039055815114792) (lf 131954281660560) (lf 131954281660560)) (node (lf 1126020867820241098) (lf 108863060230186) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1056891)) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (node (lf 11511308765289750364200) (lf 105565330604086) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8929278100447367282850) (lf 7969885260326791331908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 14698127515) (lf 138548129792016) (lf 14698127515) (lf 14698127515)) (node (lf 125358017388738) (lf 1135043453861691464) (lf 125358017388738) (lf 125358017388738)) (lf 1024077) (lf 3490139))) (node (node (node (lf 1335443) (lf 1080971123422527516) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1008906378532012072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 97865930522636) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 66527500640313)) (node (node (lf 5167620109) (lf 1080971125167358006) (lf 5167620109) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 136351119769646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12839492372788972978204) (lf 127555697705016) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 8658067553)) (node (node (lf 1243022086335799300) (lf 1080987066810892384) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 16845856947) (lf 918836583665827898) (lf 16845856947) (lf 16845856947)) (node (lf 16040927463) (lf 8560262136579375169606) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 10537361557) (lf 6641611578635998052380) (lf 10537361557) (lf 10537361557)) (node (lf 40136939708425) (lf 131955220676686) (lf 40136939708425) (lf 40136939708425)) (lf 16040911055) (lf 3211625))) (node (node (node (lf 882786900221427845) (lf 113262784528424) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129204361715851) (lf 112155286896680) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164759) (lf 8560172032700990390284) (lf 135804116164759) (lf 135804116164759)) (lf 141303956054201)) (node (node (lf 3154255887) (lf 918841539252813888) (lf 3154255887) (lf 3154255887)) (node (lf 16443154581) (lf 918833285130944564) (lf 16443154581) (lf 16443154581)) (node (lf 1135030266232406172) (lf 1900648) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 17248952513)) (node (node (lf 12282159239) (lf 9664004112) (lf 12282159239) (lf 12282159239)) (node (lf 16980123805) (lf 119859653066816) (lf 16980123805) (lf 16980123805)) (lf 62129453998121) (lf 3506497)) (node (node (lf 270351) (lf 105563585773596) (lf 270351) (lf 270351)) (node (lf 129206509478091) (lf 138555109113976) (lf 129206509478091) (lf 129206509478091)) (lf 16443662547) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 11677319203) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 1135019264605519912) (lf 11745419407) (lf 11745419407)) (node (lf 16711950553) (lf 101165002326036) (lf 16711950553) (lf 16711950553)) (lf 16846315739)) (node (node (lf 1224996691971784716) (lf 138551552344136) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 828762948696850582) (lf 117659824472116) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 942187) (lf 7453367412465659838520) (lf 942187) (lf 942187)) (lf 3457297)) (node (node (lf 14563942537) (lf 7084369458605781860368) (lf 14563942537) (lf 14563942537)) (node (lf 17248559289) (lf 13825065032) (lf 17248559289) (lf 17248559289)) (lf 876619) (lf 3359055)) (node (node (lf 4362346513) (lf 131951865233436) (lf 4362346513) (lf 4362346513)) (node (lf 6241755205) (lf 107761266884616) (lf 6241755205) (lf 6241755205)) (lf 136905641320629) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 878300893853155356) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 12080021544) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 8560172030501967134728) (lf 131405532717255) (lf 131405532717255)) (lf 16712130743)) (node (node (lf 11476787339) (lf 1135006070465912884) (lf 11476787339) (lf 11476787339)) (node (lf 63225610018867) (lf 100067235512366) (lf 63225610018867) (lf 63225610018867)) (node (lf 1126020317460381850) (lf 127554758180906) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 974959)) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 12214403126) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258181) (lf 118760409858116) (lf 7047258181) (lf 7047258181)) (lf 3506473)) (node (node (lf 14698111115) (lf 810733698323644444) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 123158993305676) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7584211047) (lf 3408225))) (node (node (node (lf 872488965) (lf 107214061027368) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 102259413696552) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 1146892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775554793)) (node (node (lf 112710479093899) (lf 864793393975787578) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579221) (lf 7527091336166825705524) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103053766861) (lf 115461874925636) (lf 139103053766861) (lf 139103053766861)) (lf 8658034753)) (node (node (lf 12147990677) (lf 1117024662070427760) (lf 12147990677) (lf 12147990677)) (node (lf 102816351084699) (lf 131953878499386) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 9003002010946742485066) (lf 16040911047) (lf 16040911047)) (lf 3178809)) (node (node (lf 14832345243) (lf 810733699665920028) (lf 14832345243) (lf 14832345243)) (node (lf 57730333745221) (lf 9298276019115222040654) (lf 57730333745221) (lf 57730333745221)) (lf 1974385) (lf 3178861))) (node (node (node (lf 2617319431) (lf 117660831105064) (lf 2617319431) (lf 2617319431)) (node (lf 1053937981793255562) (lf 119852807815208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108004270019068054) (lf 8117477196528920117260) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445854497302812229816)) (node (node (lf 9731956871) (lf 1008911880586788928) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258007) (lf 1008905279020531764) (lf 65424633258007) (lf 65424633258007)) (node (lf 12987084341976316444704) (lf 134154915053656) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 3187075)) (node (node (lf 12416376981) (lf 95667175669776) (lf 12416376981) (lf 12416376981)) (node (lf 1135012671697354908) (lf 8855446067257749012544) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 108807751456828358694338600) (lf 3195205)) (node (node (lf 1288047087359016974) (lf 981870486714122268) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 129207314800843) (lf 9150666047623862812768) (lf 129207314800843) (lf 129207314800843)) (lf 16846315731) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 1008913530592428078) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 14630469672) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278171) (lf 101166210285606) (lf 51133398278171) (lf 51133398278171)) (lf 16846119099)) (node (node (lf 9731956877) (lf 981896882039767116) (lf 9731956877) (lf 9731956877)) (node (lf 1107986125593821334) (lf 136351522422836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990885) (lf 9002893914660080746552) (lf 1990885) (lf 1990885)) (lf 3195157)) (node (node (lf 972865490509791368) (lf 105562780467216) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 614467) (lf 15033172040) (lf 614467) (lf 614467)) (lf 16846250187) (lf 3162451)) (node (node (lf 10805813393) (lf 9150566931048665137180) (lf 10805813393) (lf 10805813393)) (node (lf 121509793849541) (lf 118756383326216) (lf 121509793849541) (lf 121509793849541)) (lf 136905641205941) (lf 1597475)))) (node (node (node (node (lf 1597573) (lf 107212853280796) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1080962874132037672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130855776895118) (lf 111059801817096) (lf 130855776895118) (lf 130855776895118)) (lf 16577781943)) (node (node (lf 13624500363) (lf 100066497462326) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 918829986596061230) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555816989) (lf 108863597101106) (lf 53332555816989) (lf 53332555816989)) (lf 2105583)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 113261912113206) (lf 16711688377) (lf 16711688377)) (node (lf 16443580645) (lf 8560262135479863541828) (lf 16443580645) (lf 16443580645)) (lf 3408175)) (node (node (lf 51129237069845) (lf 85766739132444) (lf 51129237069845) (lf 51129237069845)) (node (lf 118211393151111) (lf 8265105227498765598796) (lf 118211393151111) (lf 118211393151111)) (lf 7449927759) (lf 3514795))) (node (node (node (lf 4630618117) (lf 107214597963816) (lf 4630618117) (lf 4630618117)) (node (lf 1333122668064743432) (lf 918839882200645672) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12618104419557713788950) (lf 134149814779916) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 136905775325369)) (node (node (lf 112710479093893) (lf 963872585778118714) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387172460663054386) (lf 8264979113515059462196) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 123709890863261) (lf 111063962566726) (lf 123709890863261) (lf 123709890863261)) (lf 17249050873)) (node (node (lf 3691175955) (lf 6641530507245635469328) (lf 3691175955) (lf 3691175955)) (node (lf 12953542837) (lf 12885491776) (lf 12953542837) (lf 12953542837)) (node (lf 15503777959) (lf 134155988795496) (lf 15503777959) (lf 15503777959)) (lf 3473723)) (node (node (lf 14832378013) (lf 8043591149838238384156) (lf 14832378013) (lf 14832378013)) (node (lf 12101532535098123534344) (lf 131956025983066) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 140753663541480) (lf 3375473))) (node (node (node (lf 10134560903) (lf 131952334995496) (lf 10134560903) (lf 10134560903)) (node (lf 20133003276) (lf 138546787188776) (lf 20133003276) (lf 20133003276)) (node (lf 53332287348809) (lf 91269397528596) (lf 53332287348809) (lf 53332287348809)) (lf 2056315)) (node (node (lf 13892706443) (lf 589859) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 7896125296833490157620) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890961569) (lf 8560118003799113007142) (lf 123709890961569) (lf 123709890961569)) (lf 3350935)) (node (node (lf 14564139159) (lf 7527082309176361648144) (lf 14564139159) (lf 14564139159)) (node (lf 1581121) (lf 9298276011418640646208) (lf 1581121) (lf 1581121)) (lf 136905372803301) (lf 3342661)) (node (node (lf 1269911) (lf 112160655638556) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 7305541231908302716936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007157) (lf 3187075))) (node (node (node (lf 9740205152083120300038) (lf 864790095440904244) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12953444497) (lf 16912449576) (lf 12953444497) (lf 12953444497)) (node (lf 138003542139091) (lf 115459861659686) (lf 138003542139091) (lf 138003542139091)) (lf 14020102025499227619420)) (node (node (lf 10805715085) (lf 1080976073842098252) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 8855419039062914973748) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 8117477220718175928376) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 972878685320413320) (lf 918813493921644560) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1663171) (lf 1008926169741606984) (lf 1663171) (lf 1663171)) (lf 7584178253) (lf 3342675)) (node (node (lf 1581217) (lf 9150666010240467468316) (lf 1581217) (lf 1581217)) (node (lf 120960038027460) (lf 7231871349203642138632) (lf 120960038027460) (lf 120960038027460)) (lf 1135043461982863540) (lf 810737552788455440)))) (node (node (node (node (lf 1597575) (lf 963877533110681628) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 918834384642424872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512451469747699730) (lf 127552476479496) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 66528440295513)) (node (node (lf 1140957189) (lf 981884785264377910) (lf 1140957189) (lf 1140957189)) (node (lf 102816485367955) (lf 117659421818926) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057741) (lf 107764488110136) (lf 68725987057741) (lf 68725987057741)) (lf 140754267586798)) (node (node (lf 1243008891726479364) (lf 1008926176385433690) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1414197357163462682) (lf 136351656640566) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7986815079) (lf 118760544075846) (lf 7986815079) (lf 7986815079)) (lf 3162419)) (node (node (lf 10478164982626875817996) (lf 963856087935942684) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575395639430) (lf 9150593979034708475980) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194319) (lf 3260771))) (node (node (node (lf 13221568645) (lf 13086818344) (lf 13221568645) (lf 13221568645)) (node (lf 7181131819) (lf 1008911876090232872) (lf 7181131819) (lf 7181131819)) (node (lf 119311441748119) (lf 7305793435686459179020) (lf 119311441748119) (lf 119311441748119)) (lf 136905641238713)) (node (node (lf 918820095555379338) (lf 1080971125435793466) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443154611) (lf 7527136372163099492404) (lf 16443154611) (lf 16443154611)) (node (lf 1008927827197264028) (lf 1654858) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 17249018097)) (node (node (lf 1499287) (lf 819734300642836496) (lf 1499287) (lf 1499287)) (node (lf 16980074677) (lf 8265060184905422045248) (lf 16980074677) (lf 16980074677)) (lf 66527500754985) (lf 3375425)) (node (node (lf 14832345229) (lf 7084369465202851627036) (lf 14832345229) (lf 14832345229)) (node (lf 58829979639883) (lf 136354475212896) (lf 58829979639883) (lf 58829979639883)) (lf 7986896947) (lf 3506545))) (node (node (node (lf 13355835527) (lf 138551552344104) (lf 13355835527) (lf 13355835527)) (node (lf 1360147563759845390) (lf 981896874993221672) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1549304248486510664) (lf 108861583835156) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 16980599027)) (node (node (lf 7600842263877932630150) (lf 119859854393416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 113261777895476) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589652128) (lf 6789203553321033809962) (lf 140752589652128) (lf 140752589652128)) (lf 3326221)) (node (node (lf 12416360585) (lf 8043591143241168617488) (lf 12416360585) (lf 12416360585)) (node (lf 175930450911264) (lf 1008918473160097864) (lf 175930450911264) (lf 175930450911264)) (lf 136355080093924) (lf 3457353)) (node (node (lf 1318945) (lf 113260167282716) (lf 1318945) (lf 1318945)) (node (lf 5167996997) (lf 91268592222216) (lf 5167996997) (lf 5167996997)) (lf 13724936103172250681444) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 1008905279020367907) (lf 79174032212100) (lf 79174032212100)) (node (lf 12886327440) (lf 1080987063388209192) (lf 12886327440) (lf 12886327440)) (node (lf 138003542139035) (lf 134151559610406) (lf 138003542139035) (lf 138003542139035)) (lf 17249050869)) (node (node (lf 1812111379) (lf 1008919579315667022) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542185) (lf 9298239976024551850036) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925315) (lf 127555697705016) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 6107389979) (lf 119856431841296) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 1117015860944044104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389533773) (lf 3490135)) (node (node (lf 15101075617) (lf 864786790262095912) (lf 15101075617) (lf 15101075617)) (node (lf 990904631520952460) (lf 7231952413996934955016) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023543) (lf 107212047974416))))) (node (node (node (node (node (lf 155653) (lf 107212853018652) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 98960878764072) (lf 1400995) (lf 1400995)) (node (lf 1504245711217672206) (lf 7305793433487435923464) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 16712130803)) (node (node (lf 10403029131) (lf 1080971125033140276) (lf 10403029131) (lf 10403029131)) (node (lf 16107700368) (lf 1135043453861691432) (lf 16107700368) (lf 16107700368)) (node (lf 990912328639266970) (lf 111062083518506) (lf 990912328639266970) (lf 990912328639266970)) (lf 1056879)) (node (node (lf 10134659219) (lf 14631067738) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 8265006136212335362102) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 8560181070686570725444) (lf 1876069) (lf 1876069)) (lf 3408169)) (node (node (lf 12550627475) (lf 9150593946049359642640) (lf 12550627475) (lf 12550627475)) (node (lf 112163408068740) (lf 113263388508236) (lf 112163408068740) (lf 112163408068740)) (lf 13429788193594113032268) (lf 3244381))) (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 1080963973643681832) (lf 31338833174537) (lf 31338833174537)) (node (lf 981902380672499858) (lf 101164465455116) (lf 981902380672499858) (lf 981902380672499858)) (lf 113643749955258445950943320)) (node (node (lf 81000833945388945089052676) (lf 1116992774085738550) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929061900174174208146) (lf 138550143057966) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709890977997) (lf 134152767569976) (lf 123709890977997) (lf 123709890977997)) (lf 8658067521)) (node (node (lf 10537312403) (lf 1080987068958376032) (lf 10537312403) (lf 10537312403)) (node (lf 12550758555) (lf 12482838586) (lf 12550758555) (lf 12550758555)) (node (lf 16577798375) (lf 118760812511306) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 121506572230805) (lf 95667980976156) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745223) (lf 136353267253326) (lf 57730333745223) (lf 57730333745223)) (lf 16040911023) (lf 3260777))) (node (node (node (lf 1105927) (lf 1335336) (lf 1105927) (lf 1105927)) (node (lf 129205167022219) (lf 113254932742184) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804116066455) (lf 108861046964236) (lf 135804116066455) (lf 135804116066455)) (lf 136904835801273)) (node (node (lf 5301739535) (lf 927847087293972544) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 12080185396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 1998964) (lf 1843297) (lf 1843297)) (lf 17248821441)) (node (node (lf 14429642887) (lf 1008885487810969616) (lf 14429642887) (lf 14429642887)) (node (lf 16980025501) (lf 123158187999296) (lf 16980025501) (lf 16980025501)) (lf 66527500509225) (lf 3522881)) (node (node (lf 221207) (lf 9150449837458353291292) (lf 221207) (lf 221207)) (node (lf 113813212455051) (lf 9150593986731289870426) (lf 113813212455051) (lf 113813212455051)) (lf 16443662515) (lf 3252619))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 13825065000) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007638) (lf 134150351650836) (lf 136354476007638) (lf 136354476007638)) (lf 16846315707)) (node (node (lf 1224996691971784712) (lf 927853684363739212) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1107986675685277862) (lf 119858847760436) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 106994141370981130044981282) (lf 107764488110136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490065)) (node (node (lf 14564139169) (lf 100065222246416) (lf 14564139169) (lf 14564139169)) (node (lf 1597507) (lf 1080977167783411784) (lf 1597507) (lf 1597507)) (lf 876587) (lf 3440975)) (node (node (lf 6509830161) (lf 136349911810076) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 108860778528776) (lf 51132458639373) (lf 51132458639373)) (lf 139104664576181) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 819744752848519196) (lf 1138821) (lf 1138821)) (node (lf 30239321546759) (lf 963869282075574312) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813078204559) (lf 108860778528776) (lf 113813078204559) (lf 113813078204559)) (lf 16577880279)) (node (node (lf 13624270987) (lf 1135014320561684532) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 102266258800686) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810525) (lf 134151828045866) (lf 1810525) (lf 1810525)) (lf 1720445434587955310)) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1116992771199664182) (lf 16711622839) (lf 16711622839)) (node (lf 958565) (lf 120959433146436) (lf 958565) (lf 958565)) (lf 3522857)) (node (node (lf 14698373275) (lf 819740897712603164) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (lf 7584211023) (lf 3440993))) (node (node (node (lf 1409359877) (lf 98966985670696) (lf 1409359877) (lf 1409359877)) (node (lf 1333096278779019272) (lf 12482723880) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1761367) (lf 118756651761676) (lf 1761367) (lf 1761367)) (lf 136905775554777)) (node (node (lf 86321394720901) (lf 918841538850160698) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864371) (lf 100067638165556) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733389981) (lf 118760409858116) (lf 121510733389981) (lf 121510733389981)) (lf 8657969249)) (node (node (lf 12147925125) (lf 1135039058432458864) (lf 12147925125) (lf 12147925125)) (node (lf 138001260109979) (lf 136351925076026) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 127557442535506) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 88521223348365) (lf 7527082315773431414812) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (lf 1657395039200723048) (lf 3195245))) (node (node (node (lf 4764803079) (lf 119857706909736) (lf 4764803079) (lf 4764803079)) (node (lf 1053944578863022218) (lf 123151745351720) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108004270018969750) (lf 118756651761676) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9187586568371679461560)) (node (node (lf 11745239183) (lf 1080969474624847936) (lf 11745239183) (lf 11745239183)) (node (lf 11437512781245968695318) (lf 1080962874132201524) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1585337444088905760) (lf 127558113624156) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3219847)) (node (node (lf 14563860629) (lf 6862999522521609830416) (lf 14563860629) (lf 14563860629)) (node (lf 138551351525532) (lf 9150593972437638709312) (lf 138551351525532) (lf 138551351525532)) (lf 108807751488355205487591464) (lf 3227973)) (node (node (lf 1319067) (lf 1008892084880998428) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 9298276029010826690656) (lf 120410416439435) (lf 120410416439435)) (lf 16846315699) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 819754099167117364) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 15033172008) (lf 131403384971407) (lf 131403384971407)) (node (lf 12765696388745191374922) (lf 107763280150566) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 9298289549712696230074)) (node (node (lf 9731956873) (lf 1008918477656555596) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 108863999754296) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 972878685320429716) (lf 8265006115321614434320) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 680003) (lf 16107044936) (lf 680003) (lf 680003)) (lf 16846250155) (lf 3227987)) (node (node (lf 12953329821) (lf 9298140883638609985564) (lf 12953329821) (lf 12953329821)) (node (lf 112713566560397) (lf 120955406614536) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461493) (lf 89619861667856)))) (node (node (node (node (lf 1138823) (lf 918841536836894748) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1135006070465789992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130855776862350) (lf 115457848393736) (lf 130855776862350) (lf 130855776862350)) (lf 16577650871)) (node (node (lf 7453250302387237781643) (lf 107214598111286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 11677532206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718605901) (lf 1458226) (lf 68725718605901) (lf 68725718605901)) (lf 2056439)) (node (node (lf 14161436819) (lf 1008923977362178134) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780468) (lf 119858981978166) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15638241477) (lf 9003002007648207601732) (lf 15638241477) (lf 15638241477)) (lf 3440943)) (node (node (lf 51129505521685) (lf 918820090991149084) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035945575865442498) (lf 9150548943038434689100) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7449731119) (lf 3539297))) (node (node (node (lf 4630683653) (lf 102265520603176) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 927847081589604392) (lf 1400875) (lf 1400875)) (node (lf 12618104419557713690646) (lf 93467883945996) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 141303956283625)) (node (node (lf 702640716170477700) (lf 1008908582051905594) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416622771) (lf 8855274923874838855732) (lf 12416622771) (lf 12416622771)) (node (lf 139103322218653) (lf 1622086) (lf 139103322218653) (lf 139103322218653)) (lf 17249050865)) (node (node (lf 5838921751) (lf 702640711539064848) (lf 5838921751) (lf 5838921751)) (node (lf 12953542813) (lf 1080969471201968192) (lf 12953542813) (lf 12953542813)) (lf 9076870068535266164902) (lf 3506491)) (node (node (lf 10537312397) (lf 8264952078723155656732) (lf 10537312397) (lf 10537312397)) (node (lf 12101532535098123517960) (lf 136354072559706) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1990771) (lf 3441009))) (node (node (node (lf 11208302727) (lf 131954482479144) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 927853678659469352) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 97866467393556) (lf 66526963769431) (lf 66526963769431)) (lf 8389615707)) (node (node (lf 11745222791) (lf 1335368) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 8265060178308352278580) (lf 135802102669491) (lf 135802102669491)) (node (lf 140752589652184) (lf 9002839861568947552294) (lf 140752589652184) (lf 140752589652184)) (lf 3211529)) (node (node (lf 10805747849) (lf 7600869285471334072336) (lf 10805747849) (lf 10805747849)) (node (lf 175926222979104) (lf 927853678659469384) (lf 175926222979104) (lf 175926222979104)) (lf 1117024664621465828) (lf 3162439)) (node (node (lf 1269903) (lf 8043699236229295472668) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 76974940848136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727597867123) (lf 3219847))) (node (node (node (lf 9740205152083120300036) (lf 107214463893556) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174817455) (lf 1008923970718318632) (lf 16174817455) (lf 16174817455)) (node (lf 121510733439131) (lf 118758396592166) (lf 121510733439131) (lf 121510733439131)) (lf 139105067245789)) (node (node (lf 10805715081) (lf 13826023502) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558569) (lf 9298140896832749518900) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 115461069619256) (lf 1892547) (lf 1892547)) (lf 3473693)) (node (node (lf 1269787) (lf 9664266256) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 1080983764853276744) (lf 1728707) (lf 1728707)) (lf 925803) (lf 3359063)) (node (node (lf 1843361) (lf 9298275991627431346204) (lf 1843361) (lf 1843361)) (node (lf 990904631520952460) (lf 7305658325498614562824) (lf 990904631520952460) (lf 990904631520952460)) (lf 1117027414004498612) (lf 819744752043212816)))) (node (node (node (node (lf 1204363) (lf 1008895937198424092) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 927841584031383592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12470512453668770955282) (lf 8560262102494514708488) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 66528306077785)) (node (node (lf 1946296333) (lf 1008906383028650038) (lf 1946296333) (lf 1946296333)) (node (lf 133603213631667) (lf 119858445107246) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555702301) (lf 108863999754296) (lf 53332555702301) (lf 53332555702301)) (lf 2105473)) (node (node (lf 1243022086335799314) (lf 1080983768276009050) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1414197357163397146) (lf 138550679928886) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7047274567) (lf 120959567364166) (lf 7047274567) (lf 7047274567)) (lf 3309875)) (node (node (lf 10478164980977407000588) (lf 1008892084880736284) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486466157489704943750) (lf 9298167931624653324364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194287) (lf 3309923))) (node (node (node (lf 10000375941) (lf 112161125400616) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 1080969471201902632) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804250415303) (lf 7453367388276404027404) (lf 135804250415303) (lf 135804250415303)) (lf 136905641107641)) (node (node (lf 918820095354028164) (lf 1116994973108994106) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 105565196386356) (lf 134702322573461) (lf 134702322573461)) (node (lf 1135030266232520860) (lf 1720402) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018081)) (node (node (lf 1761431) (lf 864770297587630096) (lf 1761431) (lf 1761431)) (node (lf 16980074653) (lf 9150503900445091135552) (lf 16980074653) (lf 16980074653)) (lf 62129454227497) (lf 3408193)) (node (node (lf 8117288054694580748428) (lf 100066027552796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291179273090748661770) (lf 138553498501216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7718199347) (lf 3539313))) (node (node (node (lf 11208417415) (lf 878300895061114926) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 1008918473160097832) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930391) (lf 1212436) (lf 136904298930391) (lf 136904298930391)) (lf 16980599019)) (node (node (lf 1187857) (lf 123158389325896) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 8043708256622689763380) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589619360) (lf 101167015591986) (lf 140752589619360) (lf 140752589619360)) (lf 3375377)) (node (node (lf 14563844233) (lf 8264952072126085890064) (lf 14563844233) (lf 14563844233)) (node (lf 1581241) (lf 1080976068271767624) (lf 1581241) (lf 1581241)) (lf 136355549880550) (lf 3539273)) (node (node (lf 2214830097) (lf 117658213859356) (lf 2214830097) (lf 2214830097)) (node (lf 42336231399437) (lf 93467615510536) (lf 42336231399437) (lf 42336231399437)) (lf 13724918087124272316468) (lf 3441021))) (node (node (node (lf 1138699) (lf 1008905283517022260) (lf 1138699) (lf 1138699)) (node (lf 16107700398) (lf 1117015860944044072) (lf 16107700398) (lf 16107700398)) (node (lf 138003407855819) (lf 97867943788586) (lf 138003407855819) (lf 138003407855819)) (lf 17249050845)) (node (node (lf 3422724115) (lf 1080977173353726030) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 864791188845625398) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 134152767569976) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 10537361555) (lf 123154966773776) (lf 10537361555) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 1135030259721961544) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1024113) (lf 3277145)) (node (node (lf 319523) (lf 95662343831592) (lf 319523) (lf 319523)) (node (lf 120960037978252) (lf 7305739390291907379208) (lf 120960037978252) (lf 120960037978252)) (lf 8121147479) (lf 918841536031588368))))) (node (node (node (node (node (lf 155655) (lf 878297595318222876) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 918833285130780712) (lf 1466531) (lf 1466531)) (node (lf 1504262753983479822) (lf 107761266884616) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16712130791)) (node (node (lf 11476770955) (lf 1135006070465789987) (lf 11476770955) (lf 11476770955)) (node (lf 32439284441139) (lf 98967723868206) (lf 32439284441139) (lf 32439284441139)) (node (lf 1126020867820241050) (lf 1392682) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1007735)) (node (node (lf 10403094675) (lf 14631329882) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 9150449851752004452406) (lf 136901614297269) (lf 136901614297269)) (node (lf 860261) (lf 111063828348996) (lf 860261) (lf 860261)) (lf 3424553)) (node (node (lf 14698111123) (lf 9298275985030361579536) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878448541828) (lf 117661435084876) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1957999) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 1134996726765027356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1116992771199516712) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089988771729391762) (lf 107761535320076) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 113643749955258445950812216)) (node (node (lf 86321394720907) (lf 1135007172595253302) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 9150593962542034059310) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 108864805060676) (lf 139103322218715) (lf 139103322218715)) (lf 8658034801)) (node (node (lf 12147925139) (lf 1117015865977405536) (lf 12147925139) (lf 12147925139)) (node (lf 16845856939) (lf 1080966172667084858) (lf 16845856939) (lf 16845856939)) (node (lf 15638257863) (lf 127556905664586) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 10537361549) (lf 6862999529118679597084) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964745) (lf 138552290541646) (lf 48933166964745) (lf 48933166964745)) (lf 16040714415) (lf 3309929))) (node (node (node (lf 1006706695) (lf 1597480) (lf 1006706695) (lf 1006706695)) (node (lf 837765199679471754) (lf 589864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108004270019068102) (lf 8560181039900245147660) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445854497302812360920)) (node (node (lf 5301985295) (lf 12886237248) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 963869282075738164) (lf 1499191) (lf 1499191)) (node (lf 1585337444088905816) (lf 134154512400466) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 9482761497348356702400)) (node (node (lf 14429905047) (lf 1116971880478474256) (lf 14429905047) (lf 14429905047)) (node (lf 105565599989916) (lf 131954281152576) (lf 105565599989916) (lf 105565599989916)) (lf 108807751488355205487820872) (lf 3547567)) (node (node (lf 221199) (lf 918820090991411228) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 9298167939321234718810) (lf 129207314784459) (lf 129207314784459)) (lf 16577880275) (lf 3277175))) (node (node (node (lf 40134925950981) (lf 11677491246) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040452239) (lf 1117005965339246632) (lf 16040452239) (lf 16040452239)) (node (lf 1794139) (lf 93469628776486) (lf 1794139) (lf 1794139)) (lf 16846250203)) (node (node (lf 1224996691971768328) (lf 927853686511222860) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1107986675685277846) (lf 123157382692916) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892581) (lf 8117450199120411656248) (lf 1892581) (lf 1892581)) (lf 3522833)) (node (node (lf 14564139145) (lf 8264961079325340647440) (lf 14564139145) (lf 14564139145)) (node (lf 565315) (lf 14362001480) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3457359)) (node (node (lf 6510092321) (lf 138548935098396) (lf 6510092321) (lf 6510092321)) (node (lf 5167947789) (lf 1114120) (lf 5167947789) (lf 5167947789)) (lf 139104933028069) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 878301993364799516) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 981883680853491752) (lf 56628540153895) (lf 56628540153895)) (node (lf 130855776895174) (lf 7969885227341442498568) (lf 130855776895174) (lf 130855776895174)) (lf 16577880247)) (node (node (lf 11476885643) (lf 837769597188259894) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 105564793733166) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555817037) (lf 101167015591986) (lf 53332555817037) (lf 53332555817037)) (lf 2105595)) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 112162400469046) (lf 12953526453) (lf 12953526453)) (node (lf 827461) (lf 127556503011396) (lf 827461) (lf 827461)) (lf 3391789)) (node (node (lf 8043618171440365453450) (lf 837755296490520604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 136353133035596) (lf 47834058006599) (lf 47834058006599)) (lf 7584210991) (lf 3473761))) (node (node (node (lf 4630585349) (lf 107214463729704) (lf 4630585349) (lf 4630585349)) (node (lf 1333122667058085896) (lf 1116994970222805032) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48934106587207) (lf 120955675049996) (lf 48934106587207) (lf 48934106587207)) (lf 136905775456473)) (node (node (lf 112709673787525) (lf 927843788759089210) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 7896026217641687826484) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 127556503011396) (lf 139103053766813) (lf 139103053766813)) (lf 8657969217)) (node (node (lf 810733704834072708) (lf 1135043458626453624) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260044443) (lf 138550948364346) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 127557845188696) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 10805813397) (lf 7600869292068403839004) (lf 10805813397) (lf 10805813397)) (node (lf 57729259970569) (lf 136353804124246) (lf 57729259970569) (lf 57729259970569)) (lf 16175194345) (lf 3244397))) (node (node (node (lf 4765048839) (lf 123156241842216) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 131948912115752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108003719927611542) (lf 120955675049996) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445854497302006923448)) (node (node (lf 13892722831) (lf 1135012670153392192) (lf 13892722831) (lf 13892722831)) (node (lf 11437512781245968597014) (lf 7600977391653600460852) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1585337444088872992) (lf 134155988795496) (lf 1585337444088872992) (lf 1585337444088872992)) (lf 3285391)) (node (node (lf 12416376969) (lf 7084360451406527102992) (lf 12416376969) (lf 12416376969)) (node (lf 138550948823196) (lf 9298167925027583557696) (lf 138550948823196) (lf 138550948823196)) (lf 108807751488355205353373736) (lf 3260741)) (node (node (lf 1319063) (lf 1080949679992668188) (lf 1319063) (lf 1319063)) (node (lf 8634058124478226456770) (lf 76974940848136) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16309182643) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 878301994975412276) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 16107044904) (lf 131403384938639) (lf 131403384938639)) (node (lf 12765696388745191309338) (lf 108862791794726) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2072701)) (node (node (lf 88520417976457) (lf 1008918479804039244) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558581) (lf 8265105214304626065460) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876131) (lf 8560181064089500958776) (lf 1876131) (lf 1876131)) (lf 3326229)) (node (node (lf 972878684649324680) (lf 9150449830861283524624) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1614019) (lf 16643981384) (lf 1614019) (lf 1614019)) (lf 15772246187) (lf 3277139)) (node (node (lf 15100813469) (lf 9150593952646429409308) (lf 15100813469) (lf 15100813469)) (node (lf 121509793849485) (lf 127552476479496) (lf 121509793849485) (lf 121509793849485)) (lf 1135043461982863588) (lf 107212047712272)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 864791188308672552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071970524325265550) (lf 118756383326216) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9150697582724241866934)) (node (node (lf 1155085) (lf 927841589735833654) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 112161863598126) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398229021) (lf 118759201898546) (lf 51133398229021) (lf 51133398229021)) (lf 2056431)) (node (node (lf 7748434236364146507923) (lf 1117010368419266646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 111063962566726) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 10477894764999764770828) (lf 927827290380107804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 963883583311200390) (lf 8265123241897275113548) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175194347) (lf 3162467))) (node (node (node (lf 9463472261) (lf 105564055535656) (lf 9463472261) (lf 9463472261)) (node (lf 3959808043) (lf 12885426216) (lf 3959808043) (lf 3959808043)) (node (lf 119311441748167) (lf 101164465455116) (lf 119311441748167) (lf 119311441748167)) (lf 141303956283609)) (node (node (lf 7526974222789667537028) (lf 1008913531397734458) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740181) (lf 9297996781644673400884) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103053652125) (lf 127556637229126) (lf 139103053652125) (lf 139103053652125)) (lf 17249050849)) (node (node (lf 1237139) (lf 85771570872336) (lf 1237139) (lf 1237139)) (node (lf 16980123835) (lf 1116998268757803072) (lf 16980123835) (lf 16980123835)) (lf 1908841) (lf 3522875)) (node (node (lf 121506572181645) (lf 8855247889082935050268) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 138553095848026) (lf 1663051) (lf 1663051)) (lf 7852679251) (lf 3457393))) (node (node (node (lf 13355786375) (lf 136350381572136) (lf 13355786375) (lf 13355786375)) (node (lf 1360112928808026126) (lf 13690830888) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 66526426882121) (lf 101165002326036) (lf 66526426882121) (lf 66526426882121)) (lf 8389615675)) (node (node (lf 13892706439) (lf 1597512) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 8855355988668131672116) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709823844512) (lf 108862791794726) (lf 123709823844512) (lf 123709823844512)) (lf 3293449)) (node (node (lf 12416458901) (lf 98965710602256) (lf 12416458901) (lf 12416458901)) (node (lf 175930450911288) (lf 13690830920) (lf 175930450911288) (lf 175930450911288)) (lf 1117024664621465828) (lf 3260743)) (node (node (lf 1237135) (lf 8265060165114212745244) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 8559919828922833928200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727597867109) (lf 3375485))) (node (node (node (lf 9731907719) (lf 927840490224205876) (lf 9731907719) (lf 9731907719)) (node (lf 16174669969) (lf 1117010363385823272) (lf 16174669969) (lf 16174669969)) (node (lf 138003542139083) (lf 120957419880486) (lf 138003542139083) (lf 138003542139083)) (lf 16980599029)) (node (node (lf 720655664502898824) (lf 981897979403911246) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023607) (lf 8855446060660679245876) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 118759604551736) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 3959660571) (lf 112159850332176) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1135026961187029064) (lf 1613893) (lf 1613893)) (lf 8389484621) (lf 3424599)) (node (node (lf 12953329809) (lf 810743593928343592) (lf 12953329809) (lf 12953329809)) (node (lf 112713499443340) (lf 8560036922513145774088) (lf 112713499443340) (lf 112713499443340)) (lf 1135041812513980596) (lf 878301992559493136)))) (node (node (node (node (lf 1335435) (lf 1008913529384468508) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 12214255656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605361377491) (lf 91268860657676) (lf 133605361377491) (lf 133605361377491)) (lf 66528306077753)) (node (node (lf 42333143965709) (lf 1008913531129298998) (lf 42333143965709) (lf 42333143965709)) (node (lf 6863008549520194945170) (lf 123156980039726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057693) (lf 1507384) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577)) (node (node (lf 1243022085866012676) (lf 1080983770423492698) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12550824107) (lf 8855401025763917086774) (lf 12550824107) (lf 12550824107)) (node (lf 7047274535) (lf 127556637229126) (lf 7047274535) (lf 7047274535)) (lf 3326259)) (node (node (lf 10478164982626875768844) (lf 1080949679992406044) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 48933166964805) (lf 9150666036628746534988) (lf 48933166964805) (lf 48933166964805)) (lf 16040943823) (lf 3342691))) (node (node (node (lf 13221601413) (lf 112163272884264) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 1116998268757737512) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441649815) (lf 107761535320076) (lf 119311441649815) (lf 119311441649815)) (lf 141303956185305)) (node (node (lf 918820095555379332) (lf 1135014320964337722) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622741) (lf 8265006135112823734324) (lf 12416622741) (lf 12416622741)) (node (lf 9298167940976811278492) (lf 1769560) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17249018049)) (node (node (lf 12282159251) (lf 79169669365776) (lf 12282159251) (lf 12282159251)) (node (lf 12953493661) (lf 113262583201856) (lf 12953493661) (lf 12953493661)) (lf 66528037642313) (lf 3440961)) (node (node (lf 270363) (lf 9150404801462079504412) (lf 270363) (lf 270363)) (node (lf 99740291233316286277107722) (lf 136355548954736) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16577896691) (lf 3178869))) (node (node (node (lf 13355901063) (lf 107214061240366) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 1080976068271767592) (lf 11745452175) (lf 11745452175)) (node (lf 15101272279) (lf 118757188632596) (lf 15101272279) (lf 15101272279)) (lf 16980599003)) (node (node (lf 10035172900632860393480) (lf 131954482479176) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 8855364995867386429492) (lf 135801968418967) (lf 135801968418967)) (node (lf 843877) (lf 134152364916786) (lf 843877) (lf 843877)) (lf 3408145)) (node (node (lf 14564139157) (lf 8855247882485865283600) (lf 14564139157) (lf 14564139157)) (node (lf 1581217) (lf 1117004865827602504) (lf 1581217) (lf 1581217)) (lf 136355549880548) (lf 3162443)) (node (node (lf 4362346525) (lf 119857237147676) (lf 4362346525) (lf 4362346525)) (node (lf 6241755211) (lf 97865662087176) (lf 6241755211) (lf 6241755211)) (lf 13724936101522781798452) (lf 3359103))) (node (node (node (lf 2885787659) (lf 1008905279020490804) (lf 2885787659) (lf 2885787659)) (node (lf 16107552912) (lf 1135030259721961512) (lf 16107552912) (lf 16107552912)) (node (lf 138003407855771) (lf 101166478721066) (lf 138003407855771) (lf 138003407855771)) (lf 16980549853)) (node (node (lf 5570207763) (lf 1135020368882270286) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 7527136373262611120182) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990851) (lf 9003056044246666379320) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 10537361547) (lf 131951059927056) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 1117024657037197384) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 925773) (lf 3359067)) (node (node (lf 352291) (lf 11677319208) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 101164197019656) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 10939924496))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810737553593761820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 927840484519739432) (lf 1368103) (lf 1368103)) (node (lf 1504262753983447054) (lf 7969876220142187741192) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 16712130775)) (node (node (lf 13624254603) (lf 1135006073083625524) (lf 13624254603) (lf 13624254603)) (node (lf 30240126951443) (lf 7084369475098456277038) (lf 30240126951443) (lf 30240126951443)) (node (lf 1126020867820175514) (lf 118758665027626) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1007727)) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 918834384642572342) (lf 12953526455) (lf 12953526455)) (node (lf 7852597349) (lf 8117477227315245695044) (lf 7852597349) (lf 7852597349)) (lf 3457321)) (node (node (lf 12550627467) (lf 783712100156768284) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 119860458373196) (lf 125357547602052) (lf 125357547602052)) (lf 7584211051) (lf 3375457))) (node (node (node (lf 1089541) (lf 1135014318951071772) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 1135007169977434152) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970752647314) (lf 108861046964236) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 113643749955258445145505848)) (node (node (lf 112709673787531) (lf 1135014320695902262) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 123709890977949) (lf 1605700) (lf 123709890977949) (lf 123709890977949)) (lf 8658034785)) (node (node (lf 10537312389) (lf 1135030264486920288) (lf 10537312389) (lf 10537312389)) (node (lf 16845856923) (lf 112162668904506) (lf 16845856923) (lf 16845856923)) (node (lf 15638257831) (lf 134153975529546) (lf 15638257831) (lf 15638257831)) (lf 3473719)) (node (node (lf 121506572230797) (lf 7084360458003596869660) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 9150593980134220103758) (lf 57729259986953) (lf 57729259986953)) (lf 8855513644349823500462) (lf 3342697))) (node (node (node (lf 1543577607) (lf 117658683621416) (lf 1543577607) (lf 1543577607)) (node (lf 1053944579064422562) (lf 117653516124200) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 972895731106496662) (lf 111060070252556) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445854497302812360888)) (node (node (lf 9731956875) (lf 13087801408) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 981883680853655604) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585320401323098144) (lf 127557845188696) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3162371)) (node (node (lf 10134659209) (lf 6641611572038928285712) (lf 10134659209) (lf 10134659209)) (node (lf 138551351525556) (lf 136352327729216) (lf 138551351525556) (lf 138551351525556)) (lf 108807456308923179341512744) (lf 3178821)) (node (node (lf 188431) (lf 10469572636) (lf 188431) (lf 188431)) (node (lf 120410282221707) (lf 9298276025712291807322) (lf 120410282221707) (lf 120410282221707)) (lf 16577880243) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 13087653934) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 14362001448) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 97867675353126) (lf 51133398278219) (lf 51133398278219)) (lf 16846250171)) (node (node (lf 79724190736521) (lf 13691805772) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986675685179542) (lf 131953475846196) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925349) (lf 8560172056890246201400) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 828750302433935496) (lf 7084387473004291375120) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 581699) (lf 14630469704) (lf 581699) (lf 581699)) (lf 16040943787) (lf 3490127)) (node (node (lf 1319069) (lf 8265123215508996046876) (lf 1319069) (lf 1319069)) (node (lf 6241755149) (lf 115457848393736) (lf 6241755149) (lf 6241755149)) (lf 139104933028021) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 878304192388087836) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 1008905279020367912) (lf 56628540137479) (lf 56628540137479)) (node (lf 113813011087502) (lf 8560181037701221892104) (lf 113813011087502) (lf 113813011087502)) (lf 16577781975)) (node (node (lf 13624369291) (lf 864791194952532022) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 9150449847353957941294) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725987057755) (lf 107764085456946) (lf 68725987057755) (lf 68725987057755)) (lf 2105591)) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 9150503894947532996662) (lf 16711622837) (lf 16711622837)) (node (lf 7852564549) (lf 134153572876356) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 1286173) (lf 864776894657396764) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 138552156323916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449960527) (lf 3490145))) (node (node (node (lf 1409392645) (lf 100066497314856) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 105557948629032) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 65426915254343) (lf 127552744914956) (lf 65426915254343) (lf 65426915254343)) (lf 136905775456441)) (node (node (lf 112710479126669) (lf 13087752250) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864341) (lf 837768491569725492) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218701) (lf 134153572876356) (lf 139103322218701) (lf 139103322218701)) (lf 8657838145)) (node (node (lf 1237015) (lf 702640709391581200) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 918839882200711232) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577781927) (lf 134154915053656) (lf 16577781927) (lf 16577781927)) (lf 3440955)) (node (node (lf 10805813389) (lf 98966515908636) (lf 10805813389) (lf 10805813389)) (node (lf 57730333745161) (lf 123159932829786) (lf 57730333745161) (lf 57730333745161)) (lf 17248952553) (lf 3285391))) (node (node (node (lf 9597689991) (lf 123158389325864) (lf 9597689991) (lf 9597689991)) (node (lf 352269) (lf 136347495497768) (lf 352269) (lf 352269)) (node (lf 1777753) (lf 127552744914956) (lf 1777753) (lf 1777753)) (lf 9445854496202495295672)) (node (node (lf 11745222795) (lf 113262784528456) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 112162266251316) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345474265) (lf 101166210285606) (lf 141302345474265) (lf 141302345474265)) (lf 3293443)) (node (node (lf 14563860617) (lf 810727102596153360) (lf 14563860617) (lf 14563860617)) (node (lf 138551351476380) (lf 9150666030031676768320) (lf 138551351476380) (lf 138551351476380)) (lf 136905372803303) (lf 3293509)) (node (node (lf 1319055) (lf 1134992876326420508) (lf 1319055) (lf 1319055)) (node (lf 8043708269824413548682) (lf 7231754255613330292744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9224480056519836713138) (lf 3539321))) (node (node (node (lf 9740205152082650513412) (lf 837768497676632116) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071952929991475342) (lf 16643981352) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733439179) (lf 1359910) (lf 121510733439179) (lf 121510733439179)) (lf 8389566557)) (node (node (lf 9731940489) (lf 1080976071694614604) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813353) (lf 9298122882434240004148) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925351) (lf 111063023042616) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 972878685320429704) (lf 9298023783451228373008) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1630403) (lf 16912449608) (lf 1630403) (lf 1630403)) (lf 1126030764498567338) (lf 3293523)) (node (node (lf 1319057) (lf 9298167905236374257692) (lf 1319057) (lf 1319057)) (node (lf 121509793800333) (lf 134149546344456) (lf 121509793800333) (lf 121509793800333)) (lf 9298276040563618513076) (lf 878297594512916496)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 100060390408232) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 120955406614536) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 42333143932939) (lf 13087719478) (lf 42333143932939) (lf 42333143932939)) (node (lf 133602945179827) (lf 113261375242286) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605853) (lf 127555295051826) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 1220629) (lf 1008926174237950042) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 131953610063926) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 134155989721284) (lf 115462009143366) (lf 134155989721284) (lf 134155989721284)) (lf 3522863)) (node (node (lf 10478164982626875818004) (lf 10469310492) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035941177349128326) (lf 9298140910026889052236) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194343) (lf 3195235))) (node (node (node (lf 10000343173) (lf 10939334696) (lf 10000343173) (lf 10000343173)) (node (lf 3959775243) (lf 981890277923356712) (lf 3959775243) (lf 3959775243)) (node (lf 135804250415315) (lf 8560117989505461846028) (lf 135804250415315) (lf 135804250415315)) (lf 136905641238745)) (node (node (lf 918813498284261508) (lf 1080966176089964602) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170901) (lf 864790089333997620) (lf 12148170901) (lf 12148170901)) (node (lf 1135030266232520908) (lf 134153707094086) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17249050817)) (node (node (lf 1237127) (lf 810727101253877776) (lf 1237127) (lf 1237127)) (node (lf 12550840477) (lf 112163071557696) (lf 12550840477) (lf 12550840477)) (lf 66528037642343) (lf 3350935)) (node (node (lf 14832345237) (lf 9297969746852769595420) (lf 14832345237) (lf 14832345237)) (node (lf 50033081294923) (lf 131956428636256) (lf 50033081294923) (lf 50033081294923)) (lf 7852679219) (lf 3482023))) (node (node (node (lf 11208351879) (lf 138549404860456) (lf 11208351879) (lf 11208351879)) (node (lf 1360147563759878158) (lf 963882476215304232) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 66526963769417) (lf 107762072190996) (lf 66526963769417) (lf 66526963769417)) (lf 8255135803)) (node (node (lf 13892968591) (lf 117660831105096) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 9298077846437966217268) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214430691488) (lf 127554489745446) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3326217)) (node (node (lf 14563942549) (lf 7896017190651223769104) (lf 14563942549) (lf 14563942549)) (node (lf 1441222253865271328) (lf 963882476215304264) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 131957033582820) (lf 3424585)) (node (node (lf 87971266216078) (lf 9298077833243826683932) (lf 87971266216078) (lf 87971266216078)) (node (lf 1679437) (lf 81372987424776) (lf 1679437) (lf 1679437)) (lf 68727597867061) (lf 3391869))) (node (node (node (lf 9731907717) (lf 13087703092) (lf 9731907717) (lf 9731907717)) (node (lf 16174817425) (lf 1008926169741606952) (lf 16174817425) (lf 16174817425)) (node (lf 121510733373595) (lf 127554489745446) (lf 121510733373595) (lf 121510733373595)) (lf 16980599005)) (node (node (lf 1543675923) (lf 1008919577168183374) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 9298167918430513791028) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990891) (lf 120958627840056) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 6107144219) (lf 113259361976336) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512800755778) (lf 1080987063388209224) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 925797) (lf 3473751)) (node (node (lf 15100813457) (lf 819750793317302312) (lf 15100813457) (lf 15100813457)) (node (lf 120960038027404) (lf 6789203534629336137736) (lf 120960038027404) (lf 120960038027404)) (lf 1135043461982748852) (lf 864770297789153296)))) (node (node (node (node (lf 1597579) (lf 1080953531236483100) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 963870381587218472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605092909203) (lf 93467883945996) (lf 133605092909203) (lf 133605092909203)) (lf 66528305946681)) (node (node (lf 5167521805) (lf 1080963977066709046) (lf 5167521805) (lf 5167521805)) (node (lf 8929061901273753084066) (lf 131953073193006) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718491165) (lf 118759604551736) (lf 68725718491165) (lf 68725718491165)) (lf 8658067569)) (node (node (lf 10182836931262867980292) (lf 1135026963804553306) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824091) (lf 9150449853951027707962) (lf 12550824091) (lf 12550824091)) (node (lf 6912794663) (lf 134153707094086) (lf 6912794663) (lf 6912794663)) (lf 3375413)) (node (node (lf 86322065875085) (lf 1116978477548240924) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 117661569302606) (lf 57729259987013) (lf 57729259987013)) (lf 16040943791) (lf 3178857))) (node (node (node (lf 13221666949) (lf 113260637044776) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 1135012667535654952) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 8117450174931155845132) (lf 118211661586583) (lf 118211661586583)) (lf 141303956185273)) (node (node (lf 1171471) (lf 918839888039215168) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 8855301945472603127860) (lf 16443187381) (lf 16443187381)) (node (lf 1135028616763637916) (lf 1802332) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17248952545)) (node (node (lf 14429642899) (lf 918813493921382416) (lf 14429642899) (lf 14429642899)) (node (lf 16980123829) (lf 9150512907644345892928) (lf 16980123829) (lf 16980123829)) (lf 66528037642281) (lf 3473729)) (node (node (lf 270359) (lf 102265050841116) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 138554572243056) (lf 120410416455883) (lf 120410416455883)) (lf 16846332147) (lf 3277173))) (node (node (node (lf 13356032135) (lf 918841538044854318) (lf 13356032135) (lf 13356032135)) (node (lf 16040452267) (lf 1117004865827602472) (lf 16040452267) (lf 16040452267)) (node (lf 16711885015) (lf 127553281785876) (lf 16711885015) (lf 16711885015)) (lf 16980598971)) (node (node (lf 1224988445433233416) (lf 136352529055816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 9298086853637220974644) (lf 135801968320663) (lf 135801968320663)) (node (lf 876647) (lf 7305793459875714990136) (lf 876647) (lf 876647)) (lf 3440913)) (node (node (lf 12416458889) (lf 9297969740255699828752) (lf 12416458889) (lf 12416458889)) (node (lf 2105537) (lf 1135019264605519944) (lf 2105537) (lf 2105537)) (lf 1925227) (lf 3244363)) (node (node (lf 6509830173) (lf 123155772080156) (lf 6509830173) (lf 6509830173)) (node (lf 5167996941) (lf 101164197019656) (lf 5167996941) (lf 5167996941)) (lf 139104933028083) (lf 3383707))) (node (node (node (lf 5033271307) (lf 1008913530995081268) (lf 5033271307) (lf 5033271307)) (node (lf 131954281660560) (lf 1117024657037197352) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407790235) (lf 107763548586026) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609606975708)) (node (node (lf 5570256915) (lf 14362632278) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023593) (lf 7600923349557583544374) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990819) (lf 108864805060676) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 12550643867) (lf 136349106503696) (lf 12550643867) (lf 12550643867)) (node (lf 125907840311429) (lf 1135039055815114824) (lf 125907840311429) (lf 125907840311429)) (lf 1024101) (lf 3391835)) (node (node (lf 417827) (lf 819754091852234792) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 8560117987306438590472) (lf 61028197556295) (lf 61028197556295)) (lf 7986667575) (lf 13087408144))))))
set_option maxRecDepth 524288 in
private def p27576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e3cb84e28f2b1e5427146fd8f3a138a37dc79b09c5072637e81c88df31bec0e446cf8df20722003c6cf000d1b1e36380069caf0fec1e943bd86d20ef220dc36b0835392e1018e4a9c73079471c438786da0e1a70bc2011c2d38761018e1c9bc7078c6f14d338d5e34ca6e5c3711b9536be1b88dae9af30d946bc4dbb86e236ea6cac3671b290e161b683849ae70db46b94e558a26357a6a5c4ad1a95091610182448493080c12442478406091a69ac3711a690e061b6838087ab0dc41ea43cf86e20f3a1e6c37107990ad610282b488430dcc210421f8402087a10dc2010435088610082208497080c125429d840a0a72150c205054110a61b9842888470dcc2114219840208621ccc36f07310a9610282a4853f081414f42a3840a0a8a126c20304990e6e1b7839a872f0dbc1cb439386de0e4a1cac36f07290f461b883d087a70dc41e9442786e6109a6a1c5991a8534ee1b88d3a9c870dbc7214e3d861638f2703c2031c0d365e1028d969ad308046b44df19be20dea729c0fd1c451bae3c286eb0239155628885551ca313c42f747058f961c12710c13b1c4205a23bcc7910ef11c963e587248f3f1e7c1484e4f8e9e1f02726c0fb1c45392e12e8089049139266fa87c09c8f015c720821c9c8b14bc293864684db1a6413681d69c87017c298839a8cb3081432f86590549390606980cf00490dee1b2837a9c7f13cc00c821c9c7b182471dc13905c938e635784c8884b0dcc212419782ea065a71bc189018e075a37bc7450ded387e0f28e1e9c6b07bc0b3438780720e1a719c5270ab138c62cb85950a0138be09c82e09c5b05ec0124e2b8f161f263e587c89c53096c1234e2784c616b413d4e258d1e1a4c33f4e2386ca00cc08e8df106f510962e684249c43351470b860f0895109608984249c3f1abc2648da706b138761b8856d0a01386e01d8d6e9c33072c0e881669c2f014c10f4e158a5e14ac34c429183fe0a42709c1e702cd38461b981090849366e3598d9a9c1f0dcc21247a580de1b563d287850da938360f7816e9c1704e41734db186de14941cb475d8402149c10d470f818216343558db10b561d743874e0981820962703c56d0122092a702c69d0bae19c2690c5090a9134462d1859f0a01340635f84da989325c404d89c4987f30fc68883a71a0130fe1d683a11a4130ee61d8c4907b230fa624c3dd187731241f08c3a9c071a4c346864c9c0304ec2244dff8b7e170c1974dfd806237e26fdc1cb03a205a26fcc50d06f91d3e3c2874e9bef072c0e8816e9beb1e143754df38b5e16b434c4df18ea21bb639b86ec9bdf13bc278866a9a8b14c46a24ded819a10426f5c6c309b137a62c680c104ad379e35081e506b1379635183569bc71aac2654de18e321b9a6efcdbd0d621a626edc6c31bb518fe317863f0d313776137808b01ae0f4238cc7d10e31376e0fc84da9bb3033407a4dd79932088c63541718a161434687416d82da07340b84dd5805a0de46e9c06b1ba31b4c3a44dcf805a0de26e6cd0907ca312a6e5c18102fa0f3a6e4cd51004a05ec0eb4dc78e7237163ef870e9b871e24378c7d90de137060f88dbf827605ba6dec65b0cb2140205ec5650b4d02e605c800b01790876100821c9b77021c1e84d4584023512623cc471b6a3412623c3d907ca311a608cc0507b230426dcc5110c7215526dbc1c501c136d61ef83d9187936ce2c685aa9b63163410482589ac3035c6b04daf810e0f4a5e9cc0507ca2f4a6d6c3e107ce30f2685cc4d07ca342a6d5c1e51a6636a62658da78e821e3e3c8878e9b4b0bcc6994da38076040c0124da1827207c4183816e9b3f195c0bc83189b3b199c6cdc5950d3136663348698870b00fc1c24d978b9a044c1504d958a3e01341c747d383de03d2369c7d30da5364e01d81b302593646025806e8c9f197c34c464b8c9e1a3c3254d8f8d6619fa6c6c65d0cfd362e33785dc9b1300d407780b69b0f079c0b541ab8166067c0d581d69b0b1d2c3d6c7c30f59360e2d4827c81db06bc07680b28d9b1b343df85dc9b03184c0a282e49aff004c00580789afb007c00583869af7054c0a381d69af3143c019837c823f03f408f4d778c2605142244d758c5218cc34c4d73807a0e126b8c65d090935be04280b29adb080c5ed4d6b8c5a18f434c4d6386e2358a6b4c52705aa016c10f4d6782aa35960a481d69ac715b404883d0820b021412d82488207041408181d68f3f1c643e887bc8dff1e7c37f4d618b4a10426aec5a508290e0e1b683829a7f081415d8d3e8e0304e418181668da31b4438047b18d1616ac3ee875d8fbe1ec23a9c7d10eb90e261b683888d931b243a9479f8fa21e7a641c36d1ab91e862b1856119051ca609d81d686031ca4180476d8d9a1db2365c6cb0f41357e1b683869abb14541c44d5b820e04b26acc7d10dfd355e28e85489aab04240964d538f1a1b863db86e09aa304fc0a180249a9f050409e80249a9b04dc09a80249a9719746a4c1810909351e06080e29a8b017c10f4d43877e104215ac2b5020e0a822fbc09b01b917c62fb84e90be135066a082fb05da0be45124d419a822c141778a3c9a830bc417e8a149a7f041c2e182a09a7b079c09c816e9a7705f40c083d2981b0e7c1d683a9181934e602b805b03ad34d601e8d349a6f00ec0964d3587d60e22699c1e506ad) (q (ReplayFast.packedGroup 6 0x1e62763c1e11d8d3e7e3a1868a883f13c41cb841f08993bf62e58efc9f3b02740ed81989f371afc73c4f9983ee34027cbc6e702393e5609d81688eef0714071476581861ddc3b987650f0e101c3418f7a9f27062c33484849c431a847104f918d7619227c7c0c7019200920bdc17d02f63e3603b807500493e2e0f98f118d6a3c42748ce9106ad3e260ba865506313e1e0fc8dea9f0b18441744f838d42123c2654f8183da135a7bfc1f709b53df63578f7a9e13078c7844f7b83c613327bcc5ff02660b327bbc2351dd93dd624e81989ee71c943974f718e5a1f127b7c49d14e1368e04282031b453db624b8bba9ed7077c0bb84911d133a242644f698a7a2a0a736c53f1cd93d9e0a2844c9ecb17ec3124d0798760f7c1f28d06821b044408681d693d7126424d848d13d53d8e24c849b13c93d8618681669ebf05fc0eb4f5d8caa2f1a791c2490b3a3c8a7adc5a501ae104a79cc1331e713d6611a8ec49d1b079411a865702f23a3418d872d0e753cb6796837884af371c12b4f5783ca3a32798c72b0635157632b8f308ab7156c272855c9eab030c0ed8f539dde3d466a980e08df31be40704f4f806a02ca72dce5b03293d267a4818505393d3602482129e93365c7a4829e9e9715ac1254f498b9612127a3c7650f193d16170860d05453d0e1428d9e9e83041c14e4f3f828a112a79ec13b089538862648e210ce13cee1b9837109053cc611a8de91e620c6a79cc5ff05953cd61e38189090d3b8e1df8f348ec73b8c3b14f37830a075a79ac68d0d22121c0e984109e671bd43994f318e5a1c42797c03b01651e5e36587969e5b1524795c6cb0e913ca60f68eea9e4f00dc02880249e4b00e41c14f238ada1042790c52d07313a8632e8ea09e3f1afc74f4f1d827205aa78dc4e709ee17ca78cc5110be53c5e70383f09e2b122c789c6b51d3d3c4625784d89e1f1dfc3c44f0d83da12c47754f0b86b2066437a87409e13030c0704e778d6a39da783c3b51ac13c1609d844c9b9302ac6e4475b82f605f401246e58dca1d6a781c5c11c213c060eb82d904dd1be637086f89cbf15040338e5e9dcf1a8c77344058ec2101277fc60b0d313bf62e386989df7164c12b4ef98e821e3c2664ef78ad6093277ac78b0eae0ec2779c0c101c13bc634b826e9ddf127435084ca9ddb05d432a831a9dd71afc26c4ee98a2a357a773c1e1013e3b1a3acc7590f193b060938ec09dcb08d418d4ee38eea10ca770c45d1b7d36a60f28da89dbf00f41c14edd8d6a12bc73c4edb9aa6133276cc1d502cd0ede32b83b708d93b5e24e8ed29dab19a42444ed383be026c6f18e8b0f1a071437080e09da311441c68ecf8bfe04cc2194e878b163a1a766c0c3080e0e9c2d54ecb81823b1a764c03b01693b1e1ac8e9101c13b160bc8657063539660cc8e5901c13b0e0bc846c9d83048c0124ebf839e07540b44ebd8a4e3aee029821c9d7307540b54db783c61a8424e84cb0f121e3437886e1013636dc0cc4eb7837a0c6a75ac59b0b613ace293821c9d633a441ac4eaf8d460d62756ce5901b93aae0c084869d53019c0714ea78a620e62752c1d301e93a8e329846c9d430efc2434e9f83e61362745c1df1d153a761df8d609d3707b425884d89d330efc74bc18b0cd2121a74ac1dd0d5a0d62749c4a709b13a4637187409d1f079435783590e761c3412883e71b5139de2598e769d1b1abc1ac4e8b9bc63a266e181989b531abc6d483589d0f030c2024e858a221562741c7b50b553a060ba81989cff021c05d4e7d8332370c2654e7b8b160e342034e7983ee136273bc1ed09b139d63ab8e709ce706e426c4e71871a0ec2737c05100f139b62c585aa9cd71e3c3dc4e698ec21b6a733c35b069d39962c982589cc7149c70b4e618a2614942ac4e5f81c639763dd85aa9cb7039472cc6e10de5391e3b6874c9c5307540b74e218f5e1e226fec1f309b537e605781ba8e9f1d3c37d4ddd8f321e1a028c04f00a2075a6eac0070df5373e0e4879c8f771b943dd4da58b32104a6cdc5990b61362e06180e29a1708cc18d47e78226173415147e58012005409641ab807606aa3f1c2011c411f861b28dd48fbf0dc46ee47dd8402391a3ecc02b02391f5e2858d8a8fa336b468545f783b617da3e5c3e51bf91f0e32d8d9a8f6f0804714479186ca37e23c2c3651b9d1e063578da481db00d40764105840604123a2c1e11a8d0e3e1b3838e842707ec109421183f6084210ac1fb04290eee1b483ba852707fc149428f83fe0a3a1bcc36506f10dde1b2837686fb0d941be441986d610623a1c7450e851cd63a287348e2f1d1438b470b8e8a1c2a372c7450dc907263c881c88deb1e4437a47678f221d9a39bc7910f011b8e3c886e28db31cdc36c46d78e6e1b5a38ec7370e39001e3c280068edf1e143b747b58f6e1ed23b2c7b70ec91d663db87588e2b1edc38a47078f6e1c1a390c7cb0e411dd63e587748eaf1f2c3ab47af8fb21f5a3bfc7d90efd1cb63ec872c8e1b1f6438647998fbe1e62367c7df0d9d1df63ef877c8ee71f7c3b947618fbe1d82395c7df0e551c8e3ef87228c031ebc30047bf8f5e1efa3bdc7af0ef51e0e3e187828ebf1f0c3af47958fa21e52363c7d10d8d1da63e887688d171f9c34547c58fc21a2a3cec7e50d151e6e3f1868a8f331f7434546018f8a1802271c79909c5) (ReplayFast.packedGroup 6 0x429e0158be0a14b0c8c12550a383be38aa850c38d0865427e08382a0a13b06e405c46d58d5e3be4699406d8daa01b284dc6571bb9426600d80b29c57115c71584cca12f17f4313474f8e9e35e284ac0551b6109a613485a6a127329c1f28c28a00f06d4803509180aa0e5a38dc71b06f1423e07d9036a11b004c124508b811a09227f7c5091fdd3eee1578fba8dd70abc37550898aca395a80dc50b2035107e00a841e9eeb077c7ba4e7383da39ca765c1e11d95421e0879050a09b077c826503b892240ea7b6c0ef1e9d0f6e01883da8f3f0ab43cf4f6189223db2777c1f11ec10ede0bc83b69d2707b47494eaf83ba3aba770c1df1ddd3a862548ea09bd707cc77047cb86ca1f2a0fac1f51bd542160668da499ab146c28e8cd4a1070d1c1a7908182fe0cba80bc509202d39fe01e83eb1cfd41fe28783ab06f541f623783d2a0f7040c0964f3f8c263cfa83cc5210a461a6283bc5131f7d0b2e2fe82caa0eb129c794507389963d1c203507183da1352837c2af17dd41b634b86950b9e38c2835c4f309d6154a834c05d0729419e0e881cd037504fe00a813f083d41962b283d4a0c712ac21350618a520e5a82fc6970286112c82ec05903ad415e0f480c903ad415682e905520ae0e9c6865055a0aa301282ed05d20aa300a82ed05719fd416e1cf8cb2a0b3347c1cf8d30a0af0eb41d08d1ca0ab30641cf8c0aa0a7385469c821ea0a33bf4151504f819a075a826c49109913b362c580c30e821cfc37187670f6a3b34071504b8b3a1402771c4a3077e3b8c26c81cb039e121c34a84109e17077c3578f0a9b571abc6d550498186162c20350478b8617b2822c08f08ee0f4a821c0850495410634886950cfd3cde35886449c6f07bc71b8f371f1940fe0f480af1bb140f62c58de2a07705dc81cc1df033140de2db82909fef03f47fb4979892225e281ac30702d51e5e3cb89dea067096c18e8ebb09de091a818c6a71ed540a601a805320513e9e7d38aaaa05f0c741a6479f81f616dc3cf8fc2a05b0d6c1894d9180563642374c2cf0625157e0d98f2e85271c640ff87950526157c374502b806a40a60778078a04f1d2c3d68582a04b0214124501583664052811c2cf053d408601e8d5e9f9b07f42828fcca03f0a84197501d893a2eba80dc66f0bb140660808292a02f0eb43c242118a3a012411382109faf0eb47eb501586b60af41a7501383ca1abc1ab8da71c7140461ad828297672ecc5dc849113c5403e06181e31db73b6c0714e49820e0a8a15dc5c3020e0aec151479b8c461f243cd411f8b6a392408f4e2b9c56189a3a6c5151f511b36366874c87b70f6c1be4ff1801a108a7edc0910ada0f527c0c5c305453dc600980b29e9b0c741a34efb863a0d12724ce490bb93a9e15f867e9d4b031477d4e8383be37d42654257818a164c12b4e6b99620d5a6f1c6ab1bc637d673585aa9bc3195c7b88f4299633a0c39f48d18f7e1e8a3e0c05507291e9e35a84b31f011e5e4f2848f13b91dc602f8ea68c9f1acc327411d81f616dc156811d1bc20a4a38dcf2b0a8d1bf60e58ea48dd30c5412546d3809a0842368cbdd055a2f5a2edc76f0e35001e00383808ae31ae432285398d2e16c220dc65d09010dfe12484ef0439025e2b683d2800f00f401c803f0a2a0dfc2898006804f058c0a881d6800f330462d8027001a002c0048cc317ca30a42b885b501fa139c28184e506d6324c0ff82ad083637d43b7811f0dd20e9c0258b55012e001a20dc7c10b6a0dac2ee85db1fb61b9c3b4841b0a72150c468879716a915c62b88227045213a427286fd0da20a8c36982cf19391bf627484e50542087c369c2b318d11b461138229049e32c4167821d04b631f22b8c4e50a0616d407e84e906d61b4c15382af05420a8c36887710f4e106421583991e9a146c1d3854711a22d542b886fc9e9b0c74640c24f19011b4616286d11e9a32c4167824f063a31f2658c24f063a3192374c41908560e6465946d389ca03f42738ff1083716d407e8419083610ac232839907a6047437486d319620e9c6594cb196aa36441ef8cb0a01b0b3c10f4f4d8a3a3d32805c6d10df93fc67f88770a01304ec2234f678c263d9a803c03b025a08e600d80ba841708e411b820a841b0afc2f8420b83f6082c1068dd4a00b07743548f0aa00707747855001820216ec20d4fff8e861f3a38ec2930e3a1bf27fec6a906ad04663a886ed02313fee1f087909ff3139c27b85ec9fef119c20d4ff58da21d427f9c7511fe31bb408e4fef875a388a7f6c00d003602da7f5c013016d3fa627884e90ab13f9e0368fe58daa151a7f1c51b0a8d3f862d882809fbf00246af4fdd8b82383a7edc0fd02393f666e8837a9faf08a40168fd58ea21b5c0374fc9848e3f241224fd382021b1a7e8c2f316313f3e30e8ae88f2f15d43ca45498f2e15227e6c5630f293f0e28382ad1f853f2e20c876d8eda1d527e1c5b71f853f26277801304413f1e01f83829f8b01541cc4fc38c36176a7e0c51307013efe01c83889f7b144c6b946eb8b6e03ec37582f51f713eee2db80fb0dd60bdc7dcc11d1f6f39242ed4fb58b860a7a7d9c08504890e3e1d3851b00960e3a7d8c52507313ebe2dd810108311bae14886eb0e353eb628a83869f57144c7d4c03f1abd3e9e50482f315753e9628983869f47014c10c4fa18caa))) (q (q (ReplayFast.packedGroup 6 0x4154608d17f148927164e2833f04f6167c2d185a51b76304285fd1b31939304607880e90d2a1a4458e90bf02ce38645b1813b0bce0d0c33f84b921f60b0a58ecea722620c3c0a8846303ae44640d384b8938b03c407486910b0a0d0c7bf84d91dbe113c24584a52352467c138859f0b4a098c6d7919122720ce433e91b1217e117423091930ab646b471a8139163a27146088cd7a36a08a41118cd6a36b33e41138cce938b2d7458389c5165e14fc8bc51ad856646b28d9cbe5044631ba8d8ca41235f15f452651ada296145c68851ab99f2333c1138bfc963b2c7459951a98d2203c426c8f7f1dbe03a48cf85a30b4a44c482a91a388c2156a82fcce317fa0eb467c441d91aa468a0a1c5a50b460dbc1c990610286005c00a905f1a2210748d3c339031946961879186a347234c68851a184c6467e19f827aa2ff43245f250bf82ba052c09490bea263430c830913103ad2e762a1854117394596644822718c94326660822718dd388e6a6816e96fb1e1401690c896c707bc8ca45cd8b9a45fa592c50d1c452c765be8b1d16c62d6c5b991651649467615b914a9d4f1a543488ea6a3371aac6fa517583be45d2658c6ad19623a528ccc491170d465e3548175200545e60ee9178a2331ca42399118a32b059c0b687318276118a38ac7310e2a3a928c9c10d08454646007801d0175463e87a853d1be9050e34b8529028645a28c6c4911c3d452e34a86972295462e3568356988b0e84622518983ca369e35784cd1b4e3d5a8c3c6910d2e46162f38646a30707340ea80f4a17f059c8b1812b01753ffe15084fd1a993d960eb8015031939f60e881d5012635320e1c2cb03860c62683c2c309d20a9261dc1e31cf90f9e61d83e71a0d39f604e849b1cf93aae2538eaa969b1aa45a64d2f9ffe3d92342c685217d34b667c861b19f533d667a8d2f0c3a34b28c0c1e5099945fe0898426a2fb129433f517b8252384a8bcc5fd05ea34628bbc1e31c55428e35390a2a03316dc80c51198d2a1a5c88c517582ea40e25a6c69d1699430634b82e903ae4304876c10b21d91d663ac83b0a2e714a41cd51718b860a828b7c0cd081d2d2635386a91691346635490c69a1303240304b1d8bf617f458e4c15982a34241d08d18a2db12445b3516b982a34241d68d2ca2d314a41c945a789ca169a48ac91522d245ac22988d6922b2454492516b88ae45a248ac91508a2237a8b4c91308aa236a2d3c4e70b4d2e5624f849717292ab62fd8aaca2cf15941e851658d521dfa8b1c0830102075a8b0c03d0165457e004800b01b14576087831f053930fe02c8396886717ec1c68c3f0865456e2b38248a2b30a1479c51578936295253aca7b08a229d2856d0912159455604681d6a28335348a08024a2a7067c05d515189fe109a18bcf33062d44ee0048013017504fe2cc86971c62354409f913a896712cc7cd510380260e5a84dd09b20993dd624e91031ee9453e2b38246a29b15ec2be8ad6a297178c2e75149840a0ba28a3c4611f3145162908556a287005c1cb5141824a059a895c303225544fe27884f70b4d1dfe1db86570efd44f617282e3028208727d0c6950d2e0a6c17481d1065d1f562b390248f8b3e8432a87d50ce11dfe3bf87c4a2773e3c0eb504b8b42412a89cc011003e02ea89bc5df0cfd44d62588e789bc31ab46f04143889211140a18396a2670dcc1b78444a263002400981a7017544be17a9096a25b04e41858e0ca2570a5c71d5129855a32523b1c0c30ec5449e2e085f2a24b06040dd512381b2075a890c4a9090d447e2eb8a708d0b1a147025039a072131a88ec0890491446e6968d09073e346288cc48903a2113288bc0c50ec704cc3b151158bae28223b1c38d0bfe1d8a889ccf919d60e7c67151118a860eca887c1810956121a256c4ad1d55443618e8246a2171a9c2664145828a0ba2884c1f91e21441e0998430a20b0c2432351039b86132264bcc5f192e3332880ccc318b60ab464950399b8640e287fc331054a0b0a64bc2ad192d43f619a833f05451d8e3b18406a0b312748094d0fa0b2343a87dc425091143e60ef8e80a1ef121c24081851c1d43d635584cc9c5b020c27684eb015638b261fc1c7080d301e61f8c06a1e72f9465383ad198143c60a1822080db012c0368fe2a1df0ca40eb50ed821e075a875c0cd0106021c82790c3081d43a61ec8790a1cf051417350e5831e0d3a369c51f0da5438e08790c09bcb07746f250bd8c8642f2870c6430ab53cae8628486833b0c74161419b833606f40ce4d219a423cac1bb50df863a0d2a86ec1b9069d016e02d821ea1b70c442ad50d987de0e0a648ccb718b20ab464850b5810642d286bc1b907e143565c5857b171d38ae3538e2aa1a715ec2be8b5ea1a312a433f50cf997a329c1d58be4a19b062c19750cb80be0872864cdd100e542c602d90b08dff147410886ff0a8d1b463688beea18f431c1ab50a997ca42a465350c79ffe189a60dcb450daa2eda606c5d7177d301e60d8c0d180d43160c581810699430e02e843d0731430618f82a296eb273c8188b74a17f1a742eb8624a17b18ec28b4f7180123dc285dccc30556324a85cc5f10a2d42de00490aaa16b069405950b387b21e12858c2d5043d42be1ce8cb2a15b05940a6844a8dab079436a50ab8106069405d50a9874232ca3acc7590999) (ReplayFast.packedGroup 6 0x47c65c78acf0bae2e32697cb5517060e345c245bf8a4e087a2dec5bf0b7a1a621abc1e10d5234bc1ab51ef83b6026c0cc51ed8cbe0cba754c1e11d5139960628e64a3d7181430185009d2307847484f91827207cc3048e3d061605ac15d8f90a3d30c3c2ad51e78616382a748ce9101c5474e13f80d70b4a474c6b0503f8d563dea3e1c6b10cfd188e3528f7b0f161e343e487b50c4610fe34485aa80e71acc2cc8073087e1f0c25a85b11f4a0fea3e1c5990d6616c4066843f210a01cc1b7859908221acc2928fc523ce40fc28885590c0e35d43e18ddf0cba00741e951e79af605ec27d8d3aa07f07a481f81bb0cfe196c69d503f8cee06a434c844303ad10fe0778073819a1664208908503d203d481f80730b3210fa039c52d23ce34ec6d781d700e6352a8f3c6930d66139c2d885590c5206e433f443f8d661f0c34c865d1b5d01ce21f805d073101c6303844a800301cc0008070a3cb16340608e5ea3c700f472a51bba37629128f0c39322d2477e2968698a23f447c53751dd9bf606ea8eccd4b0cba3c0c33f51d588aa1eca26bc6bb08c2135a8dfc127024639040eb817d1d8144d629e8a109d6346fc25881ed1d624754065913501ea472c34884d502b6053c0dd8f5f02fa05ec8ec91db840209ba8eac4b11f0e47528ecce070496139c1c383f8a3af003c00b8078a3ab3c3414151d39c0e09ba778cef105d147462728d5ea39f01641ca4eb189623c3475881f504f50d660f083589d633c3413e48e18af623823d9c58b0d4a14f42d587b30f721dd475851cd8272059a758c767086503760f08eb101b9472e1b8836d07e147262788552a28713d48a151c78bf6115485051c59d6203928e1c079009e015420951c18a7e0bf41ad8ca0a37f3c3405784b11f0e0a0a7ffc205026a04e47ff51bd80aa01e28ddca6f0a7a29b28dcc6950d1a16c28c7c6a5231d3be635481e51a66115c77c51b78aa2153c6de425784ae3d5a090c1f308c2046e35d84da80070484001811aa30f436c141512b8a4a155a741c6ab1d0509a62b38268969b1a9c5a64b498d4a2d2283fc02d20fd439e306912a895b197425650cb8c26439a79bc53121951c760ff871c961f3cdc587918716752c3e17982ff161d466e0469118a30f0bdc57e4b73a33643d2585d18715f72c2c17b82ff15f529ce5398a4496172c2c1798b34939b14fc2a18b7716e612444e651b5986a0f946714f058d4e13226c2c5831b0a0dda753c3e3186934ae0779118827f04fc2cd8ea71a56446209fc13f067e03bc782911898ff2da45b6845316c93096612824f18fd46b62b283cca353093c6444d1d9a3a33fc1d18d0c9a3b0ea41ce8d1ca34b05340eb4b41968627042488b40a343014c46c4baf892a126c5d7519f937608244d1519d8066316a10ac04d042923064769013118134ae077813e982734ac68b83a7182504fe4e2859b027e3a9c88c4beb85ea287253aca7517d5465e295821aa30f28bc52782f5142d452e3108a6e84d314ac134513198fa093c6115119985240e61278c84963b321c58e91649ecb28bc6d58a4a9e6f297c51882f514313c1612f827a963b093c58e4ea78672453a643cea7179930ae643824f18553a9e1278bda97ab28e451082f514f52f465e8839f17a937562a185411779271619f813f138931d61118c78938b271413d4b63809a375258ecc2f044e307253acccb044e31d24e2c0cb0fa524566a68e3491bf335c5f68bd9044a2f7a46cc52b043917ae1ec8cb88bc714ac131821c8473003411c45dd8b6a177220ec49b0287077c81c413f82861a5434b8df3234a03c42f18edd0d2a1a4409f867f1d4e107209fc0e901e2178c76e80af02861a5434b8df30672165c2ca80ad014e025425483ef0cfa145c09f90550bd63cf48c988d3122a388c46f88db11b2204248ac2b3138e452c28088df11b6236648a903111b117ae34b8463083e1ca4086818c827f16641b7916920c2005c00a818d027d107e7828462828703c42f191a1015a029c05780e90d2a1a4434b85eb0286156c29085570bce13ac276867f067227120a1ca750bd603c42f180a7015e3b74074833f04f646940a182bf083b0b048ca414386721a5434886970cfe12a41f78517083e050c58e8f3d02da464c8ce841c963b1a5c1598f3d2326452c20e441f8d2e118c394813b031a008c010841f1a2129d62f585e3015a029c05780f101d21a54348869706720cfc13d85a304c62c742ad85570bce13ac276867f138b12a453a8643138a45046a68060938b27146d84b1d8672178c05380af1dba03c40748b1d057e0b042f38b62963b168c34a86910cfe12a41f7851720aa050c83089c5a1863d922f5c5a5233d178e4e28343232244e458e85eb0bc52c764e286950d2e37cc8cb85990b2a36ec2cb80f101d244648c38b1d1e6d44664e282770d2a1a5c6f982750b2e44641a1913b043a025419c86910cfe122c8bf9130a32f44644e2827504ee1a5434b8df301e203a47cc84b31f36464489c848b094a3b7c33e919708b6461c8c982b3217a41b28cbc3390d2a1a5c6f980952262165c89d821d22fd44c65278a2f1322465c51445e38bc638c288cc9c50b321a5434b8df3068644ec83090fb9dbe41524e2c6910d2e271487d85e714eb0c3c3244a7394ea115422b8a72a1f7467c13183431dbe156c2d2913b20c2)) (q (ReplayFast.packedGroup 6 0x7ae4638929117207ac404833f03d5202646388b9104e0cf446341eb9012209c1ad81ea91430b5c10f41eb83d609cc27e802303520ccc15188fd114e15ec45048fd827238bc47dc26103ad209e139880d904215ec4134809901a208c1a0880904e6200c410906b2381208e40683411045203627e80230682203487e8e3c9173231c49492d5117122f61b7837308ba111a45cc2730ffe026c0c7801f002202cc0ed848b082a0dc41b988bd11f6030c07086dd0de247bc740817711723b5448e48bd8ffe026c0ed848b082a2164496857b11fa22f406181751cb121662bd8858925b1ffc198809b06b60d7c496857b111524b627e84eb09e6308c17782fd0af6229c49686090bea155c32352d5918e063c00f801109f20cd4125927085230dc414852c98a7e3a0a494c8c725aa4b22492d2d7124a1aac49452d78d4a1a9c49152d584e60d0448692d38af62442964c01f002202cc9644819901a3d9c40c52d186e20dcc20d52cf902e1274484518f8f1a1b847845133803e0db4008837101660fca81ec457231d135e0f984d688b7181c22d91329da314fc81e44158b4a10523b2c38d1da211443b2441586de0dc406b8414a59b3d1c48952cb83023cea964c36d06e20fcc1b6837107ce239a963c5990819357606b8d5c8baf143c2eb52c5912e3d9c4804f819f021f9c0878d70a58718241718e4522794b0676f8fc703754afe1858f1ca57b079c7af512583ce449295dca4514d6115c5375063a0c606ea95cc00d001606a40c6447b8d3211ec93952b788ae2b92862d0c5064e37ba680cfc508ba340295ad059132114b629686131f894ace1048cd0a5630c1c7174e8982ea126c0508e88a55f35ec0dd52ad9452070c52852ab88ba376a3acc4570a861d62954c48d09362772953c08f07a94a9629686071f894a8e24c8a70a3fb47f465752a183ee046a891d163224543be16c90eea53f1ac4326529d87b233ba94dc6b10be917062e08426a5331a5c348864ca52f14342828caca52b177c2f28500a4ab1af492a529383ce46fc0b55291819e023c0eb528f8a5a181c1cd4dcb9b96313a946c60708914a2e0198378a51300c4943c5090a3a1c6a942c93b05ea24e28b9c59922e5001e0038382a507033491b4f478276181c22f84489cf7030c2288e7b1e8e40fa940c1df0922132a93fc52724f549f625a83fa954f0bdc5534ef59dea43d2885c1e3221549ee09c805a9be337c400141458c2605127b9c1f123993ce61428f431ee63ce293cc56908ea0f4a93bc55123d549d6048856d049149ce8fa84268aa713c42748552a3cf18248f351c583c2026c8e24f919f220a5471e43918b320e44209527181664462937c4e709ee17d2107c71903f616dc07d87950d8e083c81b4ff380663fca875cefd05493ee62da80fd1f713dfe130821c83830c7c152410983ee021c6f686910b4243ac7bf40e5806e042206fc0df0382039221fc6a50e7a1cfc3e487b5087e189a787c6a302ee125c801446d89963c3c236526d89163e1a935c4e509e217d2846c21b043213bc8465269848a45560449154a4cf0bfc6995255861218243264df58d5637d481f447188e2108288ad115142545462e68f66a0e314fc117429186da311a080c1010521372e1f28d0c89b71a5c8d082e683db49540f684db0d1e01dc6e5813b22661124225805520e2348e08891510eb52e765ce8a5f0a7a29721efcd2307be312a931c57d0b022efa838c0eb03ad372e0779071096207b426d86911bb63e6492a9263012e499c1e78dcb079a031c0eb84ef04f604e470b826ea4cf376c7cc80cd08261dc4137827aa4cb13bc2738552a4c73e6483884b11e4a07b426d8691023637b4623855b0f823c945aa8b85171a115488d51db8406476a930c4ef07a5497e16389fea4bb14742a3525b8c6e3a120d1c03720f6068c6bd508782721a6470582e906060cac84352598b26445a727c9d1171e12745c44b6383f62d8a38fc5270aad177601e8ee88baf0f6c72785dc83870bc414286550bae070c38f82b083871c8c39581c29c4312740ef8e208b47168c34c4e8983be3a2292bc525072549562539070830b06240c25221806a4882929c13b03ce05a226ac1f709a948f691e8412a4a30fc481083f6a49f14947e2524d8a2217b20c2c1850049492e2cc9144a49315642d85247888e11140ea8697082549160f98d00a4871ad46fe5241868612e291fc40d081e1a5c91ec1d5089948ee32e84889dab062c76a5239870e0fd2330c6610cca140291bc599082148d606684128c17148c3058500a467096c79b46bb8d76134a918c6b51efd48be35a84d2a45b1664915c6b90b6148a601e90d8a44f1afc2d85225881630fa911c087016d48860438024a43f020c6bd521d802a383a90dc081010e1042084c1090049486635f84d2a42f1afc6cd5215805a3f567ea8378852316ec14852138c420ebc2a6447388e6109c211860b1e79484603a8e0c9faf01247eb520f88be01c2906c4a51f0d482e2ef85e5209548263048698812f024404b51ff80be47fa903c1f309a948162a8854f0a01480e007801d016d480669c8220a3ff14c41cb4f4b864a3d2a8fecc57055a323a8fdc4ef09ce1562799cefd053d3bb60ba8eed1e663e728fccb6f1586175c5b651f79222243c2eb8876a3eb17242e28698a3e7182c34c85c90899) (ReplayFast.packedGroup 6 0x9d43a387ff06fa0f6c0168de281ff0dcc1b8807d115e3b544828653121e1a7439b92d50f3a1de43b3843301fd0a4696a836f1a3e0ffc1cf879a849b03dc1b6836f19fe23540f5c38d01ff14ec48040f786e20db41268d05049a4b54487891106e60dc403e88af1daa2414484848f03d61e1c3be8ea30ca611ac07f869d0e6e1e642c8858f0fd202d41b180f70baa174c3ca86fb0e8e1dbc1bb8403083103de27e84eb0bda03da126c90925aa243c488837306e201f44578ed5120a123c0f5869d0f0e194c39b87990b26219c2c8858f09fa13ac2f6836f07fe093468f809903ca243c34e80b50fd20d8c2ea85d30f2a1d1c1bb837d005a1d64422424d86da0dbc67f423b8baa174c3a7420f86de0dc41b98463247e233a0f5c6a7098903de1b88d26816b02d4488807d115e0cec96b40b583d603dc05a419781863b9a07bc81703720a4205ac4fd09d619b42f6837306e201f44578ed5120a124c40b80f7066e47da03ec0b50b0201f207bc36d06e234a41ec8d1280fb239c07b880900f903de07b807d80fa205a07bc909032e4b2c05a8905091e03da0cbc48b01ef243c05a869d0caa4b5439b890901ee23cc0cb879d0b26219c70f8098832f1e3c26240f7a5aa1054441828710ce1ffc486903f0b1a377205ac0b5122101f605a8911031e0dc41b9807d09164b3c24b89051e7612040e5868d09b101f6487869d0caa02d418a92d509fa008c39b807d23ee0a8c43b867103861f6c44b87c90c4a0bec91d88c680fb243c96a82a700fa23cc07b81df03ba076c48488c70ffe14ec13b890111aa1ecc48640f780fa23cc39b890f0d3a093407b88670132065c2c5890d0132243c34e817504ea42cc3ff41978d3a19540ba868b0f8a1bdc3a187350baa06640cb8de50dd63e2207bc65502ea0db41b885930d161bdc975819880fb1cdc487869d0caa05d41b1841511060a1c43387ff121a076c060858d07e61a2c3e286f70e2e1cd42ea8199032e37a412c8f8900fa00bc07b823b041e3e5a1f9c36f06e210342c28dce849b239c0f5c18f25ad02d63bf890f016a07ac445885902e64b44245824d07e61fec441892506e6352c89c836d06e2200c1388c4711da239442f88f10b264b22401d2d5118e0bfc80180a111811fee96a8277118e1aa43fd477f87e602d444581eb0efe243a3fdd0031c3e0284476477fa5aa20f442786a71d110fce12680b525a2122c1b98d4b03d6243c40e88030d4e206496a84c50f161e343e487b507e62084408854325c2189a1f9c81925aa14fc3138db305fe4b9a126c0b506e6352c12688168513216c43682091059093605a885902e6222c0f5890f1212239c3ff86a7187502d612686b51d3e09341db83f302f2195c487848b016a0a24478828711ca1dfc42f82350e2a0c6a3bfce77076e204c04c82750d5242cc3fd4289849a0edc73b8288816b122c12683b71cee0fcc487836f06e21a9439b80b50b0a162c20688f28e6f243c1b78373230102d64738657003e0db4008836f06e21e743bf873711e63b0c8b780b51b690fce126801f06da00441b88e77076e23a405d8c46876f0db41b884af25d20fca126c9051212426c82683b70132231c00f831509f2093400888e710ce08d413b87ff016e027c60f43b7a1f24b5471c87870efa239c1db828711e543e624688e6a09b426c487904d07ae05e41b6837107e20fd424592db012a40141b8836d07e212d41fa801f0022231c13b80b2a09b243c96a836d06e2472c40b904d09221e2437883f5012a43e284dc90d120a242449292d90ffe220c84d858b11e5426e492890f06de0dcc84d91818bf617f4962509b8cae4b543cc909b0f0e205c8c08341118d4b6632b890f25aa40fc3c392ed0bf64b62976d2d5207e1e1c487836f06e624047b388970bfa4b663cc858b0b1a4b6447951cb896a472a975c09507e94ba600f80111cee3b7405951c78a860bdc8bb44038f0e1d843c58775238e0e340e38402a09b1a9c82652e781322012970c2ff04ee231a96bc3d7051120661b783730bf617f440c5073a5aa23f400f9072a5ab4b5448092e125ad4b961b6836f01de415296bd2d712114b8e0e8816aa5c3114446a52df8d5a16aa96ec58b0b1a23e420a8868a5af4b7446a845525ad4b7622791c112014b6e40e84b511d94b6620a8866a5af048448752d5889e470291dc30706a2026471f8e2e8d471a8c1aa51c186de0dcc804518f87ea12fa859c09b200541ce7b68c2a9eeb182417146eb805e1baa7a8d18f207d378e0cd81db1d59335603c88fc925b09d471f49299bb612ea48ec6a11ee923f61b6836f182a235245ec50d216522e6349868d0c91229e1a88282911712a4968488386de0dc48b7485986e20dcc91d482783c60382406c1e31ea2132a404c4b1239514ee09d88bc85130db41b89139188d0a1e1b78371258d026604c8271118d07ae25292d08133231c49488b903d6202413988170132220c00f84f9002215ec144888a81330264008801f09f20a1c144c33b096a092c05b9118850f21644294099803e0db40088371013212c405b8c4711cd02660dc8019058a13cc10f84fd00460a843ff848b082a0d8c1b6836f06e2203462388e511e223b4061858b03c61aac8398de3185233546498cb918de14ec04c807f05120a1c2b08b62901b0db41b883f4901309cc19f833d1019)))) (q (q (q (ReplayFast.packedGroup 6 0x14ce431853309e5163e6ed82828a6713f427684f50aae14ca29dc4a307a914ce26f914309da08040078d5f23ae41548bf883689fb137c276801d09f60804101800f04ea166c35f8f0d04de02cc0e784d909460f546af83f489f315f42c0892a89e7218c27580cb23b61a4426d8e73232113ae90184da89bf035c2d291da89b7080c88c44c9850a08141778c8c8963117c258411b8316046a262c59f04dd12c63038f3d027607c413b83111b8205ac01b91bc882b14fc20a4407802246dc6f9438d871a1d843b984070d12428207bc0f71ef911ae21a877088b700cc2878fba886715ac812441583ca162c011440384b609ea200c62b0c6a1a621efc1b5010e3b221edc4df204d0ee65bd89cb092e2dc21bbc59b09b50466019811886e718142994371806603f408cc11906f50dbe483845111fd093660a823b849a08ec1ce8c0a86db1abc7484291893a36aa144c0110cc6199c90242878a3e2d8a126cc0504770e941d58cfe83bb077c0ee81db12d5046e10282030cd20cba066c0d70622033413c40998912120c32e84c080fb29ac4cb8a3520b229c2011c6ad1cd5007e766918a80230044011807d08c22422008c01f002216a4143807d09d613cc2ab83770132231c71f831123ce046c416828910e61504668411b802216a403e831109d613cc2ab828706da0dbc19f911311c1008e03e92d511fa00442d4836d06e2008c04c8351050603cc077811b07be0fd41bb88ec8047008c00885a900fa07ae188827a80474b541438c9e803f0044969807d09fa008c00881eb0f261d0c00f8e95118e43f471e83350f161c941b98f47050e24044579159112d07ae03e812103d6242400892d503be43d20f5c0110af6007c143807d25aa0a4449386d5118e0c4464e401f80220a1c03e92d5003e07ac40280990daa207423086bb095e15f440941eb803e01f414392d506e212b41268341118e1b5419d807d09fa0a9c01182a31c7a0dcc7a3801125ba21a44898919116a227404c85ff1bc1007e008828700fa4b5400f84f906e2094c12481eb118e1ab436a83550e721cac11d84ad0676093448c8f591169093623087a6847701f440e846120e507ae00f84f904a60924143807d0c2e13f4011831110460d0419a90fd101e08d41428cd880330e9c66f401187b607ac11d824d00320ee40088401082a100c1b7908504ea10cc22d83771139116e235820908b511ae1bb886888b70ddc434828700fa0dcc47c8e650e261c947bc92cc8867451c03e4415850e01f41b788930ff2421413a88cf10ba03142c9820904b21c4c6e287250e723de43c088d708b6236a200c8c7080209dc3fc4401918e026400c84f3043e01f496a836d00220dbc13b87f500f21fbc47e84010412190c5f98bf5073e2fc21edc4f3050e01f4275836d06de23742ab83db118e0c4488943db80fa0ddc090892283d7036c12680190772004403c81eb07b6224a0f5c23b049a0ee420a80110032036c03c84f3043e07ac04c885d04122f620f5d2d50022006406d807911fa01f40f5846111b5105612680110032036c201c07907b74b5447e828700fa0db41b790550c862ff211dc24d00320ee4008885310620f6c03c807d0476213c1bb88c7062210021edc275105220e41b790851082164c03e92d506e63d1c88b8848849b0ee403e92d506de0dcc03188fd1e8e11841ed8853107220c4424884f049a421413a884124b220a2126c839049a1fb21edc3db11aa019c3ff43db880601f413b88c725aa018c47e846107b5100e03184f309d60db41b788dd0aae4152200c28717f90ffe5fd839f17fd0fce1d083ad19d90ee603e92d5003200448f3890d077223f44968078877301f48f3846107720f6e14392d50daa24221dcc0991c7d0ede2308f90850f0edc1438909047701f496a80190022451c11d428785220ee414383b7124d0a1e14884eb09e6155c1db828705d601f442782f905e621fc44e8609041d0ee61db82910af6248a1dbc28706ef4b548c44291824201f2143c4eb050e13cc46a85570132006400f84f900220a4403c92e506c7092488c429189d60a1c27988d50aae0db41b79054850f231c04c8019002209dc03c8e3f050e46cc3f64287a5aa004403e88c704ee006446a807911fa026471f83731e8e11848f391b31092213c418824d8eca0a1c42041eb8ff2078496a86af099a07ac3c688cf0dc210543a2885c847701e423088fc841f1ac48c241eb81863b6a07fc6bd0d7209fa07bcd530e8902d635084c880fb03fc46a80b500fa03dc835836d06e24b941fa40f783d6007c27c836f06e603dc34b859b083e092483940f781ee1acc11d40b5841e01f607b80b500fa093419d88aa849b472c07b420f816a239c0f592d500320044107846319a9083e8e091330916093483581eb121e00641b6801106de01e482a820f11b61fe446e8ed1107109361b783730276113434b868f047713ac279924883d703dc1db80ff816a239a07bc07d121e0dc41b98737115e244476a869d120a194c07b88f3082a0a1c433890d0b1a1ec429e88d481ef2354126837109d613cc1b780f71a2a0e7c2ac8d2481ef093448789110d3a0dcc1b8807d115e3b54482865301ee1cdc05a88e70fd213f427585ed06c60dbc1dc82910baa174c0f58d1708ce346c258881701fe162c2c88593080224343ca823b10ce) (ReplayFast.packedGroup 6 0x128c0fa400f804601cc007836f05d60c3c1ad82bd057e0c0c299809501de095c10484fd1146223c35483550e761c341284257804613b427a8257046a15643f64257840a08046338c5118f2095c5ec45338046094c1b7835b04f6003c0398201040614cc10487fc8a670c0c18782eb03de008c27a820309fa228c44786a906aa1ce46e28ea5112a376484281651a022244615845711350dbe011853304120dbc100800f01de42fa299c205040238bc0398203190a13f60118235111a1fe419b811b0662202c44c87db111d003e039802304a60074101800f04f20cc419e8533016613f410487f3111a202c11a809b183d13f600e800f00e6008c1298279067a02cc1b7c20104061ff2039c02304a6081400e8201001e0dbc717807304f2167c10484fd066602cc3fa87f1100e026c60e459f8046005c007859f111a08d403c87c48b3f008c3f980c1003a003c08d8333066a2264059880b114a167c0ed809b02ee125c0318ead23dd01ce102820106de38bc0118253003a080c00787b30ce2167c3e282350fea223408d88990fde09ec4478073069e02ec40591ed1f1637dc44d844f23191fbe13b87ee8feb008c100820905de31a23f7c88d113e0cd43f747b3840a08041b78e2f0046080c43582090f6621c413b879b11be03bc3fe479b89da13d42ab436f86b6008c129827904f601cc1a2834f0cbe13b427a836f0b5a18fc2ac477f8a1a1f821b7c203040a0d6c011825304f209ec0398345069e47b40e981d1023607bc00e800f06de03bc05d8f8b0efe113c312879a8eff41ec0b4436f86b6008c129827904f601cc1a783450efe05947cc8203040a47b435984f51b3616c437e869702ca42b4615836f11a513f601182090402080c6348c6505de13f23e2c20104061fd4632459f8402080c2cf87c50fff088c3fecc1d049e31923fdc4911e151fe6446833911491c7607d85b70e391fd61018c7d044635b23f7c57b11491fb6100820322ca2f6a3f4c13f09911f6e1278f0e8f8b080c89847b38046080410482f318d11e9e2a190a2818b03141fa479b920e387c4624799a35230ba3c0c4ed09ea15623bfc20104062c723b9c1df1239105617f84148edf17f48e3476781863aa22e4c45124b111c62e48470872303541c841c1821e07023a7c65d22411cde1838f728e6b04dc908472d810a3d2a259c01104a6008c72042598d5244ba062c3fb09560f52039c07309b606cc057801d040236248bf90bf018a008c10282031926316c6428be5198608d412bc02b0239031627f84ed057e18e42f740738046095c11a872d00e612cc102833b0682008c10088a9116622b40f28593018a0964104888d028a22c46d3845323ce22ea396c3410e2d1c46286858289fb008c11a886e84af0d04011825304f20d0419d84b300e60d0c12b84fd004608041018c6504121cd227ec0231166232447b82f91d4a1c446e2872d0e7213f41a986811d6d1cd603981e90d660d0401182030e6a230c75287110e1a40e41284735840a0cec01184ff004208047ab8e8f0e721cec6e2870d1d4a094445688e3112a025474684b5028a23d46a5818123b2418a12bc02310f621c412b88748abb05e42ae42599eae371c12c47178046094c13c46fb802e13d41cc46f782720ba227ec20504020d547ab82eb09fa21322eac53b07a114ce1028201256113f61798e2f113513e61118c7289e704ec90744df8d56162c72e8f08804713cc01188630406137c27c87eb04ea032c8ed883510a21a5427e857d223215ec41d80ef015e215c4e2834489fb046c299884b100212446d444f984e21faa26fc4df0046218c41a82730baa0d0406d801d0406003c93844df90c6008c27984df01861bda26fc4df107d13ce01184f31099008e2798863040a080410180230b3609bc13980bf03aa13e427e88c903c21bec370873f06a60bac17982e111351bee101903901c113f627c8863004613f410082030b3609bc05f86f78d5e080c88c86eb812a3b1a27ec863004609cc46244f990c6008c13a87fc89d747b41a244c98d6616c2011c8630992008c10084f509d6032c8ed86eb09b603bc8c8917f037236e482084f889d713ec26f801d07a208049018283188e0d6c85f907709f9008e26484f310c623ac27588ef09be238c2c5820104e222fc37584db03ca0bac07780230a6a45fa375c201217e19c607784da89fb33041008c9d044a31ba264c4fd099219c41ad801d0406003c375834124e11bae00e8203001e446405981b3067a1bac2bd88868dd70814345cc93193a0aa462d44c98ce213f4102801d0402080c007835b1c5e227c88c80b306660cf444084c9116d19c614184fd90c609c406584fd02361a2c1a580af03d212ac338468b89fa12a443180cb23b604fc08d8271068a02bc0f4867183024abc07a4533840a080c84044fd90c609c427984fd012a02bc31285331189189648388150922240a299c4f30a66248440f891b02ee3c2a299c4f30d5a36a448b8671103513f600e84fb10c6137c1ea83f509da003c6af44f390c6137c276801d09f613cc27e853304e23b740fb80cb23b61a4473c8e9b0916128c1ea862501ea025434588cb0af62332345c68b103e24ac787891a8d171ab42bd8825123e19c60bb90028c4b03bc91c45d590a215ec42b401f83c21ab400f459f8406321a2c8c1e12315)) (q (ReplayFast.packedGroup 6 0x199e05680a70fe9198e19786630ccd17be28885bd0bdd35b664891fd07421b426abc52724011fc609587f08a9b00ec2a64d51852a0d2a6a7c6970d221922640c6991b3a32026a6d0190bb63eba692c6931a492fd65fa92689a6b053c0b0832324d111e61938479257134a6159832e883331846798cfb19c635e472384189a4f391432386090441203e1a780a5101d34762b58d1c9a4b15bc627410b82162472691c6692199347e62a92088177458c05d4299814e02bc012834b03060a6268ec325048d345e8fa8e0e9a2b0cbc1a54d1387861042688c4430816075a418c8310cd5233635e88cc9a0b20f41cc4d01953a268c5509031153533fe00d80d899db16f42f984e50c2933ae69c821899bf07a40dd467b8cee19ea210d0f708413366627869898ab1a4c19082e4988b015c10f4bd1869604fc1a242ad994632341568c54979f2f3c5e883ad188933565398cd1945e294495a8a4a999328bc36a8a4a860b094c01181a501562fc2107c609060a083a64ac6b1241131061818e3a9873385410f4bcf987231041d38bce85af0b5c34c429985320cba640c66303e9183e77f860f03e926ae24e89aa98bb31748948cc898f7205c2a546678cce07d260ac4ef182931ce0868e0e8cf719ec34c4bc1864606941a549e397722f0424e89e298cf20641cb4c6597fa33e41d38cea989f184430681f49887094c011823d0646095c0eb4c3d8cea1a6260fc5690d31305627b86149817079c957439f988630f41cf8c4e97f70c8c1a24bf58646075a5f9c6310c821a625f8c25711d12eb60e781d511d6059a221c05d08852eae04480d8972f00b4284806c9267028404f8932971f052c0ab81d696ff10448ff905496f7358c623429380f60a4a5b8c0830165228629788a096c7026425c4b1d843e1d6c1b781d695db1a4c3468646923f247c62d4ac583ce1ca2530c51b0e352966404850093d710f41ca471b8a121c6a4ebc15f029a458a4e9c0490a3a3f9a0b0c14f02c2075a05bd163016d272e07880e903ad27262828c2e938b074c0ea811489fb13f433f492d8cc22452495c2571b0d249e17a8ae8924b0d3c86f82c29247061424249218d2a173e2e7870c923f0abc66148b191622ba248ecefd0541246e70591e70a46156240dc015002e004c2a7881a923311fc48a49178b5a451248ac56907a9244e23e86989223479c47685590a46421a487c47f07a9121e3308486921b19740c6490985121a62483c5b51fed241621680fd0b6a3f2c44648b19162115c22a8aec878f06141e3809292070c4435e864892031b0483c48ff9902309a47ec24f185923e624e848f139123de0c388f583060092221c4431e4123ce68e911a9027060440948f18f8a03d2477c1cf1db123b609c81d68eb31a9c0f180670eb123ae092812b096523a60f780cb03ad239e91a91c291cb0c0c8bd48e39c3a0fd2470c31d0fcd2376259826e91b7096c93a44198b6a106246bc5071aad235607981d691a70ab4847419fa0f6067c0eb48cf8c0e117c32448cd8c124412465c6551c412326061858b1cbd231e8698b5b0b022dfa462d1c90bd9230e6a089ff15d20bd450048c19012192245fcc95058e31ca45dcd611e4522de41e839690e327ac43848b583723db2459c4f109d2155a458cac908a62b12457c451175922b628f87949157012c3bf48a987de3ef244cc50f1131229627885f291470e943b6489f87461db244ec6391fd23c6244dc037025922661568e4c912f14941cd476d885a22343b68fae912b0d041414893858a0a82448c0331be1223e15d81ba911b10b46ca488b8a7a15044cf48879fe635e2441c2ff1fa122067eb901690ff11545d5487b81de21de01a8feb00f121d6530848f14b121ce4378b8890e321b44eb848f13a521be5c7848f170d21b6248849d172d21ae8cc89d090d300247f5486787060e0400484e5072d218e2528e7890bf1784324485d8bfe441a42dc5e70d6236322f4c15f234917862f485e103e921660d78d6e883303f420c46cd8a1e0f8433786cd0f21215e1f6909c90a7026c7a9484b893236a2419c65d21a11fae30386488e2f093c63d411b8046080c38b800f0fd6030464282351066046c19a83331096215c4008177092e076c04d8e58909f1aac2d54843801e210a38ac2350e2a3dda424c6c31d35211612b8168906312ac0c08830908314442fa483d80ba417241dc09b1d8d20e63ad81ba906b1a3434a82890b6110160708683080a1b6a418c1e91bf120b606a802490530c0c78e4825814a02ac12b48239e6e35848ff482182ee077c236481f8a2634d240ec4f50a4e149403080249037154414486610319153604191528a971a5c348864689bb153426e854a903314a48ef401180224a4a40bc0112529205600892769027004469140e580220392408c0112441198600886608c170044305418580220612407c0111b911d6e008875a901700448db4809802247aa403c011237d2016008920a9007004490247f98022388a3fac01112291fce0088e7c8fe300448a047ef8022412a3f6c0111c6d1f76008906c8fb700447c6417b802205ea3e2c0111f1d1ece0088ec08e7700446d1470d80223442338c0111e4d167e00887dc8a67004471845018022377a27ec0111b790dbe0088d4e84af00446a6425180223542012c011004907d6008850080e7) (ReplayFast.packedGroup 6 0x16045874d8999823274282851b045200026c3ccc1193a36246534c8997be2c2c09c89cb05ca12f60d2831f06950dfe23f80f101d20dfc81284ef01e203a411984bd22fe42c45fa437fa04a13bc7d9823306fe237c25eca4313f628bc52584bd14a10dfe10d90ef227900be6448d87004209d413b86b30d7216a488c86fd1156036c0178c27196a2f8c282802913a60dfc63649d3844e274a1bfc37f03d307bc675402f8dfa460c455802f0d1e07a24e4cbe5198200a474741e983d20ba41bfc1ef11da34e4044837e805f1bf418981ef19d645fc06d802f139230745e68c2f0a3e0002017c2a724ea460c0f482bd057e00ba644cd87004209d413b868f0d661ae445585a901b6374c47f8c87226238ec64489c9185e146c0004c89849e00a46448e8f8a0a01b268ac2b71a29374e8c18c9d03d20b9458541e9863a07a493448f5840601d40a681d724d2023447a4d87804209d413b86b91156361c07980eb1ba600e40a681d70d6609dc548807502f6397e47b834a850f2fd488c402f86ce330465c8c5b1926330c282851b0ac201fc01785b701f61c74143831518de49a416a8fc89ba71a3c4558dc7993a2c2c01c8e0b23a23aea6c4c229172d361e01085a904ea1acc35f80a39156028a6c2c2eb1a6b382c58546d989ca13c42f644bd9d4a371c6f340a39982028c232d2752231028e28280db07ea311c6148ca7197200c41bc856100fe1d1c3a8874b0ea61b643d683bd0146160c232818f092e12f465f4c8187aa11dc1fd490f9b7a075a45ec08f030a0f52455c11d08ff32cc5f283a71981047607980eb223232cc08e8cc0845f09240468160823b0e8c69a8cbc804316b411788ab117a047435c8021152203bc13b85510a9e11fc34985690cc236bc0578d86804308bc08e80f101de09dc455854f117a207c04390cf218635ac4e585690042243a45ec11d11564a0c2a783930c0e36c411780f1116e22f46f948ab8b5a08bc08e88ab103e021c84285510a9e03bc07890a9152224b431f8d6b17b336243fc48ab823a1544117902117b208bc06d8c81194e32cc65c83d9115532060778be497b308bc08e80ef0aa240848544b53996632f41d28be488ff37cc31f8d6b08863832010c0870aa2153c35c862d1ad6430c8278327034a11fc6c38021031922f60d2881a8f2302b4012478181de2f62286c0ad0a19047608e8513204208ba286c0a704ad140e1a7834b0566348a147c675069507f6286866f1b0904765a98275023a1e0411785a901de03a413b80f117ca321465381fd0ac6143428185271c661d747598511058a002400981411a72330c58e80bb07ae1e143a3874b0e321eb42c1866d06960d3c18a831f054e324c2db828e8a0703bc5f285af23f6036c6378049117a330c281879101b603bc2d78be518de012445e8cc3005a47ec72f8cbd1ba641fa281cc6f0b52036c8428cb30a3e140a45ecfe90a22156483c86750bd9140e5f28c6f0092140c3c8c3d70efd140e28683651b7632e41ec88bd16ba1d1c3a587950f5a174c2c1411d845e478c6538e8f045e2d4c64090a90a4a1564288850304ee47ec2d490cf17ca430c0168c851986272c2b181a502ba316c3c8874b0f5a397c1eb85830cda0d3c1a582b3062a04746494e5f8a4a430c4e581a501e2458c2d785ad1cbe44ec941839907a610ec23f86988f231e4487483d707c232e48228cbe9d1f08bc64090a90a4a156428182751e6e329c85490bf01e2036c86790c317ca00b463789cb0092059c034854d0dae0f5c3a8837c990303bc1174b53a3f608bc13a90249523003c41b47d384ae0094081816a8e273a6c520422fa23209d42d685af0fa6080c2a8854f045e18bc6408e6b048d08be13a85ad0b5e1f4c93a928304ee08bc8c18e0d040615442a78e8e8d4715ac123422f8b5e16b47d29275188e0fd42a790911d7a018c11985351d222d4c5208a91165e3a943898dc50e0a1ce474d822f0d4608245af8d1d192a2c1a74dcb2f05e6479c5834e91840615442a78e8d1d1f18b464082470ad635aa746ccbd215e329a3e9c7d322311ffe89887ff190d1f4e3e981ef01ea47ec7254e7d95a6404c55c4e738b6e330a735c56b0d311f4e3e9827501e603ac47691fb21151f4e13a91fb223a1f4c13a91fb048e09240c3911d1fd216bc2d680f30e5237a4732cd1d0d31397e6d890b7116d397631686b9040624246b5856b20853936598918916d1391e51791891495390604680249c7f282c4ff89f5141e17245034e3b84521e6251fca7d231228fa4f5c83d13d6075a71cc31d1aea18fc1614cc7998e08a45f4447d83a2113423e84269c6f296c8c48a30954f230c57482ff154d38c65138a3f05ea2a0a711d0eb058538865ac8da9165d387609d86149bf3347440c8de3064622da6f8cfa1218137a629186149bcb085c0124de3848e0914277910280033f940004de195d24adc5614ddfa2c6157a6eecc5d23fa0eac3684dcf882247fa627cc4f1c7517be360925b0bde19d44804dc9839e0754069816f02d600dc03c4dbd811a42926dcc3fb09463f6a6dac31d053e13dc8214d579c3247346ab4db383e236846fb8d568adf15bc0fa4d29869e34a41a541e983d20d2a6d3c08d04952c760f481a50156415c58e4da39c663e126cac9090a020d326c4c03b02d9361e2a789090a020d2a6b7c6a50c4d))) (q (q (ReplayFast.packedGroup 6 0x34122ddc6b90b5a18bc484422fa23a08ba2a6ca51149612744c841f783ee03d229cc8f702c112f67b7899688a7486c5ec427584ea2e3a1b7c189030e19aa174c36f004a075c08782e8885302bc8c1917a87732cdc8c48b8887370d3c1a5838f852a31021bfcb8906cb4aa44354315a2ae265a14cc44f1b7e29ca13bc831069509d62a686fc83d323cc63f402f96ae00bc5ae41419d4e33da049c0930eb6061c1a540f18b364682017c45316b100864048908802f350455340018042005c35c85b10b2e366c01780f101d203bc03680010282272c0d281e902d203cc05141e988be45a2079c645057e4a62051c03b20f501764cf898b05ea263a00bc021005e03c4077809500da09d40008f3704ee0dfc00b829900ba272c0b981a5014600f485583ef1f3607a425e834b05d2348c18a82eb202a05a422780f314ea0ee447c8b7517010c560b98021005e03bc13a80011e6e09dc46f8b0b01e507a601780211396069473f9283000245a426440a3805e008402e89cb034a09dc051834f03d20afc80a834b03060c54153837f097a348c94b80f122c60a6400b80ef04ea000479b85a901b62a441b2838f001202b41ca839924c24a0a1c7d0ab004a0f5c021877f18ae00ac63589d319590d963c08bed17c22f6c28e83650ac62f745eb871d17dd03ce017809504ee03cc66a848b1f3507a6017802100ba272c13b80a3097a01b413a80011e6e0ba414c80ef0b520e3a051c02f004201744e581a505320dfc077806d04ea000479b82770b52036c35980a30b62382c46f81e9027e230a02ec299002e0dfc010802f01de09d40008f3704ee16a402e91730b621a34359839b007a10a227dc1b31a2a0d3a214ca9120d2486c12b439b82720e3c5488b96871f036c58581e9a52e2f7c6348c9903d2328214cc017004200bc0778001071e43cc4e5803d034a39fc94191d10725005e1bf8021005e03c407480ef04ea000479b82770276005c39481a500fa028c175813b202a140c0b4844f08ba12ec6688a7503470ee447c916d139d01f646f8a44802f00bc01080ef06fe43cc0d1803d071e03c404a806d04ea000479b82771396069485583ef002e0bac05184bd202a140c1748169089e01f46808a7513c6150c63b919f04123d8458940a3804200bc07880e904ea000479b827709921fa45e88df10625005e010802f01de0dfc879803d071e272c0d28001014610ac00b801301e203a413b8bd91c6a10d483d82a7056e0b043f4834b062a32ec6618d4d1925028e05182990729028e94180a313950a6601e80f101d209dc8a19061072e16c4272868d0d6635cc14c880e871f0dfc010802f01e203bc000827704ea074402e8139027604d46829173072a13d42d8921b004a1a34359803d172e2f646e9905e86ff00bc07880e904ea000404290251e4613bc5fa814180ba04ec1cd40f3949e28bc802899081470fac73f8e2d1ae501b63478538805f00bc88c8275000249d494181ef0dfa03d445b84ef1c9500be88c800100aa03ac079827524ea4a0c848839509de09240468728800332cc01080a301de00bc2d882750faa11fc07880e90b2e165434a8697210a09dc2d480010402465c46c81410012004c00a8d3909f62f94214837f163a42ac5e883d7063e062c89e851b06ce3214649838f0f4214143d485830cda01b2214c5a90042028c077802f0b6209d43ea847f09f609dc2cb80e9000223648cb8141002603c469c8be5002a002406d851b0a0a08041b38ca7190a361c58e90ab005a0b3c5e883d706f2324c6918747071f1b247e6838f0b6616ec2158429197513ee0108cc08003330428d850508fe036c5f28c6f044e00021bfc3eb1b75068e01e90d91f35028e0518021005e16c413a85a901b611fc1bf88ff22b6004c46c8cb5184e14145f181a318d90dfe0108275005e16c405186fd06fe23640f78d3886ff16a401080a308fe036c614917f1391068e01489d2823b29cc61540a38146451c0518f99004209d401785b1234203ac2ca869704ee0474117816509f5028e0d18021005e16c407580f304ee0dfc0518697191222ac1a3834f029a3d7a455c30f19110dfe0108275005e16c413b88ab0146446401c80eb01e61a5c47a8dc6814716a401082750146068e0108275005e16c4842811d03463b744318f25235a311c5aa41a3804209d401785b10b2a04fc08e80eb01e6165c13b837f03461a5c6448a91102e05943224c899f5a191a0d1c6972126322488c82eb0d2e080c93a881707ea1914820844f0916068c88691011cf932263238843102d0dfe09f811d23421a5c1bf91a101d603cc34b8313029a23b454882e902f60c7c5e844fb9a6a44c21bfcd85193900be0178cb283d300b44e9402f8b52008413a8277210a1a3c34686b30d721afc01780ef06fe11fc64481e909f62f94036c0db202a330462d8505005601b40078b971396069425e834f06960a9c15f83151b1113ee01e83eb215636ec4e584fb172d36261b38cc10a0a146c3d08c5b19861c7464941e98b52008413a8277210a1acc35c86bf005e03bc347847f06fe32245f2929703d12e5e0e888251a5107a61b380db19823214653851b172e158c80a90c918b607a44e581a5097a0d3c1a58c93054e0afc18a871d198507a60e882d503d1322623f80db1b1232226e9c1d119d6237c0a586671c62) (ReplayFast.packedGroup 6 0xe2413c800f03d237dc85f85271c4e096c58e927b050605bc0f38afb1ee2446257dc6b90b7e361471e88b905120aea40ac6b90aa2153c40a8be90c912ade55b800104763b3255bc279050637242d6826e871307a46fb81f11b421af41c48e0320a6237a229c5251a090e260f8816f026e36842df90be8477353c288914483d308ec66a827908a6098c12d800f02da37dc0f4803f1c760e2455b82831a7a01b4264839a956f05b40f4803f19aa114c13c800f1bee0e2455b81e70ff202a47e34389963a2fc40538388956f00fc7b891d1043d07a666a8afb0272383413c84530476331c12d826102da38ec0d5808710463cfc0f449cf939e2cd417e8ab695f708ec66a84531a8a23cc57d8c9c99ab08ec0f88da11b8205bc2298ee71a8a016c2728e3b204207a4663445391be08ee2ad8fe908a609e485f825b223208ec85f852724f638cc289816d1fd2156c2298279000237240d5808710463cfc27cc24d18fe32f211dd0bf0a4e49ec0b781e71c66144c7f4855b08a609e412d80011eae35142df823b1ee22bec89844538b5a05b40f88da11b8209cc6f48cd51be613e468e87ff08a600ec72a9257047631fa7abc27909f2096c2df8f7118550906120826e890719ac1a681b70905114e007816f03aa104493a84530ffd3d565cb82469ea71ac46c28ecc9e77149412640d58826035475944f989f2327a793c0a1013e24ba790ca4d0af6294278ec5a51e39331e6638c9e9e3b035c1374f0f932224f45258a511eaa290a65ac23519692ce612d82790662091c59c82449c7738ec8984c7184de09e2592c2231bae31c462880fd16493c2e1f88eff810e2452776c4bb07e202e2736cfa907e908fe13c823f1cd93b9e12d908c9dbb1a6440c86149db3004c0c68d3886df0dbc34c4ed1866209c47d94ecd84f20a0c065826e9d9344f43ae4c8b9862093c6454ec39eb609f2035c02d00d53b062b3856b1ae93ade0c6883c86530ca40c64ead84e63cda754ce032532193490486051012016c11f84c49d4f08fc13c4ea584de09f274dc25f22b538ee71d8c8697d318cc3148be8888f068469c44458ee235dc6a28445088e14bc02d4be98a0216f44204a278d7a3a6a27cc4f917d1288e511857b144d3a6e35c828284f743b415141418282338a13cc27b04f13a467038d609d1f197c0c6447587f60fd423a891496672cd429f8b3296b32d648098b2e9c8339041cc4db99b720fd2739c5b11b36459a736c4b309892ebe5d789de9adf41c429f87070f9a35ba72fce73192539462778e170989393e13c8eb5050509ee000827a85a30b4418f81d68d3f1aac34f8bba9c8337bc40c4e2d812e35826f8ce4103ad06c60d881a903ad37b60c284889ba719d483c4dc7835e06940eb4d258d2e34926d9c4e51ca1368e50b92ad149d2c4e27284f1253528f65898c5c947728f451d491394021b54507410d922604325ced0ed22e12b2e5748b9d140614fc5654b9d8a8644d25adcb9d16b515a660f83d28acb15942b4863f24c9272635886468d6f1adc4e44d89a27e16f260fc565183d2aee48a9065241111c657290131575045623881149b0f1f047e285a11bd936169048c389a2b345493a40f38d2e1a440794a3d8a8628f45a74a3b947a28ea6a8cf5b16f5353693c869891c713bc27384f711c5232e5288a291496232c4c84d3589de139c2ab4d159eb6358a680cd51058527c660a86988a7714ec1fd499d92d2404c4bd488b911627c42a1899c99ef1fbc2094b5b94822d7429f8b5a947b150429e8a3c99e3128c26785ed9bde3852171c2e30c1a17b266acebd1b65242635c8908904312444104cd18102487a403c1e7100d0c16052830490db126c4364cb5893e3bb22eac56d0ba929d62e58a7491cb04e447248638d6a218a1efc3ed07bd32b6297869899031a947364c7789363a0a239c22924250446088847298db079c8ee46ff844e1bfa5bdc3d716f51c2637187088a7714ec1fa4b25964a31422b7c001023615ba441c88316020bdc5a345d581221752613c00d1cdd2fb648f8c9c97d732041fa4be3988e2c3a2edca6b14e21dcc4cb41c183820b0a080d0010bb604025a8cb4d0d422d425eecda30ab12f6e5ed8bdd05f6273c52f4bdd94620bf459d4bdb940a273c55c4b3989de004c10e49279552249c55c4afd85f60bc457e4b2197322b4c17d8b38960f338c1f08cf6938729bc5f58a3487b30f64678482f97b236fc41780228a9b15347b2485f8a9e1ae440a885e90ff21fc5dc49b98036061c80f48478d72191a41fc9c305ee26e2417c84d106e20bc41f85c9108d070e5608b5d16422d7c0e18b06972f13dc2b58de90d3115be299856e960b2a3c1048b048987130c7b18e4e915f115c457425184a210d4030410d821a49ca5c0c5330d31183e307869896eb202c31f4b1da4f607bc69c88e904392c4e648839d23f92a9e1618339054929d6190829e879f023c1e749e39a7208724e9c5bd1e31273e17c82ff15d1272632e8698821f23b40878e2e91f324b490448f78256049401248f5821a109a461c1830fb522ae35c92990b6121ae47690e31c5d13ae275834e906323642d8482591da023c3ed438989ca0e22407c75b1cbd1fa60b3882523051f562ca85970bc2152a3d0c61308c51e0670a821a8eff051479b8f668e3b37a43358df28d9306944e546459032)) (q (ReplayFast.packedGroup 6 0x377c8ca4bc3972e2cd688e8bf4939f05c44e78b1985fa0bbc58c40b1816202a412b4b1380b62c4c592d0cb08c52c4e8fd805b03e209cc2d680011626118c8ca813b1bbe2cd42f78ab7066a2c9259ac27306622c961239130962747ec02d81f104e600045898335048e118c8ca813b1bbe44c2589cfe900b607c413980011626118c8ca813b1bbe0fd41fd9275036e0d3425d909f1a452c760a58afa962747ec02d81f104e6000419e8331048e118c8ca813b22622bee8b18f2e956f46d48f88cfa9267041c828453b926631221ffd1b91b36478482a43f38d7e0fd46cd806d1446307c009853a803300641f983fe950710dc23d4a7f80ce2f4a53dcde9064237ca53cd07924b529961da80bf0821297e0008e4e94bb264c32744018cea10024c9c001023616542cb8c7a9197174446f8c9919422f7c1d688ca927f3c9c4c9809b127d295e35c80010236242482840b583c602d2529c93b0daa250a526ce6b20851f7614e87dc8033339c00c8bf8945b022c1e94a258b62288c0098e9b2231288e8dc90551b36319a1edc5a920be46d41ed4a198b520f6a37fccf919c6333c5fe85090dfd26364c382351319267e32f83448e3733f4669822718010f6e8d58cf919c6333c9448c3487b3267c1f083d886f30de41ed871a93e3125c5e149cf964a2f5c5f08e5317cd1e960e980608a8f1e942a3499f99ca0f7467049459bd237ca49ec5bd249922fe5298a44905f273c5178a0305f6293a39ad29d19c50e2600a8ed883ef07dc050809f126907de4e8809b12e9016e02d8389198e07da2d1cc43068d07de6ed924503ee0a0a2bcc93d0136264227dce1513c511062208c728713016c6ed827904a6008c6fb816d105e37f434686b509f50bb613c81e98d7e3ad208ec03f20f5016e39a82ed050607a402d8735023a34f46638df7158a05b409482ed0712380c3258b132532049c0f382791d9a476c6218bf1048215e41a3438994e60e222bcd29f0bca181452c42ed823a079c0b68cc705da06cc07a42ed823a0d040b68129198e37dc562873500b607a40d981b706660bb432592991c061af458985bd04fa09bc2fa8e070a2a0f9c1fc8a5485db17c45398cf514dd0a6650e8a3505da282208ec29902da016c08e864b1c1a04d40f78cc7058234dc07a42998e6a0a0c13e811b00b6047494c8cc71bee368470186bd03e2414c137882f0c9605b416081030e6a07a414c83350cfa381c0968a6b007e0f9c1fc8a5d127e264c18a8ed28533046c02d811d2532331c6fb8da11c061af40f8905302de05b432582c11a7e370439a81e9069a3aa428a82990af222fc511457983e23c8432285a307520e8c18bc3af18050a6664f829914f215ec53e429994323c8208ec11d0e6a0a0c0f781e9053106566218344823b07c4663831701ea047419f816d03e2251208ec1951b8207a408e81f1062e370439a81e9133e215453f8a8317b215e40538a5e933f05b402d8b35115633d218bc19503e237040f48317067e04740b68945998e028a18bc73503d229340ca8dc103d204740b681e900b637045398317069a0b0467a431782da07c46638103066234da0cac203105e331c0f8816d03d2016c39a8da11b8205bc09780f504660d7c08b827d04be27c452b833f066a381c6ae8a65156e29ec4cf8a25128a2ba451681e3013605d4142831703292ade5398cf494cb19d42de8edc94af22ac5398cf5149b29ec4cf8a7f128a3b5c54149f193e229ec4cf8a7f128a29940ef809b1dae030c54186f9066a05d451649f194e633d416088ab0cea33b434c48ab858217c2417ccc702da38ec04281ef17b11cd658e805b11550e2600b8c9e847709cc36083331a3a091c8a789f080b7016c1c48735105e383409d81ef163a331c6fb823b112f114c209482f998e0a0c13e81f10b4a05bc93f826e8e6b295c66381ef01ea05b40d98a570e6a383409d889703de2c74896805b0a6a07a441780a71f7a09345218a4b149a2644520858b18ed295e1c4805b163a331c141827d03e236840b781370b7e08ec1374389998e05b41c4873503de38a2241c2031d8217845f443898712016c58e816d0a6a331c0f48df7050638ec13e81f104be114c24185130b460ccc0db8e0707f20f9c1268a4094a729ac50cc45114cd168e1268413127a290c5258a4d1322026c26f4483916634d435e82030aae20242d18903064a19d478182c11c0e120a1c4c05b02763704706828280b7000408d8b1d02da16b402d91e71b422bec10b827880b705b40f48cc7163a0e2488c8b1d02da07a466383890b5a000408d854f14322adc57d805b002606aa50cc16d03d2331c58e83890b5a000408d854f0aa21ae40f88bd9010e286420389030b7a0b044204a198d26180c2b743898b5a000408d85510d720e2471d8ec10ad615b47368fa9119e482462384111482295c50c893f14b61d945294e3b840600ec0428257035538a639d80f49b930d7c7324cd5949e285c1788a02998f073c7144b3583d229ca14cc29919792c760f492bb1979205694289448713217c40a41e983d22c743258e0311be0e24589c16d1bee34f40f3812902de414c589805a87130e2413c8b1d02da07a432588df04b6380c94c8df7166a0a0c89687351a7e361419786b106952cd61c48279163a07a446f825b1c064a6400086b91b0a3dc471d4b1d82da) (ReplayFast.packedGroup 6 0x1ae48f3811b0586067437fc40700b618b4000811b06960a3e2d68908833b0cc42d690ea8283447c88a8ae880c301840ce81410682225a0dac4b304f105060a081b50dfe0a3a0a0c19d02821c6e09181291b251bfe0ce814103ce09cc199805b0366052c1ecd2692231070e8619054828306740a081e71c2604dc03091950d7e288a0dac93d0283067403081c3028204a40368e0b10a505060ce81c3025217c409381b500c200040a083d723f21bfa0a0c71b0282488c1ec471b8be247c437fc71b19d233f46698c010a0a00b40248fd4838706740f38061239a070c42981c3033a079c8e6833d16150d5e3608278838706d437f80010236067470981e71c3206ec05891cd160e0d5c19981c28dff06740da833d06ad065e5988b5512e62dbc0cb8b6086af000408d819d1c26079c70c81bb016223bc394816d089e3ca45838b5712e22d7c5978b5d16b219bc1ab41b5907e06d437f828f833a0184000806d1c9e09e47058691051e005c5cb83371c0d06d641f819d03ce06d48e68b0b0dff20fc03086fe907f06740db8737067a018441f885391be335241fc19d037201841ed405d907e01720eec8831385067648788eb03ba067403086b31b36214a49ec06120bd23ae03081dd112e01840ee88eb11be0cfc0368e0b19a9151e024851d0a8d243e0ee82790d66018475a48eb833a01848da8a18907f20fc17f82f313790fce7208013002a3ada0eec06107e607746f586bf07fd0fce03088df07e629442c08a4087e7067403088eb03ba0fcc522485383e209cc42990551bf2309464383ad2351214e5e78df9184a321c1d68c2e902b078c42941dd91d6243c0ce806100da382c49e89450002016c02e88151c62113c04d81dc928b1b04512493d80c201b470588eb121e2c2c00086c11b3615e4787490f80c206741ed48eb80c2237a0cec001033a00ec487419d80c223ac0ce88978d66297a0eec05d102a2f540ee88530ee707143b9419d91d605b4227800101720254030806d1c9e09e4705869b0d7e237c0ce8e9d112e417c02e8bd51ed6462451b419d80c202540008f0f033a417a44bc897149d249e01d8001121f2dc4797805b01022e3a0cec00100c23dc40368e0b11de393c13c801716161a44359826f20aa0d2c1cb86d9033923ae03080011ee21b04511807c912f2644525903114911bfe2d4827904a61bfa2f7c735148117565cc8455172114ee6e9925a897f07cc8e6428f87ea2f8a11dc2c3066e43aa030c53b0b5e0a3c74f80610476401c88c828f1bd6018411d85af1bfa12fc73b814b03e616b42ea8efb1c5e243c5e144bf897e14ec14785af1d3e018411d90070be22adc0f98deb0bde311c68a809708ee114a2f7c28f03e616bc6fe823b0296175429d806117b5175613991fb166908ee11d84bfa2320a3c2d7853b09f23a7a11dc5ad0b5e0a3c6f581f302ce4734030810b13a61c7429d8001047639dc05c8b7b22022b3a11dc5ad051e37ac0f9871d0b5e3a7c2ea8167026a345c8e680610216274c29d84f916f62adc53d8f551daa12fc11d9101124d13e6000909c80c316b42f7833f175a0a3c2d78e9f0bde129419f8deb03e637f427c814b000216b429d811b012e09e40308d6124ad19ce1a582b71a4517be1478deb03e616bc6fe8e9f09f214ec09484bf0002225c88c91fb1c962e3c046818b049513e62d785ad239a059c09a84f9127a19cc2de85ee912f427474f471d9c3223bc44b45efa39a251229dc28f1e1a37ac4e78afd0a761f947d8871c8a772bf447585ad051e37ac4e78afd0a762e5c2d78e9f09463e2c2f7453b87ea07cc29d4afd939e0a3c0f98deb1c32114c38ec71d2231273e1478f0d0b5e37f40f98001163a0a3c6f585af1d3e128c0008f0d14f2108c7b88fb1193a3e2c0f985ad239a24f427c90a9139e335253dc273002d23ae15b8e2e8e3b0fd46dc8f5b24e917be13c91fb1fd20cc438e453b825649d470388eb188513e62d785ad05863bf453d82a4851f2f4c88c828f16262f4c27c85ef0a76118c865844f164a311c64e8b2123122cec57e8ab889f337dc6df845309f114ee5e98b13051e17bc5ec81290bde0a3c5898bd317b214ec0a5846321964464000811b161e0e448aa87f097b316b40b38e190e0223bc09d845308264464587cc9d16f62c3a29dc0011bee36fc229824d0a7631fc6254bd3962600045e980b896270a3c589919517b206dc1fd4bd996262f4e14781b323292c4e1478b1307ea4464592d2750ada381c12e8bd900b52c4e5e985ad0bde00045928b1311de31c2592c28f16492f4e1478bd3025246525e9c05b17a60fd488c828f24ea15b4703825d17b336f46218b8f00812f4e14785ef0b5a2c945d6c279172f2eb41374b258002386c8ca4b139a6e29e60069098851f079c0e785ef0b5e16b402d8279089e055c1378a79068a0d3c77d828f064a363c717848b002e44042384a798b5a073c2f7827904de016c0ab91fb03ce16bc53c828f00b6113c0ce8e0707ea311c85f8e36851f496c83c8325051d29e6821872d14f20672487cb9704ba243a030c8eb024a04ac0308df104dd17be02d8b2523f62c4c02d81f104e616b40008bd90bde2f4c5f0814b166a44625f0cfe903e2059c70c88ef0276114c6f484131b921ffc66a8bed1c7d2f668fd805b03e209cc0008331048e44645e9c4630276))))) (q (q (q (ReplayFast.packedGroup 6 0x32c00088b722324474135856b1ad6499245bcad7230638d40f780f50196446488e927509de139c0f78dd90dfa3ea445b8e6d16f641545aa4b5f8002156a2d3c5a7228919965aa8b8317162e148ea8b8c8b1302341918bfb031a16241a54251811a080c1918bfb069606343f884a904a219925aed1cd1c3248025acd0cb23ce118a5abcb550afa2daa09fc001067e04fc7664b4f96d615ec5b74b49867e3d4a583c4f707a1229627288a4949f473470c850109d5270633d86730975060e129802303051e9e1a78345064e19fa21fca4f1692293c7268c1b0a7a10fc1aa8a3516862c044e085fd0f4d2b5e1ad8abf83de222a16bc26305ad0ee61f383b88b9f464c2e74a23957e387c57a460f8c1e11324d5cb0702f501ae025806a85d34524174486b860e38bc70585c710d51ade8bf8cc889331adc24c8a228d6f2b5c4d58ad28cd3000441b91af0cce29020e1ce35026e05b470c88ef03de0004138835f19d6237c334866709ea070c41b46698a5241548d84529888641a48618645082214a404385690d6e19a41a64b3b938a391a035c06b005a3f62034c02d06fa37440344a199432382a59ac8ff18560e746124b3381d60582597cd01069d2c96208809108012c866438c25074223fa589c2af1f9d2c3e1a2827911862c1e1298022879f11dc1e7418383060c4a57ec4f71db9061e3b8826f1e3a45a20c1c3450646060c0c3831f1bca3bc2194c8ed21da0ca251dc64b197a2fb445843a78f32321c1d388fe832b09e40ca84ea8bb30d6c13c45078a0e1762511c9b709362bda194c08d065119967c98e070496199424049ef959633024e6c53d087d243648686d51399222e44580f4939b28ec599490d921a2bf4511490d8a8614fc5bb488b819609e22ecc61b0bb1068e0d1890d139a20d44f7888a9187061c4614afd8a822de255bc17d1a7630542b449ef892e127453b47a589121e946f649e78b5e307a4eac6a1099921c64a6901312b5088670a82208483090443889d513de124c4f349f38436465c6f78cac8933126424f89b293db2b94567849915d5099e1338baa93d3089466049c5993a2f941148cc0921f09bc4e288dc90db123424c8bb48043154401045679d7a355a120c86d121d033e067824084d7159c1354919811e2462485c11b0002242a428c11b00022142049c01301250946004825084eb056c13a485b83b63962010c6b9004111f6349847c904b07bc412419f8076067a2c4c4a910b507f61f081fc8b0f161c2c48794897b12f4572490d921a27b44f9848f13d12ab674d8698921b243424e8491178d2a0619f828294f738b478e4a4f968e1b545dc45d799e633ec6778ce30bae30d2524c0d704fd20b62d280d7105928de04f893084d709ac88e4a2584ca09fa306c4f10c1a44f2511cbc90daa2d3a310ccf51a5a187c3108d3094331a5c46e429da1da0a72487cb95121d1046208840f0b420e624f8d15d184e0a720d6c1ad034201424e7c51d0a1234824e1c2d306421a624dec02501a2344a4c9cb6b0a7e2db24b8c5291f89251635a8e78927b17f4556492787120872305c60b1e79243e5cd849517890166044805901b124364f88bca91d71f9483d8cff0259232e2678d4c915f00b40198bd68fab1f545b7489789e243c48f94447886a390a10cc219088e1f92441d16b11060ea41d78c04910734341d58c18905b0cac34c40d181a220b243fd0ed21d51bde37b83128657075c195827a8bdb17b410e485396de271c24b8b66907f47d470848359ed22a0225ecaeb091e2b8a1bfc4bd14d50d961b28baf06fd1f562478b668e3b3d1c6bb83128dff04ec224860f8d1e183a351ca6b0daa28d215ac2b5054204d40b443ff87fe31fa323c09d01bd183e34986970c1d140687682a088033d6c6a28f1c87ff22bc43f43db8f66384a030c21b1c2a197c030423b89ca13bc2788e49189d018610d821919d63854009801512190066030801900b6117c35c83ff00f906760d08e1880330184000811b00b618b42d68909033a0064230844f217e446470383f5188e38da0cec06100b618b46f9800102360a2413986a322320066030801900b6000408d827910a6073c0ea88ef019e034c3d98afa8033018402d862d08c2117c2a8854f0032000408d81f11be6101c330819d034a114c85491b3148906762d681f10002249c776871d1dfd00660ce801907b50676030805b0c5a153c2a88001023608ec0ce85ad121214041a58129068d08ee0ce800100c2016c316854f24b6154435c91e70236100470981350b5a2424280823b068d10060ce800100c2016c316811b0dfd0676030805b0c5a006413985ad1b9244c200cc0190366000408d80191c2602c40ce88df0372417c5838a40803301840ce86b914be249c0008a7900c2067446f86b903e209cc0b387d50802191c22180191489100670c806100b620d44c98400906b000453c806123ce45c408d834d24de409441a832e8fab018402d8461089e000435c91e702361f5419f83311196388a0cec19d03660674030805b08be153c92d88ef107e214e2d682791cba09ba41fc0010236384c058813500c2079c70c84530d72479c19e83330b5a06e48758b0716aa35b4567419d8002016c0ce815716390676030805b0c5a06742a8854f0d72000408d85ad1b2906760008a7900c2016c316854f24b6) (q (ReplayFast.packedGroup 6 0x80c03487f5007a017c3338d1503de473401d800116be100c58588df0bdd01a62b58025010a3a6c0748027017601a41838271065a305481240698ad600940428e9b01d2009c05d81ef00d22fec6de870109de13dc639861500e5017e01d856b004a113c000805f0276117421d8e3521c20cb417592330d6d01ce0428bc1042e08e202fc56b004a021474d820301d207bc02f81670cce042202fc56b004a021474d80e9004e02ec02f830704e20d84812843315f9017e2b58025010a3a6c0748027017607bc2318073178100ee2b5802501d207bc056814b0e76028c01d8b391a1100ee0f7856b01d2009405680a31da207bc2b5802501d202b45c78103010a00ec02f815d05ae094413a42d78ad603a40f78025015a040c0518b8f04ea0b5c193ced10b110b5e2b580e903de009405680a3171e118c0398ed1178102b62b58025010a3a6c10180e903de01a405681670cce042482a8b5f0e5a35aa084c13b026e04d4042877120d2430c2218327117629ec2788e071c1e3e4c6cc88cb08c61ac426040ad8ad600940428e9b01d2009c05d80690002438482a810908ba10ec19682d70d8a02b434c432d810a3a6c138836108661a6216bc0690ad600048709055021210d421d8025010a3a6c074802705ae08e611c83230cf6381c20d818c864f02148128f2309de0e5a16bc0690ad600048709055021210ec01280851d3603a40138217864619ec78b41098ad600940428e9b01d2009c05d80690002438482a81ef08c601cc5e0827106c210cc79191e0817718c43208bf3015b0cb452640739e22218c89d8097021101a62b5802501d2408431284e71b7a009a012c00100d211842ad802480872cc458489c722f22db2012c56b01d201a422e81ef015a052c01d80bb01463c4419383d722c6040c0ae846101b60b5c82a8a91004a342402182711f0e0cc40398cf1124d010e0218279042e2c2c94b854a864f07bc0c382790d860cc403983f285af02b42b580e903de01a40a5803b22c6040c0ae846108ba0004810922909da13647c380250d2209e47668187042e10fc4e28a44821310441ca40ad80d215ac056862502124154548866720aa062e0008b56821307bc0b3813708ba03a40c390692186110c13c81090b42104427a8f870cce232a056c1ef015a1c04034846108ba15ac074809502a2009c186916302e609e40c3818b227608e476f905505ae1ad4431813f1d1e30e20c5c0ad061a01a42b5845d01d209e40c3818b08c2009c0b98095061a07bc788905505af140c5988b6d0d520b5a0c5c1ef00d215ac788845d01d202b4013817308c2025473f9021245213a428a84d918e61a6c3468481061a062c16bcb31138e214c801418b8002062c6ea8cc0831700046608cbf198619bc41a40ad80d2118422e856b01d207bc00080ad22763b7c16b91cd02ce38640c582710d8614a4675905500f9062e8e68edf04f2005c0c38f5b20be473476f8a4f09ee36ec0c542d780d215ac23080e902a2009c1ad827906260d3c1a286b5064e0b5a056c56b00d211840f780a7015a3c442f8847d02ce199c7ff800f220220aa23ec06903de3c44733418b8cca2cc45848b6d05ea1cd2034c56b0316478c07481ef0002036c23e803b0296057428b8637014604942e7827104ea458c15b881d1c7a155c3ae84ed0fe2010c85f80688b9f07bc2b580e90316478c23e815d0a2e117c051862d029600ec13c80bb171e458c12981871eb6008c3f88d091c4e35ac48c89c107e101a61eb8171194e01a45f2454b97be1f8464c451796be062a23ec18b03de000428b91cd02ce04d409b847d0b7e152c31b88b321fe2fb485f8a088a9707bc398816680d747f4368806b192111f60f7851702ce04ec09b8e19239a15ac0c580e9000222cc69a85bf04f231cc78e82530046199c6dd847c8a2f062c00090e085af0c7c16b441596622da45b68b6b082a2d8216bc2d71de1017e100805f004911f604c84b9033f0d9465f418b88fa062c2b580e903de145c09c91cd1c7a0adc0cf451788fa062c2b580e9012a113c0f785170296067c0928275171e0b040b9854b15da18ec2e782710d7a1e042ed463b83de00043588339027e20cc76c8b488a2f11f422f818b0ad603a422785170c7638640f78ceb0ad6189446f90f30cd118ee312800104a6061c01190550cce231a28bc6250a2e0cfc0e146259dbe408427686668a2f03a413c8253030e008c3338edf20aa2cea23ec18b0ad603a40f7919508c6052c0cf847d056e360223ec56b01d2062c0f79195171e052c0cf851704e20cfc8ca812508c60d7c3128f37232e1e0444b847c8c4b02540b9844f0bb7237c2ed45178ad603a40c581ef232a052c0cf85170b9f19cc25d89c506fe32fa28bc18b03de46540a5856b01d2067c227813f1a8a2cec21fc1dd18c9062e2b580e903de054421f845f06160c4418782791396094c011863b0c8218c43d3915d069e0d14914867b0cee062c85e85ce887f10fc2b5815103de458c23182eb01d200041ad85d90c4a0c0c15f82b30802145c3c89055089e391c4868cc08f23094c011843523fe10ec490826e8c4b17641ad89cb01d2060c1a28009001a02b40c584b90c4a32fa21fc35b0ad600f40a889cb01d2113c21f41a39982068c65f443f84f20bac0c18303000210fa312c6250f220d922b5c1ef01ea) (ReplayFast.packedGroup 6 0xd1201dc01704a6008c065800f004a07bc00080db01ea016c459855b23d244b431c82b5014605a42868fc1040201aa00bc1ef0076005c0a380eb0159005e01d80ef001e00ec00b802503de05ac09d800100ee075475e855b23ce4a8469a827901260cc412391188127493c459855b1f4a14041078d4f11ce017c51e8ae115562a1457285c915b1017e3458ac2802f003c00080168077009402d800f007600048f481ef21b6090c445403b804a00040b68017a1b609e2007c02503de03a403a80770306003c12980cb00461f4c00b8f25014e00ec8cd8d7a8077003c06581ef01d201d403b80250306094c01187d3002e3c9405382711f5a192c1c384e9003600040b5813900762a9c4928093078e0fa426a81a2807700940f7816b0272074427485010329005e0128183002e04fc01d802501d204fc0a3800f019607bc03a80770306094c01187d32522358402f88f319a21fb413880250002062c918918f240d04fe007801704e207bc0748075019601dc012818304a6008c3e9801b000205ac414813b164a1f04077804325424a64701864b0bce3f7404784031ca21fcc17c892307f60f32047c25300460dcc06785e080871f044798b0b00d2328200bc1ef01d201d400780cb00ee00940c1907b02d604e413880170c962e741014017804a07bc0b58139002e3272007c0e900ee00940218185028e04940078f25070e13942768ebb0f8a1f6c3f68d7b0106023c04683f704f204fc494400f830a010c0c18025001e00ee160864a801f010c074802504f20cfc6ed818501d635ec0778125028e000400787db0fda023c25d83f707ce00ea0c2c043030603a401281ef02d620a409a8185070e3eb427482c3054a0cc413c418581d2010c0f78025030605ac09d813503aa01dc03a818511e603bc13c83991b0e1f044b88ddb067e13d493a89bd0fa60be41e5819e830b03a402181ef004a060c00081850c96179c5a7418590523e8c5228b6d16120bdc0c2404381d201dc0f7832701d2060c01281ef02d604ec1968183004a07bc0b581390276075402180e900ea00044798399088613942788501042e229488089ee80870ca4021432d9f5a09e46ed8a3a865303a403b81ef064f03ac83d4043830600940f7816b02723274522804315850be625d83c7098106165228a9300d24acc584418381d200940a6818503060c0c18685d904a6032c4748023118601cc02f88f3070e13942738e171b4e2f4413742d79b4e09ba0c2c00101d2060c1878303061a05342ec88e900ee01d41298023030a230c03989c716d62db45848b3116ce2c8c5b08e950d5a17f432b858b1f3d09d61868278830703a42ec8183029a23a4129802311860c441a2418381d205342ec88e900ee032c138818284a30c4413c405fa12213943e09091228613bc278805f0dfd062e20a8a4481d3009402d81ef01d20c344458025057a05a413c82530046143476f8883031503a601281ef04a209d4441803d1dbe408405384ed108a03a408e427586b607bc1288345069e197c121802503de05a46fd813906261ac48298c1084a30d6c445424381d2028a11cc13b00be4a32101c1d1069e0d1427585e5253e080c40482430fa5085e325929f0be9083e2ad88b30c5214443198841228a30f2100cddd15ce15f4567406b9f2a3afc6fd845318e62b0c5b2806b18ba47f4648842d0a1e33120eec8190731070e5988dab16d101ae0358ac28383154c78c410f8bd6329a02ec05d1b5504267d382f905de2c0205dcb0905e62cc203ec395072600248e8403b86ca2d6c6654025804a03ac01280ef029e07bc03e803a80870bbc584403b804a00ec22f80ef09b601dc03a853902c2000413c80431f4a18b469a924f1eb622f44078bd10cf636f41f383f91a5e23fa021c02501de136c03b80750a72010a03ec271050d010e0b0880f004a058401d815b02ca1ac40f78b0f17a2179c161820f10fd00ee01280eb0076053c03b80750086080429c87ed00fa09c43618f871d7617b433b8e1480fb010c012807700ea03ac1008161101e000401280750ab600ec07780eb02c2010c201879908ba1dc42f192351f162514792807c8087010c01281ef029e03ac13880ad97ea34aa034c0ad2375010e01280eb029e059403b81ef04f2094c01187ed00860b8408783291431010e000844f004a059403b807501d609e412980230a7200ec22e80730f8201a4021407d879e311c5ad40438ab607748898a45015a010a01dc02502ca053c231807d01d6080403a87ed0076087c6a284f10a5e017c226403b840207bc6c0803b21da2094411407d80fa003e011800f10a2213440088370b1a21540ef903c80fb02ec03e4103a2621e6411287fc817700940a781ef01de09c403b807501d614e41ec40ad9baa264a03ec02502ca2d640ee8c9c80e73a442004069804a01dc075816102b605947d68d5f09d20704587405f83de1fb447a403ba2a23602012c1ef0ad603a4012805f01462e3c0818275064e017c2b5802501d207bc0518b3902ba00ec5af807c80bf00ec012844f0002017c09d845d1c6a43841ad80011c8e100c8bf405f8ad600940428e9b040607bc03491cd0fea00f402f82711f6640942198073066235ac0e1407389ee13bc30a86990d86118a02fc02500d200ec227800100be118420190bf1c8d017e2b58025010a))) (q (q (ReplayFast.packedGroup 6 0x79c1b9863902d605b495f81d50a2205fc007811b173a0cec937926b0bea198c5f488b31afe166c12443cf84ba17620dac97b1b5225a208ac11514fa124c52d4115891a21d2044c31101d101ae091812700d60c440a481b5257901ae093812306e605fc0f3800f02360f3400983d9022a01ac8f386091d7a03fc326406b82fe0f646bd81e706e6048c09383cd0666003c08d80d100260454044833b02520f3c1ed88b9051201aa1edc9b92106170c2e380ff0c910f661b9805a879f192c7018dff137102260f3817f06e6048c09383cd036e02140448c0b00b50f36007811b0ce21fe21e5c00f04fd09ae206826b081d0f1e00783330756073c14143ab866609e21ced0d707e90dce199800f023603a435c8a5f051f18b4147436f9afe024a1b2c311001e479c71e873700a6159c69385c301460a8a1b0c1d117e90cb61ad805a86530a9c81740cf83ea1c3406743278cfa272214bc2970c190c2635482ff218d0c1e353845700ce3b6a182ce03253236120e7c6b91d69060e0e781d503050be60e78eb885af49141ff42b58ab638cc00c42a5855e221a14cc00f237909de28985588487055c12142718c122722121c00f163908e6007827c84270c2413c4079801e01e2075c0eb11a903b601a90b51afe03b4737420f806a42d42af80811af5080e0d9820182aa052457d41ef86263d9c3f381448213042414c41ed8236003400a8fed1071068e21d8644833f13bc2738f1b09f906562c9876283171c3413f418595da19fa0c1c03702d505ee0ed809b1cb505ce0e187d516d104fe0f18d468267074c0bf82d6822b051c40340f79b2e3e4c7a440f58002046c3178b7512120d1a079cd731f7e31b2074c00f0505039e4e6859081b7205c3e140cb9e962ab2064c511118902be507893703c627fc03180c913ea030407b80e3015e28043708a0b0f1a442c87a8ae909622842064c0c9141e24dc0f1806314221aac87a900f140e3d6c3c587750eae27fc031838b07623b3c29a8acb14164a9422f82830d7a0c4432640c9941e09cc8c48a00818f038c05f84128177354c06f40af8266078c07186df0db61b843ba86cf0f1a21740b984c713aa105c2458469142635c450640ab8d320b4c79940a5856e356a051c00d002a01e2049c04f01b1023e1d5839d181d01de3448e2a80eb1244571405fa4c6435201dc43918e5009628e8212802f20cc48a867e801f003c00b871b00be00ec0078017014a02ac01280010f3624aa02fc017001e069402f80e702c1017e00780170076009405280ab00021e6c3fa403b801e00ec00bc025001e07bc000879b116634d42ad8121014601d47d2817b015e005c05d8d7b18161ca40eb88ed0916493c09a8e6300be0cdc19e8343054a09e416185110bc218cc8a290791d9a09dc6a88e8d1c41017e00780a3004a00043cd817b00ea02bc00b80bb1af607bc4768e6311661ca49278c0b1f4a01dc2ad8121041e14040498d4f04e209bc02f808f147a12d46a88ace8177003c0f781d5018e1ecc0b54017801e0004012879b014605ec03b855b03de05640a691e90616337c0eb88e9209e1f142d390950c7e13cc00b40af801e0004012879b014605ec59940a3800200943cd800f03de460c07a86fd20ae031c05190e107b502b60d08d648147003c06380c90f663afa047c5a304f101ae2aa88410c663622021cda91571009601280ef004a003c02181a101d635ea021c06b004a01dc03a800f03de00040518337067a03ac13c8253004605ec5f8816111da1ca400d8b2503da1f040568fad008623cc079808f080630ac89880bb117d02b632580431a0e0e1a051c02503de003c03580a3070e3eb479284ed1d6205ec07581610e5228ea051c02500ea07bc007807700d603ac05180ad02f620e40b088ed0e5219f45ce926b1f8a23cc02f40ad89da13fc01185f504a6029e1a082788147009407581ef001e01ac051816b03da04ec51d40a3804a003c0b0884302f501ae012814d001e07bc035830d01d609e44d581d680d7009403a81ef001e01dc0a6816501d60d6c0eb817b102613d42768a910e3a0e1c7e288f2804b003c0358129014645ec012842901b643ec8c140a380d60c34007803b157d01ae00781ef00d6028c0538025801e384c0b6802509ea430a051c06b001e07bc05180a7824e048c6c98dd9228623c2051c1ef001e2b5c055806b014a02b4051406b801e029c0578edf20aa01ac06580db95220092035c00f014e01ac065c1231b2501ae035800f014e02b60a886c8814f003c0f780f52306031c0648ad711de0f6c09384ed1abe415454840a3908a3e5437d409984f20c1c10d408d89ca2d72035c00f03de05b40b4918300770c142ec4025801e07bc3f4401794ea0452007c02503de0004007801704a6032c011803b00ea01dc4598d350ab601ac0ac8d7b20f61f4c04685110c5218cc2f3914506dd023600b80cb03de00ec03b8075004a094c011806b02b21f4c6bd907b011a003c000855b118609c46a788b916920d2a035c017001e00ec01280cb04a6008c000855b116608e40f78c7325423e9403b8075257e398c03587d304e205ac0e880ef0146144431486330aae451434c826f047a02441fa80990cea37ba051c16b03a2006c95f8d4f04de08f415282c3032901ae007803b0002005c1298023029a436c8f488e91186) (ReplayFast.packedGroup 6 0x2a64007894900ee2a5c0618a9315421b0c8ea8a9f06ee3a7c54d848b013605dc42d401f954201dc549800f1bb6491454685cf003d01de5508a9300ee113c22b8a9d248a003c1408aa1152601dc22784571bb62a7203bca9315422184432800f129214ec54e86a703c63dec3c5878d0eae1b840638a9f0a7a15144fe806716e6188c03b80df2222142c17e87cb150a1d1c19f85870ba62a8a2a2c00f0a8a2522063c5990a762a74549800f12922a843538f7b0f1a1b840f189fd00ce1d641c580c68a8b1a9c7bd87930e862a3493389fc8a772a8454983fd0bb62a7c13c800f12923e1c4fe848b00ce150c2a28a8505fa08c438187070f5e1f343428aa3221239dc05c81f70a75151619f8aa30b02151454a45db801e360a2e7c2ff13f901ae0358ace8b972b9c6068bbc852326044bd8969052224d22e4c99714d628d41488a708383070435989d28b8f18e428985590ab6165c29186b31879167618e80aa8acf267c33f452b82ea0c6200fca8d153e2a5c00f894889f745547a544838906308a251cc9d010727a463740818102020c0b04483985e089460e43b984c64682086cf470c0e043456243b793e232321c7c1770ff50dde35f84a31d3d0d96359865d20f10cae02a902a863f3fa4926429b8f2e3d8480e8bb484e33fe4125426d893a077c7708dc31d0107b65738ae123aa2b620cec26304f102f61bb91e7017a1af40f6826d241238540ce82631d761cdc3f288d884db07c435e813923ce38f42e5832b04c20d920cec1f10d7a479c18592091c2a098c75d819d09f507b605e81f10d7a04e48f38e3d06160c7c62a81d71c2a124a05ec1ed0272479c71e830b0c12003c1368021053631541cd8c95017a389c13840bd8a56046c33e85e5100a120c38680bd24a109b61bb813923ce38f4185800f068e0d1435884b503ce0e3c0e9805704da1a541dc905101464732136c6b10c12046c9048e1504da19fc06d859d2246223a1c7c6b104f60cac89b41ed86ee04e48f38e3d06160edc2e190e3071e18d40f681f111da09841b28c5509f50d960f88e3d1c920d920f6ce3d0b860ddc00781ed0c6e0c2c304800f00420e6c52e8282871f0ddc1858609071e4a7c92a8566871f0ddc71e83b70b86438c007811b0c66171c0f8838f1b42041c6bf86708b8f38f41db85c306ee003c2e381ed868e0d141518e490cfa07b22e3c609076e18cc8f385271c7a170c007811b0a2207d46ce8282876f0ddc185860904e20edc48186490d62159a138c3770616182413888cd0acf0e6c0108346876f479c1bb81391c7a0c2c304800f0c7a0edc08383b90b26098c13e43b99a3e24ca1dbc63d06ee479c1c78e2706ee38f4304800f24120c841a3834520a219ec0f6c1e703d90e3e8f38527027238f418581f10ace124c131832b24110dde09c91e71c7a003c1bb82b71dde40cc076911886ef38f415c8609071e439c1db813923ce0c2c007811b05061ae407f8847080e200c72288cf04f2113c1a58c1f09261dc47ad88e50362371c7d28377077113fe2b1900a822b13fc08a8a76896f118425b45a782a619c22d1c35b057a0f3c2d18155205a02b45fd88ec8b470af41ad80f501d1164e2d68a5680ef40f429e80768b233c9485c458d80720a622c4c4f710be3fa21bbc6b90a9e15440078d7f123604e41bb90290b120fd2135cf5b24ea09aa06ac5991eb603522c4c55111f115ae1f592228acb018c02d45558c9e29322a9c5132255152e12d8d1d04f20d741af836109f51516007854b0a8a25222a5c273248a117422781211d62003c2a589d9173e298c5b08ba3167a25dc0ed85fb0613150c184454b83e63bac251924508ba1afc7c58eb11eb60fcc0c38d9b0646114a2a2c1f31dd6128c2458f8b1d62268c5518a9715362a4c4fe81770b32019c8f786ef0de61df43708ea314ca17da29dc35b186914262848f2c8a73149c7644529a0f21932113c3ad044e4a1a28bce070a1f351413c8089080230fa088c00f237a0444737450d86ce22b2281cc5b00562f9227fc86d10dd13d65288a2914861c544c844eda29e3722275c03907b5136e468854489ab0fbc84e40cf801e02e200ec01d019d042e1b5810a86c3074c1b0444183e221aa0e6c1cd088110fe35a843e8927015c7bf426780ae099a241c00102361acc5c043798a0a0de2192c3251c7111f65418d1688d319e429d410d83960432195c5cb065508ee27a823a88830754220444d8a22120a21fc65d22f910e6502895115521dbc5694433807e3552214cda3140505be031816e84ab371412a441b83ce20e2071c0e30f76213a120c48b07ee0902021c4bd0085105e4a7809b13510e861d086d31fea1e1220ac5131c65103e4f385648807003c80843db80a601e21eccd6b0c7e016a1e3c1d31a7610421b9c811003109260ea82e51889061e3b88f1d239e061a0b4c6c104e617b2085c1ff1fa503fe35c864881130a0c13c859b04dd01ae5c38b27161a3ce45c2404380862b4a010c1e7001e05fc1b9806b078e00840b492bd02d60144188862f01d2046c48485990b3635fc06c4021878e0dcc035800f023600840b685bb00d60dcc010808902d900861b98337078e01ac0ea824903ce4afc0bf800f029a398c45c8d4f00420cbc13780ff021500861b98249029a0ccc6a783c7001e046c1418ea70041092619b83c700d6)) (q (ReplayFast.packedGroup 6 0x36617382b90cfa170c102851503160a8c14f8f81001a006c2f98c8301b20fda0c5c18b001a3ba20c5c5c305720a8428a86790cea08140c585330b6248244e9418b8b860cd428a8205031619f42e182b90542145433c8675040a48240cf8cd885cf0b9c19a828301560b9c53c8f71066a19e433a8e4f0b860ae4150831d040a14442d68df313860b6c6928e7f06e50b9e2e182b9015629e4151421d8a2241e42ab419d9c2a087206cc6790cea48244028aba8157170c10281d1068219d41a186790cfa0cec7c082a3053e006c00a813d033a0c5c7f68dc707d603640e980ab05b60dbc8e982e686df03b400c42e7833e0f52132c5c3040a422483285150fdd06762e1834306760a8c14f8015003619e433a8341033a408c16980ab0196022406cc26501b228920cec5c306860cec14f82a3027a0d041b781d3033a0b9a1b7c33b0b860d0c151801b053e04f418b8dc7048a3fb433e82051a4a14541f8424584ba091218bc33b0576170c1a1867d0546003400a8205083503662cc80d885db0b6c297821f002a43aa123c00f150107462ef85e5048e0742140c001023614ca0e8c3410cea07440e9426d907a4a3a0e8c6b10bce074403680e8848f029c12980230e1907d60a481470296016a0e9c679187907466ba89d2815f02bc50141c19076071485941bb8a2216f40fa41a788ba1aea0cbd0790ab105fe0d9824282fb091c276926909de13dc09c8e1c826f1ba4131863e81e335d40e085f0816f056c15a40778732102c394406b94be03a201dc31701e23ac40a781e7001e02dc18b80f11d623c9401d84611cee05f409b80771d620c5c0788f2502fa372c035846100d105f618b806b234503c6035831708c2156c035803b05020c5c22e8eb1001e03c425381811d2644947c3868d1d5612140438fed04fe383c7ad8b06826f0cf403580e881e33ac473b831708ba00ec03588c720aa03c47f8838281e341540038c1280ef17c45aa91f11a1d01ae03582ed062e3ca4035807701e2053c0d840f1862e11848fd8eb11f82003c07880890032054401392bd1b4d03c6293927b036101de83a8eb1062e118401d8f290d7e01dc73b8fc100d6003c078825d026e065c0dc8b20826f21dc88c40f184f201ae35f907500760c5c2308eb100d601de2cc92c71b36104c8fd8a2c80d70c5c73b84610d7e0cf42f8827320ea0a0422e8eb103ce003c08d833300ee16b4078806b026e028c2c884230fb904de18b828104e61afc19e81e71cee118422e9075066601dc078806b0b5a3ac401d85d9003223bc003919311be304c21440f18b2e03c404c8b5c80ef09cc2d891fb1fd219ac34c89010c2a1cdc75d806b801e1cdc1b7844080770c5c22e8e7703ce00ec25384cf00ee01ac2298d050b42489c18b8eb103ce117401d84cf1cee129c3b8807714f608e2035c317007611743b884a71d62079c73b84cf00ee29ec1408461001e074c0bf8e4100aa01ac8228ab70812139c39b89111fc101ae14081d103ce0c5c01d84cf08ba39dc253817f1c8201540b382eb1d6200241c1877100ee29ec0d381d3246e311c1e58737067a01aa03bc077072647840bf8dee80770c5c22e8eb103ce00ec09b886725820e0c1c081d302fa060400484e707a6104201dc281062e117475881e7001e00ec0a780551f8a1f0427783c7037602de01a80b6826f3ca47c383171d620bac13687d1026d09b60f3826d034a20f2136c31708ba3ac41ca839909de0f1c18b845d072a05440f38f291f0e003c52481d6826f1174230800f04d900ee0f384d90d1a0a0418b845d1d62059c4778e19026e430c833906909de13c4208803b090a36ba140c1a1036e003c18b8123024e2e3c2598f871e520a0229dc2ad18ba325c58c914a88ab2b3c2c08aea874b18fc8fd4317801e49142c7426d970a2d5459b8b8d171625d422a80e6811f301c13683a9011d09b613683a507463022136c3171a0501de41e8394803f007c007894900ee0bac1888a8d03c20d4c1368a93001e252400f807713fa019c1888a8d05d61d043c786e30ece2a5c29d8545153e1ae40669245153a1b543578451153204344d1864725022a546a18a9a8a8b1cf438280670a8208c229dca93001e252400f807706222a344fe87410dc61d9c54b873f0f6a16142cc8a9f0a824b7a136c01f00ee0c4454682eb089e118436a8a9c80ef007c4fe826d089e118454e8077151a1b5417980bd151101de00789491526007c1368461153a117c54c844f0d7a07c405e827d15121d9454b85990a8a2a2c29d833d067e268c03b8aa28a8b003c4a48333066a268c551809b0ee6205229dca8913fa2a141778a93001e25240338a8b1e660a141db8bf684db007c13c86bd1526003c02d827d04da192c3268fad254a23ca136c01f09622a4c7d2924f1d19031e459860301fd01de04d826c803f003c4a48077152e030c5498aa1003e2a74007894903c60c1c4fe401f9542007c22e8a990bf6031c546800f12922a4c227853a818f003c4a480c7154639dc4d181db003e117454c844f00ee2a5c0618a931542442454a809d01c227f436f80670a8639d2063c01f08ba2a642278a93001e252403b8a971542031c54a89fd00ce150c04f8e710dca037a29dc9fd0613078418440c795421a74007894900ee2a5c0618eb11346031c41d8a8c818f3ac44d1801f08ba) (ReplayFast.packedGroup 6 0x2542050c0a108090b5604d8e87057339a478441f384be092c32d8698811b07cc7e3808d07010a3e4e28415217d095683b805a8483402430a423f9d7e0222102c5130d7e16b41c141ad9afa3d2a096c01b010a237207fd1e30031033612a86da818f0aac61040718d26315417282b71265014608d80a31afe169a027d15f11d5010e35c800f0146010c22f8551122e046c147854f1f8a190c2308637089e013c6bf8fa500a203548f390eb17da0b0c0578373193901462a785510c5a37cc330840708be11844968475188e12dc4398d2f1a35010e2a78551001e046c028862f1be61984090830f0146164c20385bb122e05341888639009e35fc7d286b9069201c41028c472202010a038c3fb08ea03340d84051a232003c05e8551122e028c35c8051123a04840278fa50a9e046c22682b911821fac952856d11c60ea4623868b15822b345698ad112a21d9455440518aa2245c00780bd009e075417c80a30a9e1ae408d858900a211341928e2280a3003c0908551122e02f4731804f01463e942a786b90236022487f833d067e0b9c12083f5098232fa027c15902b606b400780a3006e04b42a8811b0d72230403c8053009e0cc411f404f82a600dc03c8051009e09cc1b09118809f003c01b91bd02b2056c0d680c70146051c0388153025a383c6bf812900f201447d28053009e0d2c15380ff0cda389419f8339031a11dc2eb8c471d1a1c4a0d6c03700f2003c0a980510aa2153c35c862905aa13dc7608c1f0ade06b440d42d58a9e1ae408d81bb8b5a06ea027c04f025b003c051803700f206b4096404f801e028c6bf8159006e01e40a9805105aa014c027815b023604a442f856d078a0634198808885ab3e941fa4031873200c461789cf18390a469258412842f13942788605042d06be4ad887108a2255a0c3cc250f3223fc081851b0a1105ce00080ed02e6061c196800100b60afc72786b30d7217c20c3ce850c72016a0b9c00110ae48641e380870abe02540b9869b0d821acc35c85af11062dbc5b4897316da2cc40f1835910961d045aa878f0dc63c245b083bf16ce123c1c78f05138e494c63f417380020f1c1da809502e6220c2b88d9b12e62db45b083e10c420d6c59841738002215c1e381af24320ed404a85ad00b60d6c2ec8291030e38940b94187a44a17641ad8087019609bc0c3850f05aa11246e38a7908f50a467ad824d16c225cc1f08b3082e7016c1758857244a110c6e38f711b620efc14d82910b9205cc0338c16835f00040438fed017221a473981a5035e16b402d85d9081e1a4c45083a50fbe0f446888d14881f176420780cb08f60f4478e84451eb5103623e8d4886cb0fbc7b880191d6620c215cc6991c0611343244225801a49ca012c7191ab20b1c1129037000a0092072c13b01ca112a047c2b90b86023c2fa431f8c6e496c18f85c106ca156a205c6371f82496c29285230db23e2c20f40478a4a430a022c045008e1be2204cf1d187d101651b89d087f344041618ae88483122c243824087cf00542df43e183c2030c2028ec6879700cc8534399995632a46528c8f0eda31aa1c1cd6b032d0c8634c832120a100269518a6a800f001c1c084e5070600241cc843519750f1e01e856a8753492c20640e383c6038a1b9cc93194e330c22d8c5a84f703bc076424580b6144431b82b4827b0c7482180851b6a13dc12282a321c609ec006813d139621621b7c8ef1f56006210dc21b19d643143c042e78c52307c0dd42df97be41bc5eb422b84123de4393870704550b764058d6a857728048098a0e83ab072c97140919ac2061c04880cb1c0e0c8c688413585ba014c0f8829f02d6398c70b813509e2075419f90ff0db21af418241d583e20b740b581d5053e1f8c70b84f10a5e1394731827300c6081c2808217114a0aec27284f1042e229462e8ae9127a2aac5738a0905ee35ba16ec053006e01e211dc129066608ea15dc44f053e3e8c70b84f104c2398c0f887e306b607c4227829f02d604d487f88b10a0214ea14fc1f1027240d210ac51f042909963c3878d0e561b843bb831a81cb003c08d813b1b7e38040b580551afe039205dc0bb221500be01785d508a2115c5c942058d3219842b441ab969a189a0cfc3e1197d055e492911882971da448340eb9d3e118a06cc2df03ad015e0a5815722c6046c12181ab00ae1eca055c63708d20c7a047c675011e0a7c33c92090576170c2f282050a661c3413c914524a9023e15d82b90cfa19e42e18205011e3ed419d80ab033e003c17380ea81570ae42e185f30572023c7da85c30542006c18e867d01ee139c28885150156003c17340ab984a1e6472b83a9078d023e15d85c30572438c33e867906de023c0e982d305ba062c06c80ab05ce099426983fe84cb139c075cc2b063a3bec725835d04f50366075805a811f0dbc15c85c3001e17cc06c82e70576170c15c90e30cfa19e433a8511084a35c4047831d066a0dcc141408f8b860a8c00d8015014609940ee808f078f0fe41f38b5486e70b5c615436f801e184c0e982bb1e7e0ae46bb87e70cfa170c08984271d2e102433a867923fe206461f90fd11c2022215dc00f01560a7c15c85c306de0aec1518345001a005403c873686df0cd433c84691c9d0a7e007829e862f0c7488c429f85723ed418e82e72231062e2e182b90be5)))) (q (q (q (ReplayFast.packedGroup 6 0xbac0bec00f230e32720b4cbb905fe29aa0b3ca5505fe2e320a7c97f12d20bfc4a041418b5a0a241ec413182620e7a09bc25b223104c613d905482573cdc06a412993ae3d3a093c0e514e504962728492816700c40a98147006e003c8b180b28247192c537410187260e54278921c81d725ec4bc89348143101405082e481cf45746b340c7859e29d409b4093a1763272048c35d04fd01c61568399055101860488f5a809f09cc02780711bb6118403040719bb6013c90b81f904e600040a78d7f04f6024c143406184f647ec1179118809f00ec196804f00e244241bb80c703f20184198838902d101c60278273000202e40388019011b152c88c4071811a3f0446f404f865a11840fc8273009e0cfc198817d00e21cdc121812b024a0adc6208e2f0c223ab42cf89271b4a0ddc7e38b2109ea27ea038c1f904e60cb4230804f066205f419f800100e224fc05c80e7131a30ca073c941003e29c45158cb514a901c60fc832d08ba1184027833f066209cc0be80010d860ddc7c383f313e60d9400c8a45074e08148fd8fe90cd5013e1968061003211840278fc1024644240a08cc2809f07e4139832d00c20064027873702ce04bc22e8001242e113c03880e71272287c50d8a1713ee076c04d80c3071a1b6c77940e7948a007c533925914c501c64978987133226444c581951329013e000811d1f56485c027406183f209cc36180610e6e04e43f288d900e20672063c01911be478c2898205035a1ffa004c0c700120d0406380091cee29ac2468a691cee29ac00789411a96060432e8a350d5e0a0c13c86b30b36027c34c81cd1d8e02fc0f381d68013039c0638009001e122c794828281cf49b400440c7818e265c24f8a70818f049c535848b0d6a39e4094849514d248342458129092a03ac4a08a45146a29b404e84d714de01a4917845d089e299c07385fb05ea0bec5048339145605d474a8cb10e821ce434380c70e56040418c40eba45e135c22e80ea8253049c78a899a824f0f5c18a41238c6e496c6d985230a42074a081c085019503460078200819b06e427e40c78ef21b8c21881c7037e0382032c337018e0c0c175803b001e033403286a901a20d5439e87c90daa250c4b2854304b1034603280cd018e0c0c17586d5007603442fe830914d503460f08ffd0e7a1c1436a8a210a86019c1184065819a031c181830d05d6003c0688065142a019c4b04065801e00ec2fe8103127625ac4b387f70a8601943538e2b212e06fc0de87c70e461cac09182cd05960a341a1896f0caa0c6c2bf820a8207019c51a40f18e1208c2068c03b061a034451c8303160603342a180c70bfa0bac07883430355034606680c706060c34175800f0d4e034449d89610a86425c078c7cf0e1608c2068c6a7071e403c068876f150e01cc57f40d193f201cc51940cd818e0c0c187830d0076003c53780d112da019c0788a6f169625b458f80cd03ca362c0398b3e81e300ec5a5800f12da1b843c68f7b06861092066ca8f160a04fc06082350199034653782eb01a2019c36a898281a329bc17586d5024e260a063c303061e0c3417580c7066e0344078845716560c34187844f168e00c418181e70fc6003c187897f05d634cc39c872b0e821b8c6d5848b061e003c0188063061a0db406f8095224a0d0c13a80bf050602242cd823302063b147ae40f180c6003c19b803b01e229bc4c18b4b024f07841a987410dc61d9c3a28ba700e62a92078c03b01e22d0a091c28b02620b2a078c063001e00ec95d897b0a8603c2081c0bf038a342c13740f183c23ff439e87050461034601d83fe818f113c018803b03ce3e541ff40ad8c4229ba018c123024e07d401892bd09660eaa018c23b015a07d40948123024e079c00781a103ae12cc1a3821904fa00c4737874d003100c601881f503ce048c09381a103ae12cc9348129036608ec1a3800f04fa0c94056821908523d0406380d115d2282417b8aaa81a3003c4238e6f06dd00c6094823b068e07d40f38123024e06840eb84b324d206cc19280ad043210a401880f101a22c6453740f18d2e1a4c0db8123025232fc11d834706be02b401d84bd079a103479540d185e20bf450e40318d2e1a4c0db81f503ce048c09381a103ae12cc9348129036632fc11d834706be003c13e8325015a08642148f410236034401d8617096209b441f8d49097a031c31580f11dd2061c59a8103001200c2063c0c719160aac38b41878c2e1a5c349862b01e23ba459a81030012061a214cf451c1508ee0fa8123024e079c1a08279096606840eb40ad86b6048c0938279096602b210cc1a10252079c10c823b13c50f360918127025200ec0f3848b097a27b40c08f35079907960f281e312d910963578b5088471acc2aa441b9c0e446413d881f1e7605ca208c1fd09c21b32012c2ab0049015e007805685db1a3c1764227805a089a207c6050a510e160fd850c83471a4c0d1412d801604b21b0c515224d072e0e58360839b17140e6402b80563ee2079c38501e50f8608d88f685af113c16b41a38d1e068a0c2c6b1030902b60aa80ac878b0a5417043a9923a0b6c190439985560abc629438fa216354c09f42a998c6337415482ac8703010c71940eb8d6603aa1a4cfc50ee20062192c35b2261031e61180c71861086e1ad8c3680c3018410d42e58136) (ReplayFast.packedGroup 6 0x2f404e857b1635027600e834100d202742bd8a70813b00741a0833d00d202742bd8aea813b0c440188021067a02f40f882ef050a0edc477829d19b50076034801d017a0c4435e89351376277c35581e3132e027419f8335135e26fc177828501761cbc3c58d9f0996277424580f719b502ee14287210e4a0ac48ac85d1119e276a04ec57b13c9007613e8121013a063c034801d17761a7c538898103be3b4c261829b1d3a2e944648b6e803b0c4400e845f017a048419a833f00d201cc06d80bb017e327205dcb09162a2c4405d896281b729ac4a08a67148a39ec53140bf85de25545728ad9158602ee0ed86ab11910076090818f06221af402d81350176007402780b903ee05f4241819481770cd419f8121017a0c4435e8069091619f46a78f33012625547698ae4803b016c05f86750bbe179405d840f003a3d3a05fce250c9102ee02d85e5070e0fea04ec57b00d301a404e80da80d302fc4f0800f12fa2efc0b581210176172c2f8855b00d234c205dc00f03ae02ec5de8a6d01ba0bdc05f89e1001e25f4186809b16d6156c034806717fe09ec10d40dd848e2efc007897d017e278406e809b03a649b405f89e106622ca40ba81f481bb2c5c18180bb177a091c5df869d017e2784007897d168a3abc3a086f501e20744801819b038a045c06e81d300c612fa0e8c0bf13c2003c0e840f1817e27845a28eaf0e821b8c536800f12fa127424f8497176e013c5d88ee316d61d9c5d040bb83ba2d1405d833f177d02ee09081d2813b02fc4f0800f0176027402780b901e1074e05f89e1001e25f40b5cdb7176d02fe06d816b03c22efc350800f12fa078c0f28bbd067a2b9c05f81d30042122c05e84ab1652132c58b8bb10f0e1cac7a141e583c22efc3508b6b001e25f422b8f7b0f121ebc0f08bbf017e074c24584ab1762194c702833d15cd075e4538b4482d72edc42481d281b707745a240bf817e00ec5db80db168a07845df803106662ca4007897d03c644945d88f83091e1e1c39588fd1d8902fe06d8b4500762edc0e981e1177e1a84018800f12fa078c0f3890b012a069405881d7017e209c370878d099a113c1ad816a81b7003c4be803b176e078c35781e5009e036c5d8848d09961e4c3a1800f06b225f206dc1e5009e00ec5db884b177e036c25641e580762edc3578031001e25f40f081e503fe2ec45d0912501861baa0ffc1e100762edc3578031001e25f448581e51762449404a80b11b8e3b2c06b801e83cb2efc007897d03c63e0c3c987431bcd077600788a6817744245db833f15ce07c4007897d16d6026c19a8b2902ea02ec5de8311017a2c5c1428a6d00ce0bbc0bd83b7022e23bc14e8bf68177003c4be845703ca02ea04ec09d009e44245db800f12fa026c2548bb120761bc43c486f30dc205dc245814301be07742278063177a0c4402d409d891602745db81ff02ea0cd459441ff801e25f404d81db0332050c61d86f3089e1a9c3708bbd01be0c442b2409d8916003c4be809d094a2ec40bb81f5801e25f40ed81990de61b8406f8b6b03cb019c53640f1867e2b9c0f280f1176d0796007897d013a126c61640f194da003c4be803b09ae27845b58069177a019c17e80f10c8d036e02780db1e262eda06dc00f01b622544f040db8936036c59483351b522d1206dc49b001e25f404e865d121605d48ba8c3b1f3a113c34d86af0d4e1bcc5a28bbd0dc20c442078f0917420f2406d41e1801e22520eec00f12fa442c22b8b6a83a70d0402f41d1813625f20e6c0311c25071e34086870b5506fe3e8804e837b270c6cb41bb82aa04720dbc031014906ae0188432820310d4080418183fe324a068c03101a1059e02a81dc827f3d6c2ec410d8b5e06ea071c0c111290336828902300363d2c04440c1823603040e886b1080e153c2a8862d0c5e0334021805a818348ac2cd80a6809f29545aa80e3000225d4033816705d6043459b804f171209cc00f813f0dc21e3436d8dc503c603041838b8d096202f45c28b0d08a208247bd86831c11038e0b382eb16aa29545c5854103022e24007897504fa019c0f180e317063d6c1c587591dea2e3422780bd00b635140be84a283032d5452a8b8b0a82003c01d8975017207dc0338c2f02fa2f320b3c10d166e0d6c52a8b55001e25d403381671716150467c817d17f9059e52a8b55001e25d4033810d166e09cc027801f171203040f18307171a12c405e81b6821b059c52a8b55001e25d4033810d171a1aa477c91c503022e22086c16706a209e400782830b3629545aa897500ce289c0908b890d5e1b541b691c508a202fc4e8810d1709059e52a81ab02cd06de5c2822b161906ce0188c6c83570bcc05e8b0c834f3d6c3b881a71e3e156a0d0ce330eba1ae414b8281241106560048c4c80ef20f403b41879d3616c2001c6ed0005060601d89d082fb05f4090855a82fb21ec83b817d188e1f440c0800f249e34d42ad8d7f20fa3d1a0c0c17d001e41dc6238d351afe3b0c1e8417d8ab605f414c800f00c614d45c48a55171625d40718b831eb63af400f91e70e1e2c32071c0c30b16038a0bec00b006a156c0be863d0c5a032c88c417d82fa00dc0c3891f159e06042ad81871172353c01b88b3001a003c513920921fe0a0a0c3c181006e0be42ad800b001e144431986290e3e45140658ea48303)) (q (ReplayFast.packedGroup 6 0x139c0578e4f0c7e065a057c14d0d660d2c0d883f71f7e06fa040c0811e9d01e663a8ca2805f15b4262400d805e09ec006402f801e046c05780ab0a2200bc29285590c6601e40b68cc70e9a02dc2d6801905ce373a05bc511225600ba03cc5250086155a017c0af0156144403c816d005e0e0438f402f805e31ba03cc00d005e00dc03c805318dd0036057800c805f02bc0558511005e05b43a682b5015602bc0178cc70a220a4405580af005e05b410391e709e618cc3a68019016e093485f8535148e29b450b8a4b043a290c2c585ff0d5619443d8402f801e02bc05585111f4a245c6bf80bb005e010c6ba847502f900be05580af0a22245c05d800f1afe3e9408d91fb0ab6182c922802e8177003c8e18183082500be28885590a4637cc05591fb08ea0f44623802f197902de055812124860322057c2bf1139029e09c8bdc81470f2c62b409da08e0b8a023cbe51966364462d400d80b60914774840b001a0c7a020c00f0abd005e00b85270082000408d80db1d0a165406e4041802e149c02384930081011e00b80010236202c02385ad07b1011e81480428083005c0008041008e3dc475982730d6602e44198527043e29e471985130b5a47ec0829029014e486c6b080a307da05cc32781a7089e063401380af029e0272057c0af23122d0465f40af968629ac5dc82ff00ce2ff2053c83323fe09340528f0b0cfd029625780be814704ac06a80bb0801011e00b85ad008e028c8fd87b72231028e359865f0c9e0ce42a5832f05b60f9c1d44047808e0c8c88c4047a3f6369c88c4041802e149c00080c123f6124c19d87b724fe371c88c4017808e0d6c0208001008e059400b85ad02360b7413c812d0112028c8b08463215210ec21180768147000400b80410b5a046c16e91fb008e022419d8065208601dc0f78462813b03ac4ce40899cee3e2c05c4047802e000407680ff002d01062d68017008e03fc35980410d32011c00b800106b61cb4101823e8083010402380170002148c71288a9037205cc00c824d0bb23dc46b08db080ef1494000827908120222020c047002e01048fd80010236043429291e30499011e00b800101d9010600b8001008e03b402040478aa2245a020c0010236202c1ec40178002046c2d680171016010c1ec40178b5a011c00b80010236027435991fb0082139428980191afe028c05380af248a03dc05b8d4b0cba1a6433f848b014a07545b1807707a1029605180a5113503de00b80410b5a000408d809d008e47ec2728513014e00640518d7f0d66109c32e867f20fa04fa057c0170082144c2d680010236027402391fb09ca029c0df80170082144c00c800123f635fc057833904964462057c5ad0cf6005c02085130032000408d809d008e47ec27280a71afe02bc21f80b787a604fa057c0170082144c00c815b0b5a000408d809d008e47ec27280a70a6a2fb42fc800115d202bc8da895122ee2b4a057c0190002028c0578317054502be2278e2f06e602ba053c0010032028c6bf86b307ae3e2c41983fb07ea122c33d842707aa470c01b8077089e118c5ac842b154e0a8403880af06e6106203bc1d505f2104c2968077154e0a841ae8071021237842384041802e1acc0cb8677016e0fec7d2805b002e1acc0cb80b70cee0fec1fb865f1c0e3e947c5865d0d2616b4359836f04de029c02040b78d66065c33b86930b5a011c00b80010236027407b8fc100321f4405b80a31d3e382c32c8aa717da10e41fc40f784aa06fa023c6b30a22011c06ec0010236202c6ba4041a3f6000408d8463027601042898e611caa08943074041800200641fa8d7f014611d40c6847b247a05842929224802f010400b80dd022216b4000811b16ea1acc33b81970a26051407b8d77009e40b46238339083505162d6800102362dd43598677032e144c237813f988e013a088c5ad0002046c5ba86b3002e010406e8677032e144c33d80f70c2640b4922924081ef0b5c6e6804e81bb3f040df4041802e3f0407b800101ba005c2d6811b16ea010421f91fb009e311c8228a2d004d010607b815d000205942d6811b16ea19ec020867706b6037400b811106860ce415982790972118c0a88303087610dc03987a51ac6243a088c5ad0002046c5ba867b02ba0d6c2458165089e0bac816861305a6440473e82bb14fe06ba07bc017037d03762d6800102362dd43598511008f19d40cb40178b5a005c023408b8fce1bda00bc00102362dd43598513032e19743498e611f4a3e2c04e8e551f56002c0069273083e171c33d83f7002e3afc67b40478b5a000408d8b750d660fec1fa84b50952022c1e180470146059493980dd248e03c616b8cbc81bb00041ad815f02ca028c292924f00ee469c38e40479f160fec1fa80010b5a046c5ba84a901160f0c33e813f008e122c1ad85ad0002046c5ba8525244a47ec17586b30a6a02241258dbd0196168c19c831d00ee17e41898ddd03b2051457481af1bc234648bb8abc808f16b4000811b16ea14949128463008e0e4421d835b02ba058c327804105d2145a045d1fb07aa4a9c009808b1afe36c4013824c81b7205c74240bf8f4219ea05dc6130ee102966bf83e1028e00dc0a980a500aa04441708240813b13c427b84e914b23fa2010c283003b048400e8341004201a404e857b1659027600e834100d2) (ReplayFast.packedGroup 6 0x47ec0068273007e00447ad8beb00a200e2008c001001600547d2800d04e6046c2928349237a015409d80370022055a01fc00b1f4a0fec00a85af000235fc8fd800d0b3609cc0ad80391eb6035c8e180a708f2058201cc0c502ad00be000800b005e35fc00d8375002a47ec0069119193a00fc12e824b1af60c741b9402f802a04dc85f4015802a006c005800d0012166c13980010b5e4464661825d0b46033462d9101110e03ec6494015801200046148015005e15e47868a40805f005435f800b1fd209cc00b803b1bfa11741a5834f060637a401c9118802b002c53782eb23f600342cd8273000230a42d79119007e09742d180cd22020054017804b158a15e2017c2eb0002005c22b8ef9147e294c4898db700ca263a00ac9431496283c04d80651335002e2cd8273000230a403681cf03d2132400a800b223233042a5802f1286292c04d899b00ca02da017cc2905d602bc031802f145e0ebc351402f94de36a436a8ef90916113c0d9854c8017073c00a8a6f0b3613240f48273223233042a5802f003232741ba80230c3a017466185f11dd20cdc005827080bb44642a5892500ba145404e402f839e0054537859b099200bc0ad88ab0c4100be0368273039e07a400a91190a96382c12e859b099201740f3802f035205840938cbc805f32fc60591250266045401783f680bb0004614837f017e026c4c7805d133500561398c292232152c060400984e630a400a8097013e00241f1801a813f00046149119013e152c05f80c18946432405740bf927636a44a1409787ae3f046148dad002a09cc000809f036900561eb8c2903d23f0462387d12232025c00084a703ed004e000811b0086004c2cd814107b2202c00a813700310056139830f068d004e02180130eba094400c4013842618242a88043001a006405f8eb3002a164c02180191d66004c0068551017e068414a8ef7223102fe00c82b50eba1ae496140ad89920832052c279161620bc17580a50272000459c8e0b078a184403691fb04ee092c6bf8018814b166c41782a7161604e400085a905d6446413d81cd00b602e422782430a0612fc723801b01d617442088d01014a32fa054c0312249024e1538bed0126041c1d440a78d3210ec0b3408f835a4462010c00f0041012e5398cc8807308f406540258a7a15045374023994e006c011874d009600947d58038809705fc046403f9b7a4462012c15d004a32f2015c54b1909009601880250c2e113c01f874d082a188415e81551abe049408e4025889e009415e81ab029229bc9468121117d00960128a6f0e9a113c3258d4f11720f62012c05302b2113c0128fa514de192c182803102a61454047868f023a085c124402582b20b047d281228047006c653802318de1d342278fab004a0af401c40258056141428e81fb0356009430d8cbb06d616d402588d70a921e8c2b087bf1972406c2838cbf0aea0fa4027404b80560e8c1d78cb30b1a2f9201cc64b015900ae7d58cc08047329c01180258e9a330a011c02302ba32f2011cca7007e06dc653801b0046324c64e8fab19820aac30e8ae91eea31bc155925e8047329c00d8fab054e32746608c6f1926187401282c70601006e00d8ca71f5600ac0ac80228057008c8bf82bd06b600e401580c9062500ae011917f007200ac15e81ab0efe003c0ae830b01e209f201cc02322fe098415e8031037500ae15e80d5059e098407340239f5600fc01189c48037329c00d803907b6329c060801b1f4a128c6378165197a329c7d28cc10b1a32cc1d18c5b0072057c0258c93056600aa025c35b194e3e94660858d19660e8c282851b18b6227c65d80bf080616a40e78313057e330c30d84db1f8500ae0158cbb02261f9c6cb84b305a100ae482888d085a330c3aa851503161dec30b845880470f6c251401b8182329c00d89c5217e096c06e401b8182329c011801b197600ac1ad80e906b6166c2d780f5014e06f43f3402b8046316c28182a7001a330c2858be50566324c72f80fb0056185c7db87d880570acc64980fb030200348f18c29054e330c2858be51cc232cc1b3804b049e32142a58c6f0a3e03b437387d88037008c0068cc30a262f9462d8503003600ac7308cb306b602a415991e3192630a41278c850a96097c0748c6f0b5e228c65e81ad070502a65f2800d198600ac05480a68057142c30b802a814f144c053902c81530d6c0068cc30a1602a406380f30b3616bc4e18345068e063c336811e8037008c0068cc30b6a316c1b5850b04a60a9c880835b015231bc0fd80c7058a0b4c079859b0b5e036c07a89c3003639841a381f31966321428f84ff042903ce63790e10aa632f46598b531209031e8168a75001e18bc6f9901081530d6c0634023a2fe003c130826304b6094c011911906b6135401e9011216a46e42648d291b8e42c412b84e50152009c07940cd9dfa0acc18e80cd0b3903b607d85b705261b1a06ed1e32231030665380c11f4a13ac2ec84a28183329c06e80c081d727140068cc281bb03742ec89c50a721d74304828e81bb03544e285131fbe3aca06dc5ad0b5e0c8206ac35b05660b3c374875d0193465c91581ea8183176485f40bf994e0b1418583030f3e0d8466140bb8d82061a05bcf4d0ded02be04a911917ca03a413c815f029a0f3c000859b0bd213ec1918dbd1c0e))) (q (q (ReplayFast.packedGroup 6 0x124476940938ee2430c21d882d1b0102461af808f84c60ea2036c0cf00da30a2046ccaf055e315a045c001004102260c78062810b486c7b6408380020d0400785f0810322bc051407f8002100a00ec5b31125003e007801c80fb003c0714079801e105a03bc00f012101b600780a080cb210c16e4063801e458202ec00f04cd01660078a7880af210c0584055801e3dc2028c8430eb5012e421880a8093003c85a4047801e2552021c00f129500fe007895e8073003c4a64037801e253a017c00f12b500b600789368057003c4a34029801e254a013c00f12b9008e00789508033003c4984017801e256200acbd704463142009c57d009d002e46f800d00f22fba004c0010ab5001e0f8845f0c0e0392001c0ef010100060038cc1001209ec001800901a2176400680010a06330c62d800b23c635a42938261194e05c46e38f710172087c80683d7058a0df43a3871911a6324a005c00b002a0022005c0030bb2002c2d6826f01a63c7400480d1001a0d6c2d7800106ea005c00982b301ea40b416989c31d7e0d1c0458db10112107a00bc0772151004e001800901a2330c62d88991925002e0008003001200341ad80d10b5e1cb483c85ad0c7e09dc1e780cd220202142ec83a50496002c0b98d61002e491400940178b5e0034000909d017219fc19b8454802700240b9800306b60bac00083f1091606e47b88397049a070a005c0090e5a16b400183a51b7a0f3c01340098026000e0018007002e002400591191982347413c8019065a16b42d78022802f001c00b8cc08047144c1c14017800609ec07f4003800600040468095005200342d685af0a4e152c2498cc3012649ec64e8dc7005a3dc405c8c5b043e3acc1eb80bd04e629bc06e8b2f0c3e329c0b88cbd002e02248ce82a5112203e401b4003805200342d685af0056024c29384930046446404a8cc3193a006c000927b1b8e3dc405c821f1d660f5c05e8273005a467462d8d79054a1d4407c8003005e016c25f8037002e2cba01bc44f0b5210440a18169168500be13d9118805b015c6ef815300b500ae011911900360dd413d80188047006c1ba854b00460062014c0071981008e13d800a802b478c653401184f6016a003c5350a0a46e400085a9002230a4004800b17ca00a40118ca7002a11fc1d78cbd000e0f5c0158cb907ee01fc2b0802d039600bc3d485830cda00dc1ab8d9a806f01f40808059087a12244f581b109a212ea017c00707ae1d4c1dd83fd23fe04046f18c6f19760c74024810b192500b60089118805700440048464802b008c00d80111852002c5f280290a0a16a41278c850a960052011c01100162f9461485a907ca089c127802b18dd00562a38c6e8023004401b8c5b0002083a008c535002200dc62d80d1193a16a45f289c500460dd4017802d14c2005400c4037802214d428285a9006e00e49148ca7008e0f5c1f6928b19721d2c2b087ad0e2219b40258be5007e01440218cc30b6222643608c9305664372025c9d71169011e000909d006d00fe29a8be5006e48a46538033002214142d48c6f22fe151a01cc037007248a465340398072327401b80110a0a16a427c83d725161d243659029009500e601f8039194d00fe9148036807314d44e28c9d006e000401c83d7213900e629a8be50b52004408b85030a0a151c6378a61002b00546594037822e004428285a9197e00dc2e88039194e00cc0cf837b0ea21d2436b86cb007e32ec07e8055193a012c02e8be501d63fbc1bc804706e20a9c3368ead21c901762d485350a0a004401c8ca700660dec3a486cb00aa327402591b900ba014c13986c10339012e29a804a80bb14d40088039194e015401f8cbb0a0a01b40008e4f0d661ae464e8e5306e235040c7839a80ab00fc65d8011197e00e46538505033e00dc000805117ca04a40c7837080a314d48dc85a9044e31bc02185b1099248ac360827904b60afc37490828087165c2cd8098807f004465f8039194e00cc282837b0e921b2c3a886d7006e174408b803f0b3617642cc85350a0a16a464e80430772012e637808324b9010e64e85050b522f9400c80eb08e6011c2238cbc807f004429a85b124561b0401f80a5193900fe29a8cbf006e48ac0564039997e177401bc0110a0a00042d48cc30cde00e465383c7197215841ee80370b0632ec0a587a88073330c08b803303fa10442b182a7220204f464240378cde15841ee81fd0b06006c3d586cb1fc6497426e8cb318de186c2358cbc802314d428291b9000216a4008803717ca43cc1d683af078e008c65e8cb918b6001c91485dd0ac20f5c65f8cc30cde160c3d48769120e32ec21a902109d2108201bc32b0023025429a806d23720004098847f20b632cc1e3806300460e8c9638c5b197a059476f8fad2452020464e8011198632fc6c78f0d0cde18745898ba9130a2f2c19e8425201d00be1ba8001021e0f7c0cf40159d5a47fc91680a48017002c02191fb000235fc0048362802700242ec40118d723222005c0092232000413c8d7f0175002600580090026010c2cd83d90aa2023a004c00b0b5e0054004911904b6006428981ad032d0026005802f14de00548fd800904e600046148d7f002228c449f9119193a0bec5048337049500460058fa5005e00046148011002e49f42bc401180163e9400a80011afe) (ReplayFast.packedGroup 6 0x1403f8c9c800b0044009801507d602041f6809507ae003c94b80170452316c65f8ca7242a00140228118802f3304007c015013e004400780550e6e16fa007c33d001d005646d91188023236c88c80870081003e041800700f6002e0688031048602cc02d4001801e05fc007803d06660cd402c805500fe000c00580ab0022005402e801720aa000200bc35f06ba0cc419a80171e3a49ac1cb40178646068c081401580ba0cd400090551a8a0cc43b880911b0100461988335001e0ccc001800b015601fc01e88df00ba0d741af82630b7a01bc82a85311a8a024c8ff400b801e00f4198800700fe01741998335014201641af8071011e3c740b88253019e0f5c02a82df002200546eb8cd7001635e46d882af18fa31a43a38c9b0ac635641c2801d042900560b880151932328c6bc874718d235641d08211193636c46504015811a0abc63c8881074233346d88cb680230b7c630808d002a314444083a1011236c462c400f80fe0042003c0070076001c04f80b115d207e4361804700d226bc35292ab03b62b0c0568a0900d24794030801e800f2b94003818f00d215ec007803f069a3b4c245849909222bcc74c8e9715be0ed416a400f808e017400b8ae5000e01a4769849b00462ba432e809f06be122c33f85d1001e006422786230a7e3a745024019802e2b9400380691da6126c04d800f031e027c1ad805b0032062401c40199d42013a00bc00f013e0cd457280690d56001c00d8043002e05d432b928110421e1c1da872b1dca3584015400f813e01a4003835b15ca003c00c858b0036005c01684911d0614d429f8ae9004200da00dc0751da50066014809715b5003e003800f0136011a007c04715ca001c0348ed30936008c56c80a909bd001e04f802f000e02941a080790b02019c02e8e9d00ba001c0138ae5013e02941a08079066602640178065091e05e4007844f016a1e1c3be8f071d45003e003809f014a0174199802f00620a7c0394007813e15ec0038019068200fa003c57b013e003c1a08a130af6027c007833306822ad4572803316de01ac228845715de001c574400f8af600bc04f835f06ba0d6c4db8335134a003c4d8855d1342169406b898900360164209905100b216940428073243627146c0818d08a5006e04f8033001e15ec4db8335134a26c42ae89a1131201b432b817915ca1aac0178d6100360ed41e183c106ea11b42458e56801f15ec4db806d0cba027c017835f077e20cc254800f09020d841f84033813e2b940f1802700320d042bd803e805f011c0178033135d003e007883280672b64034857d00660254026804e806701a404f835b06822b9478484df0af602bc8a686db0dc614d422787610f723a1c1da910f1426380c6408ae8805f2b940f1809f016e00bc1a08033013201f403280790caa05e406186a11f06123c3c3880d049e3cc2019c0330af62b7a019c0b9006615ec57940b995ca1aac0f1878f097a132a019c0c30b162b9435581e30e661ee42bd85ab110a222455a85770ae605e432b8ec51b3e1e7412785b90a3202bc01986f909c6186421782c90c0100be572809f016e0d741ad834d014a26b44d889a50d56162c0bc8657131202e43dc879d0b5632042fc853515d20c9c01740b98186029435581e30f1e1b8c0e484cd1b1604bc227816e816f0ccc19a80a50af626da058c4611bb500962a180248113317c1578ccc80f701fc5f6403d8bba330c0bf8edf07de32fc62d8edf07d60f5c65c866f0ac200f465d890708ce1dac3af8783077a128403d8088807b478c6608edf0cde0dd400d83eb007a01245388069197215841b4850b1f161d3c2e691010302397c01087d70f7a1e5429b8bb306862ba2057c079007e2bdc7a88ade80df2dbc2bd80688027004c03440458f0a1d4436b819303222df4022806e804b0094057400180023c82034c00100d102be0008a6c80ef000403b40ad800207b202fc00100bd02a60008aca814f000413440a5800226d204cc001156501f60008adc804f0004013407980022be2033c00115a901960008af080bb000411c404d895602a2025c05d1a72036411040399eda30a201bc00f0c9500ce15c9048805f003c0c24023801e1ac4419804e8043113c03e8021004600bc4d39189136500be358800f00fa159c245802f0002288a017c02f1b523b4c01c402f805e2af435681c0804700842278023066a01f400786b1155e00dc03c89a9159205d420e804b158220cc56340238042000419a807d089e008c4d9802f10fa21e45588a0f15ea076c04d817500ce15040bd80df0dbe1b6c36e86e30eae1c1439586f10f720ecc1d88199038e00cc7fd831b0a561d1c11b80fb045a0134363402380fa113c00786b100ca009c00c8043005a1aac2a081df02ea3a242668b7300461e1c34388330e560c6c00b824f1ed5019603e844f03c601944d28989136a01ae03390f50a821e346fa86e10d0e037c127826480cb078c03e844f001e1ac4025809b00ca1e3437080df01c2019c0e28a0d14da3a2c419831480cb003c35890f5098e2bc42458d8c8097026c04c4021848e0cfc13c859b00ca1322007c00f00961ac40108d7500d500862ef85e505020082007c001001d012e010804b2371001e188800681471a5c17640a1865201c204fc00101d102761d68ca6813305dc2488142812f)) (q (ReplayFast.packedGroup 3 0x24000800519810006522809f06b6000c30b8000800b185c01240038116027c1ad8a6f00030024251800324660002001c0030003000488c400384b609ac68e81cb04f201dc053835f00963722000c09f0002033c1a0805e800300040058007001a00141f8839d0cfa000c02e826304c22dfc037400ba05201fc02d400780fe017401e809f1bb604d402d4001800a027c02e854b00160004131826100fe0d7c1ae800701461a6487690eb05b23c040d29163001e033c03183f0801f11e40244007858601c4003400580260054043800500a63db401a805d03ce015c02888fa800b2f940028013002a0fac04e8016800b) (ReplayFast.packedGroup 0 0x30c2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27576 : (runProg 6 (evenMask 217) (s27576,get4 s27576 0) p27576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h42 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u54 := (R (R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104) u118 118)
  have good : Claims4 f s27576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4122 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5224 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1993,Z6828,Z1993,Z1993⟩,Z3042⟩,⟨⟨(R u65 Z221 65),Z4410,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5311 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2342 u111 111),(R (R Z7193 u18 18) u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z4652 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1418 u12 12),(R (R Z5601 u42 42) u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2540 113),Z7736,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3506⟩,⟨⟨(R u79 Z648 79),(R (R Z4888 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5788 u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u54 (R u22 Z2773 22) 54),Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4180,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5243 u84 84),Z969,Z969⟩,⟨(R Z2130 u106 106),(R (R Z6904 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3091⟩,⟨⟨(R u22 Z267 22),Z4460,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1285,(R (R Z5492 u42 42) u106 106),Z1285,Z1285⟩,⟨(R Z2373 u42 42),(R (R Z7235 u18 18) u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4710,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u94 Z1480 94),(R Z5663 u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2621 113),Z7788,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩,⟨⟨(R u94 Z703 94),Z5088,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1822,(R (R Z5820 u42 42) u106 106),Z1822,Z1822⟩,(R u127 Z2849 127),Z3794⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4224 u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1065,(R (R Z5268 u84 84) u100 100),Z1065,Z1065⟩,⟨Z2231,Z6998,Z2231,Z2231⟩,Z3116⟩,⟨⟨(R u15 Z308 15),Z4520,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1333 94),(R Z5542 u100 100),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2400 u106 106),(R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1542 94),(R (R Z5733 u42 42) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2666,Z3618⟩,⟨⟨(R u15 Z728 15),(R (R Z5141 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1900,(R (R Z5852 u42 42) u106 106),Z1900,Z1900⟩,(R u113 Z2946 113),Z3848⟩⟩,⟨⟨⟨Z139,(R (R Z4341 u42 42) u106 106),Z139,Z139⟩,⟨(R u88 Z1161 88),(R Z5284 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u76 Z2287 76),(R (R Z7111 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4588 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1388 u95 95),(R (R Z5566 u42 42) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2518 49),Z7644,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3395⟩,⟨⟨(R u76 Z609 76),Z4827,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u88 Z1650 88),(R (R (R Z5761 u42 42) u100 100) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u54 (R u49 Z2706 49) 54),Z3680⟩,⟨⟨(R u15 Z766 15),(R (R Z5175 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u54 Z1941 54),(R (R Z6754 u18 18) u82 82),(R u54 Z1941 54),(R u54 Z1941 54)⟩,Z2995,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R (R Z5228 u42 42) u84 84) u106 106),Z922,Z922⟩,⟨Z2015,Z6845,Z2015,Z2015⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z232 65),Z4419,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1239,(R (R Z5436 u42 42) u106 106),Z1239,Z1239⟩,⟨(R Z2347 u111 111),(R (R Z7199 u18 18) u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4660 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1427,(R (R (R Z5610 u42 42) u100 100) u106 106),Z1427,Z1427⟩,⟨(R u49 Z2544 49),(R (R Z7749 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3514⟩,⟨⟨(R u79 Z659 79),(R Z5059 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1763 u106 106),(R (R Z5798 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u63 Z2811 63),Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4196 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R (R Z5248 u84 84) u100 100),Z990,Z990⟩,⟨Z2135,(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),Z2135,Z2135⟩,Z3099⟩,⟨⟨Z282,Z4470,Z282,Z282⟩,⟨Z1291,Z5512,Z1291,Z1291⟩,⟨Z2382,(R (R Z7251 u18 18) u82 82),Z2382,Z2382⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z497 76),Z4724,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1490,(R (R Z5690 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2632 113),Z7814,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3581⟩,⟨⟨(R u94 Z707 94),(R Z5105 u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1832,Z5837,Z1832,Z1832⟩,Z2859,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4232 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R (R Z5272 u84 84) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2238 u111 111),Z7012,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3120⟩,⟨⟨(R u79 Z331 79),Z4538,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1357,(R Z5547 u100 100),Z1357,Z1357⟩,⟨(R Z2477 u47 47),(R (R Z7286 u18 18) u82 82),(R Z2477 u47 47),(R Z2477 u47 47)⟩,Z3318⟩,⟨⟨(R u76 Z594 76),(R (R Z4806 u42 42) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 Z1549 94),Z5747,(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2671,Z3633⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5152 u100 100),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1911,Z5869,Z1911,Z1911⟩,(R u113 Z2955 113),Z3860⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4356,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1168,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1168,Z1168⟩,⟨Z2302,(R (R Z7176 u18 18) u82 82),Z2302,Z2302⟩,(R u127 Z3166 127)⟩,⟨⟨(R u88 Z382 88),Z4604,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1393 u95 95),(R (R Z5570 u42 42) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2527 113),Z7651,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3413⟩,⟨⟨(R u76 Z613 76),(R (R Z4852 u42 42) u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5770 u42 42) u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2743 113),Z3697⟩,⟨⟨(R u79 Z786 79),Z5185,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1955,(R (R Z6759 u18 18) u82 82),Z1955,Z1955⟩,Z3006,(R (R Z3946 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5232 u84 84),Z940,Z940⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6856 u40 40) u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z239 65),(R Z4430 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,(R Z5464 u100 100),Z1259,Z1259⟩,⟨Z2352,(R (R Z7218 u18 18) u82 82),Z2352,Z2352⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4672 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1439 76),(R (R Z5625 u42 42) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2569 113),Z7760,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3538⟩,⟨⟨Z678,(R (R Z5063 u84 84) u100 100),Z678,Z678⟩,⟨Z1809,Z5803,Z1809,Z1809⟩,(R u63 Z2823 63),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4204 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5259 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2212 u47 47),(R (R Z6916 u18 18) u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3107⟩,⟨⟨Z291,Z4490,Z291,Z291⟩,⟨(R (R Z1310 u18 18) u30 30),Z5528,(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2389,(R (R Z7257 u18 18) u82 82),Z2389,Z2389⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z524 15),Z4754,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1527 94),(R (R (R Z5710 u42 42) u100 100) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2636 113),(R (R Z7831 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3594⟩,⟨⟨(R u94 Z713 94),Z5110,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1843 u40 40),(R (R Z5844 u42 42) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R (R Z2906 u104 104) u118 118),Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4242 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),(R (R Z5276 u84 84) u100 100),(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30)⟩,⟨Z2247,(R (R Z7037 u18 18) u82 82),Z2247,Z2247⟩,Z3124⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4561 u42 42) u100 100) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z5553,Z1370,Z1370⟩,⟨Z2493,Z7340,Z2493,Z2493⟩,Z3328⟩,⟨⟨(R u76 Z601 76),Z4817,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1606,Z5752,Z1606,Z1606⟩,Z2684,Z3641⟩,⟨⟨(R u79 Z747 79),(R (R Z5158 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,Z6722,Z1920,Z1920⟩,Z2965,Z3866⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4378,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1216 88),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2327,(R (R Z7182 u18 18) u82 82),Z2327,Z2327⟩,(R Z3200 u30 30)⟩,⟨⟨(R u88 Z393 88),Z4612,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1398,Z5578,Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z7663,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨(R u76 Z617 76),(R Z4859 u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5779 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u54 Z2756 54),Z3706⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5190,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6769,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R Z3014 u106 106),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z5238 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2107 u42 42),(R (R Z6866 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3079⟩,⟨⟨(R u22 Z259 22),Z4450,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1267,(R (R Z5488 u42 42) u106 106),Z1267,Z1267⟩,⟨Z2362,(R (R Z7228 u18 18) u82 82),Z2362,Z2362⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4696,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5636 u42 42) u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2596 49),(R (R Z7777 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3553⟩,⟨⟨(R Z695 u30 30),(R Z5067 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1815 u100 100),Z5812,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2840 127),Z3771⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4216 u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1032 22),(R Z5264 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2219,Z6992,Z2219,Z2219⟩,Z3112⟩,⟨⟨(R Z297 u86 86),Z4504,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 Z1321 94),Z5533,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2396 u106 106),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4771 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1533 94),Z5721,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2656,Z3614⟩,⟨⟨(R u94 Z717 94),Z5116,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1885,(R (R Z5848 u42 42) u106 106),Z1885,Z1885⟩,(R u49 Z2927 49),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4252 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5280 u84 84),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z7044 u18 18) u82 82),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R u127 Z3151 127)⟩,⟨⟨Z349,(R Z4572 u100 100),Z349,Z349⟩,⟨Z1381,(R (R Z5559 u42 42) u106 106),Z1381,Z1381⟩,⟨(R (R Z2504 u104 104) u111 111),Z7411,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3380⟩,⟨⟨(R u76 Z605 76),Z4821,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R Z5757 u100 100),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,(R (R Z2697 u84 84) u100 100),Z3656⟩,⟨⟨Z758,(R (R Z5165 u42 42) u106 106),Z758,Z758⟩,⟨(R u54 Z1930 54),(R (R Z6748 u18 18) u82 82),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R Z2986 u42 42),Z3875⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4405,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5307 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2331,(R (R Z7187 u18 18) u82 82),Z2331,Z2331⟩,(R u94 Z3216 94)⟩,⟨⟨(R u1 Z411 1),Z4636,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1405,Z5585,Z1405,Z1405⟩,⟨(R u113 Z2535 113),(R (R Z7670 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3460⟩,⟨⟨(R u15 Z634 15),(R (R Z4884 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R Z5784 u100 100),Z1735,Z1735⟩,(R u54 Z2767 54),Z3722⟩,⟨⟨(R u79 Z794 79),(R Z5211 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1975 u118 118),Z6819,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3018,(R Z4012 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4124 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5225 u84 84) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6839,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z225 65),Z4412,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5312 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2343 u111 111),(R (R Z7194 u18 18) u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z4654 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1423 76),Z5604,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2541,Z7738,Z2541,Z2541⟩,Z3509⟩,⟨⟨(R u79 Z656 79),Z4899,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5789 u42 42) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u54 Z2774 54),Z3745⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,(R Z5244 u84 84),Z978,Z978⟩,⟨(R Z2131 u106 106),(R (R Z6905 u18 18) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3092⟩,⟨⟨Z269,Z4462,Z269,Z269⟩,⟨Z1286,(R (R Z5493 u42 42) u106 106),Z1286,Z1286⟩,⟨Z2376,(R (R Z7237 u18 18) u82 82),Z2376,Z2376⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z486 76),Z4712,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1481 94),(R (R (R Z5665 u42 42) u100 100) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2622 113),(R (R Z7798 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩,⟨⟨Z704,(R (R Z5095 u42 42) u106 106),Z704,Z704⟩,⟨Z1826,(R (R Z5821 u42 42) u106 106),Z1826,Z1826⟩,(R u127 Z2850 127),Z3797⟩⟩,⟨⟨⟨Z88,(R (R (R Z4226 u42 42) u84 84) u106 106),Z88,Z88⟩,⟨Z1069,(R (R Z5269 u84 84) u100 100),Z1069,Z1069⟩,⟨Z2235,(R (R Z7002 u40 40) u104 104),Z2235,Z2235⟩,Z3117⟩,⟨⟨(R u15 Z309 15),Z4522,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1338 u82 82),(R (R (R Z5544 u42 42) u100 100) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2454,(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),Z2454,Z2454⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z556 79),(R Z4780 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1545 94),(R (R Z5734 u42 42) u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2667,Z3619⟩,⟨⟨(R u15 Z731 15),Z5146,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1901,Z5864,Z1901,Z1901⟩,(R u113 Z2947 113),Z3854⟩⟩,⟨⟨⟨Z141,(R (R Z4342 u42 42) u106 106),Z141,Z141⟩,⟨(R u88 Z1162 88),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z7157 u40 40) u104 104),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4590,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1389 u95 95),(R (R Z5567 u42 42) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2524 49),(R (R Z7645 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3397⟩,⟨⟨(R u76 Z610 76),(R (R Z4831 u42 42) u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1659,(R Z5765 u100 100),Z1659,Z1659⟩,(R u54 (R u49 Z2707 49) 54),Z3683⟩,⟨⟨(R u15 Z767 15),(R (R Z5176 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R (R Z6755 u18 18) u82 82),Z1942,Z1942⟩,Z2998,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4138,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,(R Z5229 u84 84),Z925,Z925⟩,⟨Z2016,(R (R Z6849 u40 40) u104 104),Z2016,Z2016⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z233 65),Z4420,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R (R Z5447 u42 42) u106 106),Z1247,Z1247⟩,⟨Z2348,(R (R Z7201 u18 18) u82 82),Z2348,Z2348⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z4662 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1430 76),(R Z5615 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u54 (R u49 Z2546 49) 54),(R (R Z7750 u40 40) u104 104),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3515⟩,⟨⟨(R u79 Z660 79),(R Z5060 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R (R Z5799 u42 42) u106 106),Z1765,Z1765⟩,(R u63 Z2814 63),Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4198 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R (R Z5251 u42 42) u84 84) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2189,(R (R Z6912 u18 18) u82 82),Z2189,Z2189⟩,Z3100⟩,⟨⟨Z284,Z4480,Z284,Z284⟩,⟨Z1292,(R (R Z5514 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2383,(R (R Z7252 u18 18) u82 82),Z2383,Z2383⟩,(R u63 Z3272 63)⟩,⟨⟨(R u76 Z499 76),Z4726,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1492,(R (R Z5691 u42 42) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2633 113),(R (R Z7820 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨Z708,Z5106,Z708,Z708⟩,⟨Z1833,(R (R Z5839 u42 42) u106 106),Z1833,Z1833⟩,(R (R Z2884 u24 24) u40 40),Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4234 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R (R Z5273 u84 84) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2240 u111 111),(R (R Z7017 u40 40) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3121⟩,⟨⟨(R u79 Z334 79),Z4542,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1364 u31 31),(R Z5548 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7287 u18 18) u82 82),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3320⟩,⟨⟨(R u76 Z595 76),Z4814,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5748,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,Z2672,Z3635⟩,⟨⟨(R u79 Z742 79),(R Z5153 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,Z5871,Z1912,Z1912⟩,(R u113 Z2956 113),Z3861⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4370,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1171,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1171,Z1171⟩,⟨(R Z2316 u47 47),(R (R Z7178 u18 18) u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3175⟩,⟨⟨(R u88 Z385 88),Z4606,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,(R (R Z5571 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2528 113),(R (R Z7653 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3418⟩,⟨⟨(R u76 Z614 76),Z4855,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5771 u42 42) u100 100) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2744 113),Z3701⟩,⟨⟨(R u79 Z787 79),Z5186,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1957,(R (R Z6760 u18 18) u82 82),Z1957,Z1957⟩,Z3009,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z5234 u84 84),Z941,Z941⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6863 u40 40) u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3063 127)⟩,⟨⟨Z244,(R Z4432 u100 100),Z244,Z244⟩,⟨Z1260,(R (R (R Z5466 u42 42) u100 100) u106 106),Z1260,Z1260⟩,⟨Z2356,(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),Z2356,Z2356⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z452 65),Z4680,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1442 u84 84),(R (R Z5633 u42 42) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2570 113),Z7765,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3539⟩,⟨⟨Z684,(R Z5064 u84 84),Z684,Z684⟩,⟨(R Z1812 u100 100),Z5805,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z2826 63),Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4206 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5260 u84 84),Z1023,Z1023⟩,⟨(R Z2214 u47 47),(R (R Z6939 u40 40) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3108⟩,⟨⟨(R Z294 u86 86),Z4498,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1315 94),Z5529,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2390,(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),Z2390,Z2390⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z531 15),(R Z4758 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1529 94),(R Z5714 u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2645,Z3595⟩,⟨⟨(R u94 Z714 94),Z5111,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1844 u40 40),(R (R Z5845 u42 42) u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2912,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4244 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5277 u84 84),Z1129,Z1129⟩,⟨Z2248,(R (R Z7040 u18 18) u82 82),Z2248,Z2248⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4562 u42 42) u100 100) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z5555,Z1371,Z1371⟩,⟨(R (R Z2501 u104 104) u111 111),Z7342,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3352⟩,⟨⟨(R u76 Z602 76),Z4818,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R Z5753 u100 100),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,(R Z2694 u100 100),Z3642⟩,⟨⟨(R u79 Z748 79),Z5160,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,(R (R Z6724 u40 40) u104 104),Z1922,Z1922⟩,Z2966,Z3868⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4384 u100 100),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1217 88),(R Z5299 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2328,(R (R Z7183 u18 18) u82 82),Z2328,Z2328⟩,Z3209⟩,⟨⟨(R u88 Z396 88),(R (R Z4624 u42 42) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1399,Z5580,Z1399,Z1399⟩,⟨(R u113 Z2532 113),(R (R Z7667 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3455⟩,⟨⟨Z618,(R (R (R Z4861 u42 42) u100 100) u106 106),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5780 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u54 (R u22 Z2757 22) 54),Z3716⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5192,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1972 u104 104),Z6770,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z3015 u106 106),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4174,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u84 84),(R Z5239 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2108 u42 42),Z6875,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3085⟩,⟨⟨(R u22 Z261 22),Z4454,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1274,(R (R Z5489 u42 42) u106 106),Z1274,Z1274⟩,⟨Z2363,(R (R Z7229 u18 18) u82 82),Z2363,Z2363⟩,Z3264⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4698,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5637 u42 42) u106 106),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2597 49),(R (R Z7778 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3560⟩,⟨⟨(R Z696 u30 30),(R Z5069 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1817,Z5813,Z1817,Z1817⟩,(R u127 Z2841 127),Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4218 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z5265 u84 84),Z1038,Z1038⟩,⟨Z2223,Z6993,Z2223,Z2223⟩,Z3113⟩,⟨⟨(R Z298 u86 86),Z4506,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1324,(R (R Z5535 u42 42) u106 106),Z1324,Z1324⟩,⟨(R Z2397 u106 106),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4773 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1536 94),Z5723,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2660,Z3615⟩,⟨⟨Z719,(R (R Z5120 u42 42) u106 106),Z719,Z719⟩,⟨Z1894,(R (R Z5849 u42 42) u106 106),Z1894,Z1894⟩,(R u49 Z2932 49),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4316,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R Z5281 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2274,(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),Z2274,Z2274⟩,(R u127 Z3152 127)⟩,⟨⟨Z353,(R Z4576 u100 100),Z353,Z353⟩,⟨Z1382,Z5561,Z1382,Z1382⟩,⟨(R (R Z2505 u104 104) u111 111),(R (R Z7571 u40 40) u104 104),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3392⟩,⟨⟨(R u76 Z606 76),Z4822,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5758 u100 100),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R (R Z2698 u84 84) u100 100),Z3660⟩,⟨⟨(R u15 Z760 15),(R (R Z5172 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1931,(R (R Z6749 u18 18) u82 82),Z1931,Z1931⟩,(R Z2989 u42 42),Z3876⟩⟩,⟨⟨⟨Z194,Z4406,Z194,Z194⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5308 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2338,(R (R Z7189 u18 18) u82 82),Z2338,Z2338⟩,(R u94 Z3219 94)⟩,⟨⟨(R u1 Z414 1),Z4640,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5598 u100 100),Z1407,Z1407⟩,⟨(R u113 Z2536 113),(R (R Z7672 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3464⟩,⟨⟨(R u79 Z645 79),(R (R Z4885 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u42 42),(R Z5785 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u54 (R u22 Z2768 22) 54),Z3729⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5212 u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6820,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u63 Z3024 63),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5226 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6841 u40 40) u104 104),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z226 65),Z4417,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,(R (R Z5424 u42 42) u106 106),Z1236,Z1236⟩,⟨(R Z2344 u111 111),(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z4656 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,Z5606,Z1424,Z1424⟩,⟨(R u54 (R u49 Z2542 49) 54),(R (R Z7741 u40 40) u104 104),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3510⟩,⟨⟨(R u79 Z657 79),Z4903,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1761 u100 100),(R (R Z5796 u42 42) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2806,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R Z5245 u84 84),Z979,Z979⟩,⟨(R Z2133 u106 106),(R (R Z6907 u18 18) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3094⟩,⟨⟨Z275,Z4466,Z275,Z275⟩,⟨Z1287,Z5504,Z1287,Z1287⟩,⟨Z2377,(R (R Z7248 u18 18) u82 82),Z2377,Z2377⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z488 76),Z4716,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u94 Z1482 94),(R Z5669 u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2623 113),(R (R Z7800 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩,⟨⟨(R u94 Z705 94),Z5103,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1827,(R (R Z5822 u42 42) u106 106),Z1827,Z1827⟩,(R u127 Z2852 127),Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4228 u42 42) u84 84) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),(R (R (R (R Z5270 u42 42) u84 84) u100 100) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2236 u111 111),Z7006,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3118⟩,⟨⟨(R u15 Z320 15),(R (R Z4526 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z5545 u100 100),Z1341,Z1341⟩,⟨(R (R Z2475 u40 40) u47 47),(R (R Z7282 u18 18) u82 82),(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,Z3316⟩,⟨⟨(R u79 Z557 79),(R Z4782 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5735 u42 42) u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,Z2668,Z3620⟩,⟨⟨(R u15 Z732 15),(R Z5148 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,Z5865,Z1905,Z1905⟩,(R u113 Z2952 113),Z3855⟩⟩,⟨⟨⟨Z157,(R (R Z4343 u42 42) u106 106),Z157,Z157⟩,⟨(R u88 Z1165 88),(R Z5290 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2295,(R (R Z7173 u18 18) u82 82),Z2295,Z2295⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4592,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1390 u95 95),(R (R Z5568 u42 42) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2525 113),Z7648,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3399⟩,⟨⟨(R u76 Z611 76),Z4834,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5768 u42 42) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2738 113),Z3684⟩,⟨⟨(R u15 Z768 15),(R (R Z5177 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u54 Z1943 54),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3002,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z5230 u84 84),Z926,Z926⟩,⟨(R (R Z2024 u104 104) u111 111),Z6851,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z237 65),Z4422,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1248,(R (R Z5457 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2350,(R (R Z7215 u18 18) u82 82),Z2350,Z2350⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4664 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1432 76),(R (R Z5618 u42 42) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u54 (R u49 Z2547 49) 54),(R (R Z7751 u40 40) u104 104),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3528⟩,⟨⟨Z669,(R Z5061 u84 84),Z669,Z669⟩,⟨Z1770,(R (R Z5800 u42 42) u106 106),Z1770,Z1770⟩,(R u63 Z2815 63),Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z5256 u84 84),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2191,(R (R Z6913 u18 18) u82 82),Z2191,Z2191⟩,Z3105⟩,⟨⟨Z286,Z4482,Z286,Z286⟩,⟨Z1298,Z5515,Z1298,Z1298⟩,⟨Z2384,(R (R Z7254 u18 18) u82 82),Z2384,Z2384⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z510 u106 106),Z4732,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1493,(R (R Z5692 u42 42) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R (R Z7824 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨(R u94 Z709 94),Z5107,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1834,(R (R Z5841 u42 42) u106 106),Z1834,Z1834⟩,(R u88 Z2892 88),Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4238 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R (R Z5274 u84 84) u100 100),Z1075,Z1075⟩,⟨(R Z2241 u111 111),(R (R Z7018 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3122⟩,⟨⟨(R u79 Z335 79),Z4550,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1366 u31 31),Z5551,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2479 u40 40) u47 47),(R (R Z7291 u18 18) u82 82),(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,Z3324⟩,⟨⟨(R u76 Z599 76),Z4815,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5749,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,Z2673,Z3637⟩,⟨⟨(R u79 Z743 79),(R Z5154 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1918,(R (R Z6714 u18 18) u82 82),Z1918,Z1918⟩,(R u113 Z2958 113),Z3862⟩⟩,⟨⟨⟨Z164,Z4372,Z164,Z164⟩,⟨Z1174,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1174,Z1174⟩,⟨(R Z2319 u47 47),(R (R Z7179 u18 18) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3177⟩,⟨⟨Z390,Z4608,Z390,Z390⟩,⟨Z1395,Z5573,Z1395,Z1395⟩,⟨(R u113 Z2529 113),Z7657,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3420⟩,⟨⟨(R u76 Z615 76),Z4857,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5772 u42 42) u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2745 113),Z3703⟩,⟨⟨(R u79 Z788 79),Z5188,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1959,(R (R Z6761 u18 18) u82 82),Z1959,Z1959⟩,(R Z3012 u106 106),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4162 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z5236 u84 84),Z943,Z943⟩,⟨(R Z2029 u111 111),(R (R Z6864 u40 40) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3068⟩,⟨⟨Z247,Z4438,Z247,Z247⟩,⟨Z1262,(R (R Z5474 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2357,(R (R Z7222 u18 18) u82 82),Z2357,Z2357⟩,(R u127 Z3254 127)⟩,⟨⟨Z455,Z4688,Z455,Z455⟩,⟨Z1447,(R (R Z5634 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3540⟩,⟨⟨(R Z692 u30 30),(R Z5065 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1813 u100 100),Z5807,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2834 127),Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4210 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2217,(R (R Z6975 u40 40) u104 104),Z2217,Z2217⟩,Z3109⟩,⟨⟨Z295,Z4500,Z295,Z295⟩,⟨Z1317,Z5531,Z1317,Z1317⟩,⟨Z2394,(R (R Z7262 u18 18) u82 82),Z2394,Z2394⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4761 u42 42) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1530 94),(R Z5715 u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2647,Z3596⟩,⟨⟨Z715,Z5112,Z715,Z715⟩,⟨Z1871,(R (R Z5846 u42 42) u106 106),Z1871,Z1871⟩,(R u49 Z2920 49),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4246 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R (R Z5278 u42 42) u84 84) u106 106),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2250,(R (R Z7041 u18 18) u82 82),Z2250,Z2250⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4564 u42 42) u100 100) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z5556,Z1375,Z1375⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z7363 u40 40) u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3357⟩,⟨⟨(R u76 Z603 76),(R (R Z4819 u42 42) u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z5754 u42 42) u100 100) u106 106),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,(R Z2695 u84 84),Z3647⟩,⟨⟨(R u79 Z751 79),Z5161,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z6728,Z1923,Z1923⟩,Z2976,Z3873⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4390,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1218 88),(R Z5301 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2329,(R (R Z7184 u18 18) u82 82),Z2329,Z2329⟩,(R u94 Z3210 94)⟩,⟨⟨(R Z401 u104 104),Z4630,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1401,Z5581,Z1401,Z1401⟩,⟨(R u113 Z2533 113),(R (R Z7668 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3456⟩,⟨⟨(R u15 Z621 15),(R (R Z4869 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z5782 u100 100),Z1712,Z1712⟩,(R u54 Z2761 54),Z3719⟩,⟨⟨(R u79 Z792 79),(R Z5208 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6776,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R Z3016 u106 106),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4176,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5240 u42 42) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2121,(R (R Z6901 u18 18) u82 82),Z2121,Z2121⟩,Z3086⟩,⟨⟨Z262,Z4456,Z262,Z262⟩,⟨Z1282,(R (R Z5490 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2364,(R (R (R (R Z7231 u18 18) u40 40) u82 82) u104 104),Z2364,Z2364⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4700,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u94 Z1478 94),Z5640,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2598 49),(R (R Z7779 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3561⟩,⟨⟨(R Z697 u30 30),(R Z5070 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1820,Z5814,Z1820,Z1820⟩,(R u127 Z2846 127),Z3774⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4220 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5266 u84 84),Z1063,Z1063⟩,⟨Z2224,(R (R Z6994 u40 40) u104 104),Z2224,Z2224⟩,Z3114⟩,⟨⟨(R Z299 u86 86),Z4512,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u94 Z1326 94),Z5538,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2398,(R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104),Z2398,Z2398⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z4774 u84 84) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1538 94),(R (R Z5725 u42 42) u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2664,Z3616⟩,⟨⟨(R u15 Z726 15),Z5125,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1896,(R (R Z5850 u42 42) u106 106),Z1896,Z1896⟩,(R u113 Z2940 113),Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4332 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R Z5282 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u76 Z2275 76),(R (R Z7048 u18 18) u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z374 u24 24),(R Z4580 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1383,Z5563,Z1383,Z1383⟩,⟨(R u49 Z2509 49),(R (R Z7617 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3393⟩,⟨⟨(R u76 Z607 76),Z4823,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5759 u100 100),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,(R (R Z2699 u84 84) u100 100),Z3661⟩,⟨⟨(R u15 Z761 15),(R (R Z5173 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u54 Z1932 54),(R (R Z6751 u18 18) u82 82),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R Z2990 u42 42),Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4407,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5309 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2340,(R (R Z7190 u18 18) u82 82),Z2340,Z2340⟩,(R u94 Z3222 94)⟩,⟨⟨(R u1 Z415 1),Z4648,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,Z5599,Z1409,Z1409⟩,⟨(R u113 Z2537 113),Z7686,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),(R (R Z4886 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u42 42),(R Z5786 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u54 (R u22 Z2769 22) 54),Z3733⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R (R Z6822 u40 40) u104 104),Z1977,Z1977⟩,(R u63 Z3025 63),(R (R Z4022 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5227 u84 84),Z917,Z917⟩,⟨(R (R Z2002 u40 40) u47 47),Z6843,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z227 65),Z4418,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1238,Z5432,Z1238,Z1238⟩,⟨(R Z2345 u111 111),(R (R Z7197 u18 18) u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z4658 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1426 76),(R Z5608 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2543 49),Z7744,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3512⟩,⟨⟨(R u79 Z658 79),(R Z5058 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5797 u42 42) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u63 Z2808 63),Z3758⟩⟩,⟨⟨⟨Z35,Z4188,Z35,Z35⟩,⟨Z980,(R Z5246 u84 84),Z980,Z980⟩,⟨(R Z2134 u106 106),(R (R Z6908 u18 18) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3096⟩,⟨⟨Z277,Z4468,Z277,Z277⟩,⟨Z1288,Z5510,Z1288,Z1288⟩,⟨Z2378,(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),Z2378,Z2378⟩,(R u63 Z3270 63)⟩,⟨⟨(R u76 Z496 76),Z4720,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1483 94),(R (R Z5673 u42 42) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2624 113),(R (R Z7802 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3577⟩,⟨⟨Z706,Z5104,Z706,Z706⟩,⟨Z1828,Z5833,Z1828,Z1828⟩,Z2855,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4230 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),(R (R Z5271 u84 84) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2237 u111 111),(R (R Z7009 u40 40) u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3119⟩,⟨⟨(R u79 Z328 79),(R (R Z4528 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R Z5546 u100 100),Z1343,Z1343⟩,⟨(R (R Z2476 u40 40) u47 47),(R (R Z7284 u18 18) u82 82),(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,Z3317⟩,⟨⟨(R u76 Z593 76),Z4799,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5736 u42 42) u106 106),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,Z2670,Z3632⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5150 u42 42) u100 100) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1906,Z5868,Z1906,Z1906⟩,(R u113 Z2953 113),Z3858⟩⟩,⟨⟨⟨Z160,(R (R Z4344 u42 42) u106 106),Z160,Z160⟩,⟨Z1167,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1167,Z1167⟩,⟨Z2300,(R (R Z7175 u18 18) u82 82),Z2300,Z2300⟩,(R u127 Z3165 127)⟩,⟨⟨Z380,(R (R Z4596 u42 42) u106 106),Z380,Z380⟩,⟨(R Z1392 u95 95),(R (R Z5569 u42 42) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2526 113),Z7649,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3412⟩,⟨⟨(R u76 Z612 76),Z4838,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5769 u42 42) u100 100) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2739 113),Z3686⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5183,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u54 Z1944 54),(R (R Z6758 u18 18) u82 82),(R u54 Z1944 54),(R u54 Z1944 54)⟩,Z3004,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4144,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,(R Z5231 u84 84),Z937,Z937⟩,⟨(R (R Z2025 u104 104) u111 111),Z6853,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z238 65),Z4426,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1257,Z5462,Z1257,Z1257⟩,⟨Z2351,(R (R Z7217 u18 18) u82 82),Z2351,Z2351⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4668 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1436 76),Z5623,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2549 49),(R (R Z7753 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3536⟩,⟨⟨Z671,(R Z5062 u84 84),Z671,Z671⟩,⟨Z1789,(R (R Z5801 u42 42) u106 106),Z1789,Z1789⟩,(R u63 Z2820 63),Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4202 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),(R (R Z5258 u84 84) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2197,(R (R Z6914 u18 18) u82 82),Z2197,Z2197⟩,Z3106⟩,⟨⟨Z288,(R (R Z4488 u42 42) u106 106),Z288,Z288⟩,⟨Z1304,(R Z5522 u100 100),Z1304,Z1304⟩,⟨Z2388,(R (R Z7256 u18 18) u82 82),Z2388,Z2388⟩,(R u63 Z3274 63)⟩,⟨⟨Z512,(R Z4751 u84 84),Z512,Z512⟩,⟨(R Z1499 u95 95),(R Z5708 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2635 113),(R (R Z7826 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩,⟨⟨(R u94 Z711 94),(R (R Z5108 u42 42) u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1838,(R (R Z5843 u42 42) u106 106),Z1838,Z1838⟩,(R u88 Z2903 88),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4240 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R (R Z5275 u84 84) u100 100),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2242,(R (R Z7019 u40 40) u104 104),Z2242,Z2242⟩,Z3123⟩,⟨⟨(R u79 Z340 79),(R Z4560 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R Z5552 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2492,(R (R Z7336 u40 40) u104 104),Z2492,Z2492⟩,Z3325⟩,⟨⟨(R u76 Z600 76),(R Z4816 u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5750,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,Z2678,Z3639⟩,⟨⟨(R u79 Z744 79),(R Z5156 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1919,Z6721,Z1919,Z1919⟩,Z2961,Z3864⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4374,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1181 u95 95),(R (R (R Z5296 u42 42) u84 84) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2326,(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),Z2326,Z2326⟩,(R u54 Z3194 54)⟩,⟨⟨(R u88 Z391 88),Z4610,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1396,Z5576,Z1396,Z1396⟩,⟨(R u113 Z2530 113),(R (R Z7660 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3451⟩,⟨⟨(R u76 Z616 76),Z4858,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5773 u42 42) u100 100) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2750 u118 118),Z3704⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5189,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1968,(R (R Z6763 u18 18) u82 82),Z1968,Z1968⟩,Z3013,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4164 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R (R Z5237 u84 84) u100 100),Z960,Z960⟩,⟨Z2083,(R (R Z6865 u40 40) u104 104),Z2083,Z2083⟩,Z3071⟩,⟨⟨Z256,(R (R Z4444 u42 42) u106 106),Z256,Z256⟩,⟨Z1265,(R (R Z5481 u42 42) u106 106),Z1265,Z1265⟩,⟨Z2358,(R (R Z7224 u18 18) u82 82),Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨Z459,Z4694,Z459,Z459⟩,⟨(R (R Z1468 u30 30) u31 31),(R (R Z5635 u42 42) u106 106),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7776 u40 40) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3543⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5066 u42 42) u84 84) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1814 u100 100),Z5810,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2837 127),Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4214 u84 84) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1031 22),(R Z5263 u84 84),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2218,Z6979,Z2218,Z2218⟩,Z3111⟩,⟨⟨(R Z296 u86 86),Z4502,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 Z1320 94),(R Z5532 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2395 u106 106),(R (R Z7264 u18 18) u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4770 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1532 94),(R (R Z5718 u42 42) u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2652,Z3613⟩,⟨⟨(R u94 Z716 94),Z5114,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1873,(R (R Z5847 u42 42) u106 106),Z1873,Z1873⟩,(R u49 Z2921 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4250 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5279 u84 84),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2259,(R (R Z7043 u18 18) u82 82),Z2259,Z2259⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z346 79),(R Z4568 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5558,Z1376,Z1376⟩,⟨(R Z2503 u111 111),(R (R Z7380 u40 40) u104 104),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3359⟩,⟨⟨(R u76 Z604 76),Z4820,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1629 u30 30) u31 31),(R Z5755 u100 100),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,(R (R Z2696 u84 84) u100 100),Z3654⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5164,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1924,(R (R Z6731 u18 18) u82 82),Z1924,Z1924⟩,Z2978,Z3874⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4396 u42 42) u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1228 88),(R Z5303 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2330,(R (R Z7185 u18 18) u82 82),Z2330,Z2330⟩,(R u94 Z3213 94)⟩,⟨⟨(R u1 Z408 1),Z4634,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,Z5583,Z1403,Z1403⟩,⟨(R u113 Z2534 113),(R (R Z7669 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨(R u15 Z622 15),(R (R Z4876 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1733 u42 42),(R Z5783 u100 100),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u54 (R u22 Z2766 22) 54),Z3721⟩,⟨⟨(R u79 Z793 79),(R Z5209 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6806,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R Z3017 u106 106),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4178,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5241 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2125,(R (R Z6902 u18 18) u82 82),Z2125,Z2125⟩,Z3087⟩,⟨⟨(R u22 Z263 22),Z4458,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1283,(R (R Z5491 u42 42) u106 106),Z1283,Z1283⟩,⟨Z2368,(R (R Z7233 u18 18) u82 82),Z2368,Z2368⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z484 u42 42),Z4706,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 Z1479 94),Z5661,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2610 49),(R (R Z7781 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3563⟩,⟨⟨Z702,(R Z5071 u84 84),Z702,Z702⟩,⟨Z1821,(R (R Z5817 u42 42) u106 106),Z1821,Z1821⟩,(R u127 Z2847 127),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4222 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,(R Z5267 u84 84),Z1064,Z1064⟩,⟨Z2230,Z6997,Z2230,Z2230⟩,Z3115⟩,⟨⟨Z300,Z4518,Z300,Z300⟩,⟨(R u94 Z1327 94),Z5539,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2399 u106 106),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z551 79),(R Z4775 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1539 94),Z5730,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2665,Z3617⟩,⟨⟨(R u15 Z727 15),(R (R Z5131 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,(R (R Z5851 u42 42) u106 106),Z1899,Z1899⟩,(R u113 Z2943 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4336,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),(R Z5283 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u76 Z2278 76),(R (R Z7050 u18 18) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4584 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1387,Z5565,Z1387,Z1387⟩,⟨(R u49 Z2514 49),Z7643,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3394⟩,⟨⟨(R u76 Z608 76),Z4825,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5760 u100 100),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,Z2700,Z3665⟩,⟨⟨(R u15 Z762 15),(R (R Z5174 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u54 Z1934 54),(R (R Z6752 u18 18) u82 82),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2992,Z3881⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4408,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5310 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2341,(R (R Z7192 u18 18) u82 82),Z2341,Z2341⟩,(R Z3224 u118 118)⟩,⟨⟨(R u1 Z424 1),(R (R Z4650 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1412,Z5600,Z1412,Z1412⟩,⟨(R u113 Z2538 113),(R (R Z7734 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3498⟩,⟨⟨(R u79 Z647 79),(R (R Z4887 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1757,(R Z5787 u100 100),Z1757,Z1757⟩,(R u54 (R u22 Z2771 22) 54),Z3735⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5222 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z6826,Z1989,Z1989⟩,(R u63 Z3037 63),(R (R Z4024 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27576 ok27576)
