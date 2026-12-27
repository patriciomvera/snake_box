import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17132 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 7231790286609372577804) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 7010591510958326464662) (lf 1941613) (lf 3252619)) (node (node (lf 10403029131) (lf 1044956069761974292) (lf 10403029131) (lf 10403029131)) (lf 1035941177416278150) (lf 1135043461982863588) (lf 123156980039726)) (node (node (lf 3691192343) (lf 8707773033276978577468) (lf 3691192343) (lf 3691192343)) (lf 7852302357) (lf 139104127525053) (lf 860264503768612872)) (node (lf 19596607525) (lf 7047258181) (lf 3178789) (lf 13154115652))) (node (node (node (lf 2483200005) (lf 8560117989505461846028) (lf 2483200005) (lf 2483200005)) (lf 1531963) (lf 16175194347) (lf 113259361976336)) (node (node (lf 9664831626) (lf 1062970469345230884) (lf 9664831626) (lf 9664831626)) (lf 1663051) (lf 16577880247) (lf 109963645616186)) (node (node (lf 1261038683667218452) (lf 14765555780) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 12765696389844703002650) (lf 2105591) (lf 1098983321566609416)) (node (lf 1908903) (lf 15369543845) (lf 3227955) (lf 1098993770618060882))) (node (node (node (lf 4765048839) (lf 14765096972) (lf 4765048839) (lf 4765048839)) (lf 8389107771) (lf 132507192107241) (lf 95667712540696)) (node (node (lf 149534722342924) (lf 101167015591986) (lf 149534722342924) (lf 149534722342924)) (lf 12322920488879339945998) (lf 1153058410315284712) (lf 138555109113976)) (node (node (lf 6107389979) (lf 14765604938) (lf 6107389979) (lf 6107389979)) (lf 138553499295962) (lf 1056881) (lf 1044940127917113380)) (node (lf 128655344099466) (lf 66528037642313) (lf 3457359) (lf 6789032397843495747592))) (node (node (node (lf 84122371432583) (lf 9002839851673342902292) (lf 84122371432583) (lf 84122371432583)) (lf 13423386756) (lf 8255332435) (lf 119856968712216)) (node (node (lf 10403094675) (lf 115461069619256) (lf 10403094675) (lf 10403094675)) (lf 15101141137) (lf 14020102025499227619388) (lf 131955220676686)) (node (node (lf 1319067) (lf 129757942218856) (lf 1319067) (lf 1319067)) (lf 1153045214564941984) (lf 3293449) (lf 1044940128856637490)) (node (lf 133603213631667) (lf 16712016073) (lf 3539297) (lf 990899679288393736)))) (node (node (node (node (lf 1138823) (lf 6789140486433576091660) (lf 1138823) (lf 1138823)) (lf 9076653868811560468630) (lf 139104396091627) (lf 3187075)) (node (node (lf 13624270987) (lf 8707691955289546227748) (lf 13624270987) (lf 13624270987)) (lf 57729259987013) (lf 138554908754148) (lf 1638472)) (node (node (lf 10268893331) (lf 129754989428796) (lf 10268893331) (lf 10268893331)) (lf 12618104422856248573974) (lf 9445872513899808129212) (lf 860285394489851912)) (node (lf 15302172804) (lf 7315693605) (lf 3309861) (lf 13289119814))) (node (node (node (lf 11074084997) (lf 103363488743436) (lf 11074084997) (lf 11074084997)) (lf 138001394393267) (lf 16040943791) (lf 138548129792016)) (node (node (lf 5301739535) (lf 101166210285606) (lf 5301739535) (lf 5301739535)) (lf 12175328519692063694858) (lf 9150697582724241866934) (lf 119860189937736)) (node (node (lf 88520954912905) (lf 1044956072983199812) (lf 88520954912905) (lf 88520954912905)) (lf 121510733439131) (lf 2056431) (lf 860277698713649172)) (node (lf 1908901) (lf 7047274535) (lf 3473729) (lf 15570108511))) (node (node (node (lf 13355786375) (lf 1044956069225103372) (lf 13355786375) (lf 13355786375)) (lf 2064573) (lf 16175194345) (lf 113259898847256)) (node (node (lf 1187983) (lf 103366441533496) (lf 1187983) (lf 1187983)) (lf 13893197967) (lf 1153058410315186360) (lf 123156980039726)) (node (node (lf 14698111115) (lf 1062970471895367754) (lf 14698111115) (lf 14698111115)) (lf 778331) (lf 17249050849) (lf 860285396771553322)) (node (lf 1360147563759845390) (lf 13282196226605860044872) (lf 3391829) (lf 7748263089678137262088))) (node (node (node (lf 9731907717) (lf 990899680093700116) (lf 9731907717) (lf 9731907717)) (lf 1630279) (lf 16443662547) (lf 7379517368183718068248)) (node (node (lf 14161207443) (lf 127555697705016) (lf 14161207443) (lf 14161207443)) (lf 131956429406352) (lf 139105067180253) (lf 9150485880549023481910)) (node (node (lf 1269911) (lf 1099005867192123496) (lf 1269911) (lf 1269911)) (lf 942183) (lf 3490065) (lf 12819300408)) (node (lf 133053390676114) (lf 7315742763) (lf 3342691) (lf 7748542312855034740744)))) (node (node (node (node (lf 1089541) (lf 6789149493632830849036) (lf 1089541) (lf 1089541)) (lf 66524279136281) (lf 131957302051044) (lf 3383707)) (node (node (lf 1155085) (lf 8707745998485074772004) (lf 1155085) (lf 1155085)) (lf 13490512069) (lf 8121147479) (lf 1966192)) (node (node (lf 12282159251) (lf 990900782826569796) (lf 12282159251) (lf 12282159251)) (lf 135804116066455) (lf 1056879) (lf 909832137216704520)) (node (lf 12282355879) (lf 15906709733) (lf 3309863) (lf 13556768842))) (node (node (node (lf 13221601413) (lf 107761535320076) (lf 13221601413) (lf 13221601413)) (lf 7010609527555859234970) (lf 8855513644349823500462) (lf 113259361976336)) (node (node (lf 11745222795) (lf 108862791794726) (lf 11745222795) (lf 11745222795)) (lf 119860593516682) (lf 113643749955258445950943288) (lf 138551887888456)) (node (node (lf 828750302635278484) (lf 111063962566726) (lf 828750302635278484) (lf 828750302635278484)) (lf 9224371956933029675210) (lf 1958111) (lf 9932890132)) (node (lf 1044936279761125512) (lf 15638257863) (lf 3162439) (lf 16375513183))) (node (node (node (lf 13355901063) (lf 9003056020057410568204) (lf 13355901063) (lf 13355901063)) (lf 21475328056) (lf 17248952557) (lf 138548666662936)) (node (node (lf 10805715081) (lf 107764488110136) (lf 10805715081) (lf 10805715081)) (lf 131405532717255) (lf 16980599019) (lf 136351656640566)) (node (node (lf 4093812749) (lf 127557442535506) (lf 4093812749) (lf 4093812749)) (lf 1827035) (lf 3162371) (lf 11409285162)) (node (lf 16040452263) (lf 16712016103) (lf 3359067) (lf 6051198663690790535176))) (node (node (node (lf 13490135177) (lf 111060607123476) (lf 13490135177) (lf 13490135177)) (lf 12027736546106405347334) (lf 16846315731) (lf 8265069170114444247064)) (node (node (lf 1220629) (lf 1098999267706437688) (lf 1220629) (lf 1220629)) (lf 12470512453668972421138) (lf 141304224719069) (lf 7896134315027861192776)) (node (lf 1564823) (lf 1925349) (lf 3375389) (lf 1062954527768805432)) (node (lf 101717107957911) (lf 15906726091) (lf 3244397) (lf 8707809033486695284744)))) (node (node (node (node (lf 4630585349) (lf 7231952416195958210572) (lf 4630585349) (lf 4630585349)) (lf 16711622839) (lf 1957999) (lf 95667175669776)) (node (node (lf 106501) (lf 14765293604) (lf 106501) (lf 106501)) (lf 15638012101) (lf 16712130791) (lf 113261912113206)) (node (node (lf 14429905047) (lf 990902981849858116) (lf 14429905047) (lf 14429905047)) (lf 1108007568553853078) (lf 1007711) (lf 120959097962504)) (node (lf 1035927981531652230) (lf 15906676933) (lf 3359023) (lf 1062960569982378058))) (node (node (node (lf 7231862348606289805445) (lf 8560181039900245147660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9224227823600260169882) (lf 1657386792662171752) (lf 7896134284241535614992)) (node (node (lf 13892968591) (lf 101166478721066) (lf 13892968591) (lf 13892968591)) (lf 5033730061) (lf 136905775456441) (lf 136354072559706)) (node (node (lf 1269787) (lf 129755660517446) (lf 1269787) (lf 1269787)) (lf 9224371956382669815962) (lf 8658034801) (lf 882810541331480612)) (node (lf 102816082649227) (lf 16577781927) (lf 3244363) (lf 1099005865245966440))) (node (node (node (lf 13745036271623) (lf 7231952420594004721684) (lf 13745036271623) (lf 13745036271623)) (lf 1613893) (lf 1974505) (lf 100065759117336)) (node (node (lf 3422724115) (lf 108863999754296) (lf 3422724115) (lf 3422724115)) (lf 13893181585) (lf 16846250203) (lf 131953878499386)) (node (node (lf 221199) (lf 8707908153360427843666) (lf 221199) (lf 221199)) (lf 193522637217886) (lf 3252619) (lf 882810542271004722)) (node (lf 1974417) (lf 16712016101) (lf 3408225) (lf 8707691939896383438856))) (node (node (node (lf 5033271307) (lf 14765162516) (lf 5033271307) (lf 5033271307)) (lf 127008023060679) (lf 8121131123) (lf 100067235512366)) (node (node (lf 10201768082) (lf 990899682778054716) (lf 10201768082) (lf 10201768082)) (lf 133055538421906) (lf 141304224522429) (lf 8265105228598277226574)) (node (lf 15100813457) (lf 1990891) (lf 3522845) (lf 120958896300092)) (node (lf 100617327796375) (lf 16846250187) (lf 3457393) (lf 134149546344456))))) (node (node (node (node (node (lf 1106053) (lf 7453151215494289850380) (lf 1106053) (lf 1106053)) (lf 9076653869361651925158) (lf 7584194667) (lf 3424633)) (node (node (lf 11476770955) (lf 1098999265290518548) (lf 11476770955) (lf 11476770955)) (lf 1035945575462789254) (lf 1135043461982863588) (lf 136351119769646)) (node (node (lf 5838675991) (lf 115461338054716) (lf 5838675991) (lf 5838675991)) (lf 186924761907220) (lf 9445872513900345131228) (lf 860268901815189512)) (node (lf 160535408844804) (lf 7047258149) (lf 3195173) (lf 1044942878508122180))) (node (node (node (lf 4630814725) (lf 8707691942095406694412) (lf 4630814725) (lf 4630814725)) (lf 33539064487979) (lf 16175194343) (lf 117657408552976)) (node (node (lf 9463480452) (lf 8707908128071660404772) (lf 9463480452) (lf 9463480452)) (lf 6107553867) (lf 16577781975) (lf 123157785346106)) (node (node (lf 1261038683667218440) (lf 127556503011396) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 12765696389844702937114) (lf 2105583) (lf 12818939916)) (node (lf 12416508041) (lf 9003074085041038983332) (lf 3277113) (lf 1802335))) (node (node (node (lf 9597689991) (lf 127552744914956) (lf 9597689991) (lf 9597689991)) (lf 1024061) (lf 16175194349) (lf 1245208)) (node (node (lf 149534722342920) (lf 127555295051826) (lf 149534722342920) (lf 149534722342920)) (lf 12322920488879339913230) (lf 9445854497302812360888) (lf 102266258800686)) (node (node (lf 12550627475) (lf 127556905664586) (lf 12550627475) (lf 12550627475)) (lf 16913244378) (lf 1056865) (lf 1062954526426628132)) (node (lf 1053944579064422538) (lf 13282196226605860044900) (lf 3490127) (lf 7231754255613330292744))) (node (node (node (lf 9731907719) (lf 103364025614356) (lf 9731907719) (lf 9731907719)) (lf 125357748953220) (lf 7718199347) (lf 123155503644696)) (node (node (lf 12013707411) (lf 990907379091128376) (lf 12013707411) (lf 12013707411)) (lf 131956429406408) (lf 139105067245805) (lf 123159664394326)) (node (node (lf 1319063) (lf 134155988795496) (lf 1319063) (lf 1319063)) (lf 843877) (lf 3375377) (lf 1062954527366152242)) (node (lf 102266796662930) (lf 9150666052579048063176) (lf 3162467) (lf 8707745983091911983112)))) (node (node (node (node (lf 1204359) (lf 90169349013516) (lf 1204359) (lf 1204359)) (lf 1515577) (lf 139104396091621) (lf 3219847)) (node (node (lf 11476885643) (lf 107763145932836) (lf 11476885643) (lf 11476885643)) (lf 40136939708425) (lf 138555110105316) (lf 1687630)) (node (node (lf 10268893319) (lf 134153036005436) (lf 10268893319) (lf 10268893319)) (lf 135804116164807) (lf 9335178535360133824700) (lf 860290892048072712)) (node (lf 1368103) (lf 7852564549) (lf 3326245) (lf 13288333382))) (node (node (node (lf 13221568645) (lf 990895281510252556) (lf 13221568645) (lf 13221568645)) (lf 138001394393259) (lf 16040911055) (lf 95667175669776)) (node (node (lf 5301985295) (lf 8707691956389057855526) (lf 5301985295) (lf 5301985295)) (lf 129207314800843) (lf 2039929) (lf 123158724870216)) (node (node (lf 101715631349909) (lf 1062970471492714564) (lf 101715631349909) (lf 101715631349909)) (lf 138003542139083) (lf 2056383) (lf 860280997248581652)) (node (lf 1515657) (lf 6912794663) (lf 3506497) (lf 15839256684))) (node (node (node (lf 11208351879) (lf 1062970467734618124) (lf 11208351879) (lf 11208351879)) (lf 1564859) (lf 1974511) (lf 117657945423896)) (node (node (lf 9731940489) (lf 8707709980683172020280) (lf 9731940489) (lf 9731940489)) (lf 16040714439) (lf 1153058410180968632) (lf 9150404811357684154414)) (node (node (lf 14698373275) (lf 8707908148962381332554) (lf 14698373275) (lf 14698373275)) (lf 778327) (lf 17249018097) (lf 891817740988891178)) (node (lf 11745452199) (lf 13282196226605860028488) (lf 3359063) (lf 76974940848136))) (node (node (node (lf 10268778629) (lf 8560172037099036901396) (lf 10268778629) (lf 10268778629)) (lf 47834058006599) (lf 16443662515) (lf 8264961083723387158552)) (node (node (lf 12013756563) (lf 129754720993336) (lf 12013756563) (lf 12013756563)) (lf 131956429357200) (lf 139105067180221) (lf 9150593966940080570422)) (node (node (lf 1269903) (lf 9003074085033454960744) (lf 1269903) (lf 1269903)) (lf 942187) (lf 3522833) (lf 12348809272)) (node (lf 1089973376620322962) (lf 7181262891) (lf 3178857) (lf 111059801817096)))) (node (node (node (node (lf 872488965) (lf 93467883945996) (lf 872488965) (lf 872488965)) (lf 8120639513) (lf 138554573168874) (lf 3506559)) (node (node (lf 1140957195) (lf 108862657576996) (lf 1140957195) (lf 1140957195)) (lf 110514274869385) (lf 8121147447) (lf 2031736)) (node (node (lf 14429642899) (lf 8560181070686570725444) (lf 14429642899) (lf 14429642899)) (lf 1108007568553951430) (lf 1056863) (lf 945860934235734024)) (node (lf 11745419399) (lf 16443580645) (lf 3162411) (lf 120959835824202))) (node (node (node (lf 11074183301) (lf 990899679556829196) (lf 11074183301) (lf 11074183301)) (lf 9224227824150620029098) (lf 1974385) (lf 117657408552976)) (node (node (lf 13892706443) (lf 990900780813303846) (lf 13892706443) (lf 13892706443)) (lf 128656686538890) (lf 13872528070710259515448) (lf 123159127523406)) (node (node (lf 828746454143238280) (lf 115462009143366) (lf 828746454143238280) (lf 828746454143238280)) (lf 8191345281055680184474) (lf 1958079) (lf 120956211945492)) (node (lf 1400875) (lf 16040911047) (lf 3227975) (lf 129757137592428))) (node (node (node (lf 13356032135) (lf 90169885884436) (lf 13356032135) (lf 13356032135)) (lf 175930450870328) (lf 17248952557) (lf 95667712540696)) (node (node (lf 1187977) (lf 990899682509619256) (lf 1187977) (lf 1187977)) (lf 8781650092016033906830) (lf 16980599003) (lf 138550679928886)) (node (node (lf 156132396138508) (lf 129756465823826) (lf 156132396138508) (lf 156132396138508)) (lf 1827031) (lf 3187075) (lf 1062954526829281322)) (node (lf 8781505959233624260750) (lf 15638257865) (lf 3391835) (lf 81372987424776))) (node (node (node (lf 7379382255801213173892) (lf 8707773011286746021908) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12027736550504451858438) (lf 16846315699) (lf 9150593950447406153752)) (node (node (lf 204821) (lf 9003056044246666379320) (lf 204821) (lf 204821)) (lf 133055538446547) (lf 141304224719037) (lf 8043744296414825070664)) (node (lf 8191210140627507527822) (lf 1990885) (lf 3391773) (lf 891817742196850748)) (node (lf 135802102669491) (lf 15906726059) (lf 3285391) (lf 14765064200)))) (node (node (node (node (lf 1409392645) (lf 7453313345080875483148) (lf 1409392645) (lf 1409392645)) (lf 136901614297241) (lf 7584211023) (lf 1179664)) (node (node (lf 79174300680324) (lf 127554355527716) (lf 79174300680324) (lf 79174300680324)) (lf 13490495625) (lf 16712130775) (lf 119858981978166)) (node (node (lf 7896026202252887867526) (lf 115461874925636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9076798001593970114710) (lf 974959) (lf 1044940126038065160)) (node (lf 1368229) (lf 15906676901) (lf 3506479) (lf 14093639762))) (node (node (node (lf 1105927) (lf 111060070252556) (lf 1105927) (lf 1105927)) (lf 1548349) (lf 1657395039200723052) (lf 8043708236831480463376)) (node (node (lf 7600842263877932630150) (lf 8560172049193664806954) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7315480589) (lf 141303956283625) (lf 138553095848026)) (node (node (lf 483355) (lf 134153707094086) (lf 483355) (lf 483355)) (lf 139103322218715) (lf 8658034785) (lf 945860936114782244)) (node (lf 129205167055019) (lf 15503777959) (lf 3359055) (lf 1099008064269221996))) (node (node (node (lf 40133852274697) (lf 7748461254658811691028) (lf 40133852274697) (lf 40133852274697)) (lf 598085) (lf 1990771) (lf 102264782405656)) (node (node (lf 5570207763) (lf 111063023042616) (lf 5570207763) (lf 5570207763)) (lf 16175079631) (lf 16846250171) (lf 119860189937736)) (node (node (lf 778267) (lf 15571058792) (lf 778267) (lf 778267)) (lf 193522637217886) (lf 3293443) (lf 891817741525762098)) (node (lf 16107552912) (lf 136905372803273) (lf 3473761) (lf 103363220307976))) (node (node (node (lf 2885902347) (lf 127553281785876) (lf 2885902347) (lf 2885902347)) (lf 127008023109831) (lf 8389599349) (lf 109962840309806)) (node (node (lf 83572884127876) (lf 8707746011679214305340) (lf 83572884127876) (lf 83572884127876)) (lf 7852417093) (lf 139104664527069) (lf 9298122896727891165262)) (node (lf 123156108083344) (lf 133056612319460) (lf 3473695) (lf 1044940129527726140)) (node (lf 135801968418983) (lf 16846250155) (lf 3482023) (lf 8707908112678497615880))))) (node (node (node (node (node (lf 1138821) (lf 81373255860236) (lf 1138821) (lf 1138821)) (lf 9076653869361651925142) (lf 8389533805) (lf 3449251)) (node (node (lf 13624254603) (lf 7231952429390097743908) (lf 13624254603) (lf 13624254603)) (lf 1035945575865442438) (lf 138555110105330) (lf 1490998)) (node (node (lf 5838659603) (lf 14765490236) (lf 5838659603) (lf 5838659603)) (lf 1761367) (lf 9445872513900345131196) (lf 860277697908342792)) (node (lf 160535408844804) (lf 7852630117) (lf 3227941) (lf 1098986074036666436))) (node (node (node (lf 9463472261) (lf 7231970430594467725324) (lf 9463472261) (lf 9463472261)) (lf 103916399648939) (lf 16175194287) (lf 123154966773776)) (node (node (lf 9664831620) (lf 9003056033251550101540) (lf 9664831620) (lf 9664831620)) (lf 7181295691) (lf 16577781943) (lf 113263120072776)) (node (node (lf 84122774184073) (lf 129755526299716) (lf 84122774184073) (lf 84122774184073)) (lf 121510733439179) (lf 2105535) (lf 9396019212)) (node (lf 1515685) (lf 1892455) (lf 3350935) (lf 1827036))) (node (node (node (lf 10134560903) (lf 129751768203276) (lf 10134560903) (lf 10134560903)) (lf 1548474) (lf 16175194349) (lf 100065759117336)) (node (node (lf 149534722326536) (lf 7231970454783723536440) (lf 149534722326536) (lf 149534722326536)) (lf 13893198023) (lf 1153058410315284664) (lf 113261375242286)) (node (node (lf 14698111123) (lf 129755928952906) (lf 14698111123) (lf 14698111123)) (lf 16913268957) (lf 17249050873) (lf 1098983323445657636)) (node (lf 1433647) (lf 13282160193960349040712) (lf 3539279) (lf 7305541231908302716936))) (node (node (node (lf 10268778631) (lf 7453367392674450538516) (lf 10268778631) (lf 10268778631)) (lf 125357748953220) (lf 16577896691) (lf 131951596797976)) (node (node (lf 14161191059) (lf 9002956965054864048184) (lf 14161191059) (lf 14161191059)) (lf 123159128375440) (lf 139105067245789) (lf 123159932829786)) (node (node (lf 1319055) (lf 134156257230956) (lf 1319055) (lf 1319055)) (lf 876645) (lf 3408145) (lf 1098983324385181746)) (node (lf 133053390700723) (lf 1925227) (lf 3228003) (lf 108860778528776)))) (node (node (node (node (lf 1204363) (lf 990882087370522636) (lf 1204363) (lf 1204363)) (lf 3825655833) (lf 1135039063399416036) (lf 3416479)) (node (node (lf 13624369291) (lf 990899681167441956) (lf 13624369291) (lf 13624369291)) (lf 57729259986953) (lf 8121147507) (lf 1753174)) (node (node (lf 12282175639) (lf 1062970470955843644) (lf 12282175639) (lf 12282175639)) (lf 118211661586583) (lf 9445872510601273245884) (lf 882810539452432392)) (node (lf 1324114368627269638) (lf 7852564517) (lf 3162407) (lf 1044943978019749958))) (node (node (node (lf 10000375941) (lf 8707709956493916209164) (lf 10000375941) (lf 10000375941)) (lf 102816351084699) (lf 16040911023) (lf 100065222246416)) (node (node (lf 9731956875) (lf 7305793449980110340134) (lf 9731956875) (lf 9731956875)) (lf 129206509461643) (lf 66528306077753) (lf 131954818023496)) (node (node (lf 101715094446217) (lf 1098999268511744068) (lf 101715094446217) (lf 101715094446217)) (lf 121510733373595) (lf 2023663) (lf 860285395295158292)) (node (lf 1908921) (lf 16040927463) (lf 3522881) (lf 15838576735))) (node (node (node (lf 13355835527) (lf 1098999264753647628) (lf 13355835527) (lf 13355835527)) (lf 1564855) (lf 16175177961) (lf 123155503644696)) (node (node (lf 10805715085) (lf 7453367412465659838520) (lf 10805715085) (lf 10805715085)) (lf 13893165199) (lf 8255135803) (lf 123157516910646)) (node (node (lf 981886983751221386) (lf 9003056054142271029322) (lf 981886983751221386) (lf 981886983751221386)) (lf 778319) (lf 17249018081) (lf 909832139498405930)) (node (lf 16040452267) (lf 136905372803303) (lf 3424599) (lf 8559919828922833928200))) (node (node (node (lf 13490004101) (lf 8707745989688981749780) (lf 13490004101) (lf 13490004101)) (lf 12027736550504854519879) (lf 16577880275) (lf 8855256894083166552088)) (node (node (lf 14161240211) (lf 134152767569976) (lf 14161240211) (lf 14161240211)) (lf 6107619411) (lf 139105067049149) (lf 9150666024534118629430)) (node (lf 1564827) (lf 1594336947366314084) (lf 3424537) (lf 14966784056)) (node (lf 1499191) (lf 16040960235) (lf 3211625) (lf 8707773004689676255240)))) (node (node (node (node (lf 1409359877) (lf 97865930522636) (lf 1409359877) (lf 1409359877)) (lf 1405189058262908952) (lf 138554371817700) (lf 83572547584016)) (node (node (lf 106507) (lf 111061680865316) (lf 106507) (lf 106507)) (lf 15638012103) (lf 7986667575) (lf 2064508)) (node (node (lf 12282159239) (lf 8707755023276515573828) (lf 12282159239) (lf 12282159239)) (lf 999917328870719638) (lf 1007735) (lf 12818907144)) (node (lf 12282290311) (lf 15638241477) (lf 3195179) (lf 1044946177043005514))) (node (node (node (lf 13221666949) (lf 8560172032700990390284) (lf 13221666949) (lf 13221666949)) (lf 9224227824150620029082) (lf 62129856946281) (lf 119856431841296)) (node (node (lf 11745222791) (lf 127554489745446) (lf 11745222791) (lf 11745222791)) (lf 128657491845258) (lf 136905775554793) (lf 136353267253326)) (node (node (lf 828750302635278472) (lf 14765572166) (lf 828750302635278472) (lf 828750302635278472)) (lf 9224371956933029675162) (lf 9445859000902036996286) (lf 1044940126843371540)) (node (lf 1342130966160039946) (lf 16040911015) (lf 3293511) (lf 129757136912479))) (node (node (node (lf 7305658333200028598407) (lf 91269397528596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 21475885116) (lf 1974509) (lf 6715398552731947221016)) (node (node (lf 1319057) (lf 8707746009480191049784) (lf 1319057) (lf 1319057)) (lf 15101190345) (lf 16980598971) (lf 109963645616186)) (node (node (lf 156134677889044) (lf 134154512400466) (lf 156134677889044) (lf 156134677889044)) (lf 1827023) (lf 3195139) (lf 1098983323848310826)) (node (lf 1433745) (lf 136905372803301) (lf 3490139) (lf 7231952413996934955016))) (node (node (node (lf 1138699) (lf 115458653700116) (lf 1138699) (lf 1138699)) (lf 118211393167559) (lf 16309182643) (lf 9150666008041444212760)) (node (node (lf 83572884127876) (lf 7453367414664683094076) (lf 83572884127876) (lf 83572884127876)) (lf 119861130453138) (lf 141304224653533) (lf 8265105225299742343240)) (node (lf 10805780625) (lf 1925351) (lf 3473693) (lf 12819333180)) (node (lf 135802102669479) (lf 16040943819) (lf 3375473) (lf 127552476479496)))) (node (node (node (node (lf 2483134469) (lf 101164465455116) (lf 2483134469) (lf 2483134469)) (lf 16711622809) (lf 7584210991) (lf 100065222246416)) (node (node (lf 79174300680324) (lf 129753378816036) (lf 79174300680324) (lf 79174300680324)) (lf 128106595131529) (lf 16712130743) (lf 131953610063926)) (node (node (lf 1253401) (lf 990907379896434756) (lf 1253401) (lf 1253401)) (lf 1794139) (lf 14093889000144529899614) (lf 1044909887320743944)) (node (lf 1515687) (lf 16443547845) (lf 3522863) (lf 1044950575089516626))) (node (node (node (lf 2617319431) (lf 990902978091761676) (lf 2617319431) (lf 2617319431)) (lf 499771) (lf 1657395039200723048) (lf 8043744265628499492880)) (node (node (lf 1187857) (lf 127554758180906) (lf 1187857) (lf 1187857)) (lf 7315431437) (lf 141303956283577) (lf 136354475212896)) (node (node (lf 745499) (lf 8707908146763358076998) (lf 745499) (lf 745499)) (lf 138553499295962) (lf 1056889) (lf 12819136548)) (node (lf 128655344124075) (lf 9076870068535266164902) (lf 3408207) (lf 5460866824533992112136))) (node (node (node (lf 9740205138888510980100) (lf 101165002326036) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 125907571875973) (lf 7852679251) (lf 109961363914776)) (node (node (lf 5570453523) (lf 990902981044551736) (lf 5570453523) (lf 5570453523)) (lf 15101190289) (lf 16846119099) (lf 119860592590926)) (node (node (lf 188431) (lf 15839494252) (lf 188431) (lf 188431)) (lf 17248821469) (lf 3178761) (lf 945860937054306354)) (node (lf 1378164162030886930) (lf 16712081641) (lf 3490145) (lf 7453367386077380771848))) (node (node (node (lf 5033517067) (lf 129752305074196) (lf 5033517067) (lf 5033517067)) (lf 1035945575865450695) (lf 139104933028083) (lf 113261375242286)) (node (node (lf 10000416900) (lf 108864268189756) (lf 10000416900) (lf 10000416900)) (lf 5570600981) (lf 139104664527037) (lf 8265123242996786741326)) (node (lf 1351717) (lf 1876069) (lf 3490079) (lf 891820491177246788)) (node (lf 135801968418967) (lf 15772246187) (lf 3506545) (lf 9003056017858387312648))))) (node (node (node (node (node (lf 1204357) (lf 8707529812508821061644) (lf 1204357) (lf 1204357)) (lf 9076653869361651826838) (lf 13429788193594314408036) (lf 3506553)) (node (node (lf 11476787339) (lf 101166076067876) (lf 11476787339) (lf 11476787339)) (lf 1646665) (lf 136355885498596) (lf 1523770)) (node (node (lf 5838921751) (lf 127555966140476) (lf 5838921751) (lf 5838921751)) (lf 12618104422856248672278) (lf 9445872513900345000124) (lf 860280996443275272)) (node (lf 160535408844804) (lf 7315693637) (lf 3260709) (lf 945864786217418822))) (node (node (node (lf 10000343173) (lf 7453331359479384997900) (lf 10000343173) (lf 10000343173)) (lf 103916399648923) (lf 16040943823) (lf 136349106503696)) (node (node (lf 3154255887) (lf 7231952430489609371686) (lf 3154255887) (lf 3154255887)) (lf 5302214667) (lf 16577650871) (lf 117661166649416)) (node (node (lf 101715094462613) (lf 134153572876356) (lf 101715094462613) (lf 101715094462613)) (lf 138003542139091) (lf 2056439) (lf 1044940126306500620)) (node (lf 1351817) (lf 7047274567) (lf 3440961) (lf 15570821224))) (node (node (node (lf 11208302727) (lf 134149814779916) (lf 11208302727) (lf 11208302727)) (lf 16912982202) (lf 16175194345) (lf 109961363914776)) (node (node (lf 9731956877) (lf 7453331383668640809016) (lf 9731956877) (lf 9731956877)) (lf 16040714443) (lf 1121531563521933496) (lf 119858445107246)) (node (node (lf 12550627467) (lf 134153975529546) (lf 12550627467) (lf 12550627467)) (lf 794719) (lf 17249050865) (lf 12819152934)) (node (lf 1360147563759878158) (lf 13282196222757368004680) (lf 3162451) (lf 7453115184498247565320))) (node (node (node (lf 13490004103) (lf 107762072190996) (lf 13490004103) (lf 13490004103)) (lf 15302434948) (lf 16846332147) (lf 136349643374616)) (node (node (lf 12013723795) (lf 14765457464) (lf 12013723795) (lf 12013723795)) (lf 131955221397648) (lf 139105067245757) (lf 131956025983066)) (node (node (lf 1564833) (lf 1062977070173093992) (lf 1564833) (lf 1564833)) (lf 876647) (lf 3457297) (lf 882810542673657912)) (node (lf 133053122240658) (lf 7315742795) (lf 3309923) (lf 8707754990291166740488)))) (node (node (node (node (lf 80273610948740) (lf 8560027917512914272268) (lf 80273610948740) (lf 80273610948740)) (lf 8120639543) (lf 1135039063399416036) (lf 3539325)) (node (node (lf 13624500363) (lf 8560172045895129923620) (lf 13624500363) (lf 13624500363)) (lf 57729259970569) (lf 8121147495) (lf 1835104)) (node (node (lf 14429659287) (lf 108864805060676) (lf 14429659287) (lf 14429659287)) (lf 135804116164759) (lf 1056891) (lf 891817738707189768)) (node (lf 1324114369164140550) (lf 6778560549) (lf 3211559) (lf 1098987173548294214))) (node (node (node (lf 11074117765) (lf 7305793435686459179020) (lf 11074117765) (lf 11074117765)) (lf 138001260109995) (lf 16040714415) (lf 102264245534736)) (node (node (lf 13892722831) (lf 8560172046994641551398) (lf 13892722831) (lf 13892722831)) (lf 128657491869899) (lf 13872528070710259515496) (lf 136352864600136)) (node (node (lf 720660063086346376) (lf 8707908145663846449220) (lf 720660063086346376) (lf 720660063086346376)) (lf 138003407855819) (lf 2023615) (lf 945860935041040404)) (node (lf 1908873) (lf 16577798375) (lf 3547567) (lf 16376127604))) (node (node (node (lf 11208417415) (lf 8707908114877520871436) (lf 11208417415) (lf 11208417415)) (lf 1564847) (lf 16175177961) (lf 131951596797976)) (node (node (lf 1187981) (lf 7748515317645549535288) (lf 1187981) (lf 1187981)) (lf 16040714383) (lf 16980599027) (lf 131953610063926)) (node (node (lf 1812111373) (lf 14765670482) (lf 1812111373) (lf 1812111373)) (lf 1843423) (lf 17248952545) (lf 12819185706)) (node (lf 11745419407) (lf 136904835915977) (lf 3473751) (lf 8707493781512778776584))) (node (node (node (lf 13490069641) (lf 108861583835156) (lf 13490069641) (lf 13490069641)) (lf 12027664488512367419398) (lf 16577880243) (lf 9150485864056349065240)) (node (node (lf 14161436819) (lf 1062970470687408184) (lf 14161436819) (lf 14161436819)) (lf 63227757748243) (lf 141304224719085) (lf 7896134307331279798330)) (node (lf 1237135) (lf 1892581) (lf 3490073) (lf 120959098355768)) (node (lf 31339772796967) (lf 16846266603) (lf 3309929) (lf 115457848393736)))) (node (node (node (node (lf 2483101701) (lf 6936804511016068513804) (lf 2483101701) (lf 2483101701)) (lf 12416639129) (lf 138554573168868) (lf 83572547584016)) (node (node (lf 139277) (lf 115459727441956) (lf 139277) (lf 139277)) (lf 13490512009) (lf 16712130803) (lf 109963377180726)) (node (node (lf 14429642887) (lf 111063828348996) (lf 14429642887) (lf 14429642887)) (lf 1108007568553951382) (lf 1007727) (lf 9127583752)) (node (lf 15503646887) (lf 16443613413) (lf 3244331) (lf 1062960575552520266))) (node (node (node (lf 13221798021) (lf 108861046964236) (lf 13221798021) (lf 13221798021)) (lf 9224227824150619963546) (lf 70926084186217) (lf 138548129792016)) (node (node (lf 13892706439) (lf 9003056034351061729318) (lf 13892706439) (lf 13892706439)) (lf 7315480645) (lf 136905775554745) (lf 138552290541646)) (node (node (lf 828750302635262088) (lf 127556637229126) (lf 828750302635262088) (lf 828750302635262088)) (lf 9224371956933029609626) (lf 1056893) (lf 860285396368900132)) (node (lf 1342130966965346314) (lf 16577781959) (lf 3342663) (lf 1062977068226936936))) (node (node (node (lf 1122313) (lf 93468420816916) (lf 1122313) (lf 1122313)) (lf 21475885112) (lf 17248952553) (lf 9150368770466037219352)) (node (node (lf 1204243) (lf 9002893914660080746552) (lf 1204243) (lf 1204243)) (lf 16174932169) (lf 16846315739) (lf 119859250413626)) (node (node (lf 156134677889036) (lf 1098999269451268178) (lf 156134677889036) (lf 156134677889036)) (lf 193522637217886) (lf 3219847) (lf 860290894866645042)) (node (lf 1974447) (lf 136904835899593) (lf 3318163) (lf 101164197019656))) (node (node (node (lf 2885787659) (lf 990907376675209236) (lf 2885787659) (lf 2885787659)) (lf 113812943986823) (lf 2007157) (lf 1425454)) (node (node (lf 83572884127876) (lf 107764756545596) (lf 83572884127876) (lf 83572884127876)) (lf 133055269986450) (lf 141304224653501) (lf 8265123239698251857992)) (node (lf 15100813465) (lf 1990887) (lf 3490077) (lf 12617244732)) (node (lf 135802102669463) (lf 16040943787) (lf 3441009) (lf 129751499767816)))) (node (node (node (node (lf 4630618117) (lf 990893082486964236) (lf 4630618117) (lf 4630618117)) (lf 136351858475160) (lf 7449731119) (lf 109960827043856)) (node (node (lf 79174300680324) (lf 134151425392676) (lf 79174300680324) (lf 79174300680324)) (lf 1044945627757707400) (lf 16577880279) (lf 138550679928886)) (node (node (lf 31337759285257) (lf 8560235113882099269700) (lf 31337759285257) (lf 31337759285257)) (lf 12765570287405265141786) (lf 2105595) (lf 1062954524547579912)) (node (lf 1368201) (lf 16443547813) (lf 3162419) (lf 1062964973599031378))) (node (node (node (lf 4764803079) (lf 115458116829196) (lf 4764803079) (lf 4764803079)) (lf 8389107771) (lf 1657395039200706664) (lf 8265123208911926280208)) (node (node (lf 9346855575561) (lf 9003056036550084984874) (lf 9346855575561) (lf 9346855575561)) (lf 1695823) (lf 141303956185273) (lf 138553498501216)) (node (node (lf 3959644179) (lf 9003056051943247773766) (lf 3959644179) (lf 3959644179)) (lf 15034196186) (lf 8657969249) (lf 11006631972)) (node (lf 128654538793098) (lf 1908841) (lf 3440975) (lf 6051162634893771505672))) (node (node (node (lf 9740205143286557491204) (lf 990893083023835156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 15302459589) (lf 7852679219) (lf 113259898847256)) (node (node (lf 10134659219) (lf 8707773031077955321912) (lf 10134659219) (lf 10134659219)) (lf 16175079625) (lf 2072701) (lf 123159127523406)) (node (node (lf 1288081172219478030) (lf 16376365172) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 15101304993) (lf 3211529) (lf 120959098306610)) (node (lf 102816619585683) (lf 16175145161) (lf 3514795) (lf 107761266884616))) (node (node (node (lf 9597722763) (lf 134150351650836) (lf 9597722763) (lf 9597722763)) (lf 963883583378350214) (lf 139104933028069) (lf 117659421818926)) (node (node (lf 10201768068) (lf 111063291478076) (lf 10201768068) (lf 10201768068)) (lf 7852417045) (lf 139104664395965) (lf 8265123247394833252438)) (node (lf 19596091396) (lf 7315726437) (lf 3522847) (lf 13154902084)) (node (lf 135801968320663) (lf 9224444023324234301610) (lf 3539313) (lf 6051198665889813790732))))))
set_option maxRecDepth 524288 in
private def p17132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4de03e81b4826704cc0b181368b3318442cc49b1868e0d640a985d90ae718342b949af821e04d22fac5f50b7526b626889ab899e0dea052c3f50861028605080050149269604282b293430fe415784d706f5267e0ac80c0933b04f4191460b883a10f22f8c085056917761c883f10821167e2d585938bbe17722c6c4210a69157e1a8824b09ba14d2131c03504c5156623a80ef03cd154e232837b0932121a0c2c383030908861d5804104e505f60ba8134813701742c180758c16157a031c06311d20e54468839111d60adc46d89af00c623a41ca88d1072605f44764063877e018c2c681b100c61f5c2c6888704420df404d839911d6060c2c285590be216042a9859300ea236c1f3859f117201f40da81c5133a137c47380d1006209841a282e1014926761f3840708660aec40e80cf03b5266e067809e8b3f018c3eb822101360e64475807511b60dc44c580d18576207204dc99b00c61f5c46880d1044201d446d88ed05720c0417d859f103a2174470802d01360c3407b813502ea02924cdc8d101a223b41b9830105f62174470809b05ed167e03187d711a20a3c2c6888704420df446c803f0b62154c2cf80bd118301742abc55f0aae160c0c245b18b0206122cfc0630fae236401f83bf053e2344147858d01a20e8c2d88979057e1154173458d80c61f5c1d088d1044201d446d839b056e23aa265c4d50a69131e2658521098d088600c8017137a234203ac07500c61f5c1be8371044223441d088870566060c2c085530b6226dc162828d11b1088606888ed00ea05f61b882fb13560ad203ac0d111da003403a859f11a101d603187d7010a2074009808f1172003400480d111da0df41b783a10732221c47583e9030616042a985e311ce01d4470845d06da0e9c46c8291134101d61b989a280c7018c0be88eb0732234403a88b90106023c4cd407582fa23ac1cd88871376018c03a800d06fa0dcc2c688c9030e16042a985931182207404288db07d606dc1108223133d23060be88eb07322344031800d01a223b415c88db0b3f239c1b982fb13491636473845505271404209417d80c605f444383a1135e23420bec40100c603441df817d07460a6c4ce406381a223b41be837100c6069c44389b111a20e6401588eb001e0a4c42e80210b3e067c45483a9137e16042a985e30b1a0f9c1b6458d8b1a236a2cfc45d08be238407788c08b1b26b415a429380c6034447681a7110e26c4468802b001e035c1be837101c6230422f81810b02154c2cf81dd0442270c45c81c30526072c454429386e203444768063034e221c4d888d10056003c07188c101ae117c1be81810b02154c2cf81dd0442270c45c81c3038a16341d4818d0082236414982609387069c44380d111da018c4d888d10056003c07188c108be0df41cc88eb030216042a985e307d20db41d4819f1151270600e81869363034447689c1004e26c24e0c06301a223b4007809b13630c0442e499b903a0ae446d409b81a223b407282fb11c1018e001800b133626c41d088d1003e2074031809a9363266c443801d136220724ddc39b0732221c01188d0937318042f8499b937626e44cd49b1800626c24dfc37d0742060c44349bd8742221a4ddc00b0076012446c89bd11a20e6447585810aa6178c2c9858d008e22a41d3800301a223b41be8373031e07b44dd88b907d20db422f88c103d608840db8077136220724dec5810aa616c41d380d111da0dcc1448273060a0bec17b88e093770dc402488d9074e011c45485810aa6163401d818d038a06fa4dcc37d030503464dc839f110e0e744688023072e23ac1be80d1030526e61ce88d1072e23ac4d7c2b7057a236c042881c81a316042a985b1073a23441c988e906e226bc42e80d1056e0af446d881d005a027406587d7056626de15f82c511b20e9c3b6c03f04e103461ce88d1072623a41b787690eda0a1c144828f11b21f5c0248281004e0b3400789870252034403949af873a23444d789b5856e236a4d9c0251363032c04e49af873a23441b882b505fa26aa4d6c2ff1357239c19288e09353129c08c8204934f003400280fc934b23844d1c32505f126861628280933f07a4460499d800a09824cdc1a7110d2666094812502e5265e1b98266932b0e340c34993894e046418b4991896a12ec29a46078062098a2b7c56f0bbe181a07fc4d3066903e607f800701f1263e041809a931b0ff404782b289b7136c119498b810626260e581be930f038406f817292ff25fc2c6450d86aa10bc169450b8a16147c28649858b2216d62eb85b48beb18442fa49838aa616c24c0c5b112ff18242f5497d8c12164a4bdc39904cd25e61d382708bdb155c2f64977874206224bac3950532098a2cac39d04cd163e2c7860b0b2925ce304858c8b4316842cbc6010b2d031606285678bb6105e2fd85668827105c1b88412822b0454088800e92e3042c084800e8917029c061406981c6079a031c06300d2003a242c48b06e612124b7c0e311bf11ac0f348dd91a60ae446e48cd92de237c15e88cc92df0aec15c88d491eb0af447a490d921a0af441547e585120a3c3f247ff86ee07840cc404b8096013c0b947d1842e043409947bf8062099a3dec02d01f9005600a87bd0026005c3ff47bd802a1f4400e87bc802b005400d80210f7d25b64ae82bd1081) (ReplayFast.packedGroup 6 0x1dc38a82870e7a00fc125824d03d6296c4c1855104e6036c06c875d860a0bdc3ae4a5b8b02296a000c0010b112a2e126824f0f5f0eec02981988ed31da43d784ad0f4d2a26126824f055e0ac41ba800903312a1e1ca8a0084db0e9c1364a8580920a0a541c44f08252a061ce8a7f853627c253ec39d0f7d29ee14c825e94f30e5412f49b984960934077847503d5101e4dc840694ef11640ed4a138496093c5094a7588d60792539c39b138929c6125824494df00cc4e7484b87d2212a123c24b048d29b614683a7007e09ca535c39d13e129a60388134921f0a241d3890e94cf093c0ed4a6587620a0a531c5250a5e1322530c0d300e5297e292852f09890a7614e839513e1297623489dc88df11cc2374a5b804205fa0abc09702ad288e0558a2294b30af44334a57821e04ba4a4c14b09ba0cd2495c54d0989246649582568ccf040c24883068637046418d45d78cce175c48c82bd129103a607680e902e525164a28845057224924b6c96d124128ae14d8a3e8fff1ffc5154a558322074a07dc03501f5267e23584868aef15a42bb899e94a7159c0604a5185060b4a2bdc57b01812936526814503c529362ac8a4d03c9293e1fd81c0949b11cc19a4a4b804e01ca524c5c10bb5291e08c8318948b043c18c4a43801603d2508ca110b7d156e2ad85c48a3b00f41d4851c92f700c44bd4a419216218c18088f6947f00ac1304a3d876e0a0a51dc37106f2121a51cc1d9082528de1cd8188943328641604a358726121a4ffc92b13fd28ce12a81570aee16aa518c0a9018128be1cf8486945b11a44ed4a2b83f2079a2bdc4170af5174e2fa82c08b7b174c2de4a298a42149c2844a27893e14d2512c2a31447107c160446f88de14d20e3c41f038d28860198188943f0f1c50ec5ed0b05286e269833b0a11157e253855e933b090c4ce4a198c0a030250bc0a70181285612189e494270fcc0de4a118b9a0c22306c60d0875283e0188260941b16642b144cd899a0a8c1914a0b81560b0a504c4dd0671183e016809c8af315e430745758aea0302503c1df040128160b2816f025d280e0868206933f267c0ab49d78732097a4cec53704a914461dd8282887f052c26e8336887310fc2888438932b150412a492b8ad216aa460c54304a9164e2c9859a8c27021405146118b5a17fa190c2ed064118361ad86098b2617f2302c5bb0ac5180620f81c88aeb105c2ba45fb82de04d22fcc3590ace030a022c043008a05ca28ec0010af90316062835882bf057c28e45f38152030a2f4c0ef08ea07a22d8c003001603f21c5c38b0b61179e14689d68bbf005c460431f86920c7a056c3510159175e15d892a8b1b13442c6413787d604da2eac349133916be010899486470d2419142c1869a0b022adc5af0ab516b62d785ac8b3b16bc2ce456b8b5e15aa0afc5df02bd15de2ef85768b87177c2e145a58bbe17522b4c5df0ad1162e2d2858a8003175c00045e58bf617e22e0c5fb0b81173630285cc8ba718342e945c98c1a17222e8c6110ba1172e30885ca8b7718442dd45a38be6168a2dcc6010b71178e30485e28aa318242a845c78c12171a28ec6130a390db62f2836c8bc7178c1b6457f8bd20db22bec5e706d9057e2be815e8af715ec0af455b8afe057a000c55b000115562aa80008aa315440004a01806a099a190c34906410c1e1a5830686130d2c18442c3869a0b0a4fcc35113f127ce12589f281ff0d4407f49e1869e27824e5c3531395276612589d893ff150c12b49c787d6271a4fec3891381265e018899689b7092c26d41d3849e074a169c35505a50cc61a88330840709341014207849a081a104c24d041108e612582388467092c1194231849608c218dc35306350c661a98318862f0d4c18b4201849a0802189c35306250c561a9831486c30d3c1b0433986a20ce219ac35106690cce1a88332866f0d4419b4205843608124c9c353132526a612689a892eb00c44ba49fb806a16522b6c6050ad927e60a480fe93ef011c029829e816b014c1dd8284816302d4058800e840b093424e810d04090d5e1a3854306ad27d611e89e49237246c17f82fb10cd246e43a8301123527ae08789ea923b0bfc48e40ad829202b40b945798b5e15e24f9c4d504650d6e1a3835a93e300ac13249ef884610841bd4957849a043410046038c0a180a496c883125a0bf44ab49ed8a42149c28149e988ea27a24f5c353094609e418c49e981de0bda4f3c29f058a0a124f2c3470a860d5c2cf8254863f04f4176831e93c70d3c0bb854906c108d6125823493c305dc1b049df806e099a4eec0e505f10ed61dc83b50a69276e07282f693b3135411a458d8a8e16324ebc3a7007e0f1c2f7c05f0bde15862eb856093ab029c0e44237849608da4e9c24b09aa08da4e8c3fd011e07024e7c39f0311243e1c083c6885b10b4214837a909701dc0db483d853e0b2c14246d18da2248c146890e8da30a3c14589368ccf20f441982b71095196632c820d04261b4232cc667041e19624e6c5270a3e13224e5c10f062d24ae15c892a939305840b4812e938f01f40db445782c205a409a444988ae112429a49c5805e06224e1c4ff090926fe20e80a7038d26f629b825286b30d1c29f835893770e241f48077138206d44be8580897f26b42a28534897312e425f8534936f074c04480b90565)) (q (ReplayFast.packedGroup 6 0x182421e448d873628821bec3f1055d0da626e814b046d0c760298510860b152c26442f18a8e132a12ec217040d09562698330842b0fcc20841ed88aa10420a7c3f1056501e61fe82b4805700c40158037006a0044002839d073209741ca872705fe1fe400280110e4e01e417f884680f30014008872705fe227c00280110e4e01e417f896480f30014008872705fe01e40a782bb128d053e008837d030616044c18371000a0acc15f871f05fe1c6a03cc37106fa0dbc4b588a510a21ff400189fd0b02171c4b980db002200140a788b7007a154403b8079117e253415a831d03da07140c6836907560bc449f8305050507b600281be829f000c4fe85870b4616042e380db0e6a06640f6819d11e6047c10a853d02a2053c12a85a70b56180c2d284af0a2a1244246848f05e2178c1f383228e6b07140e589bb117d1c9e43d87d3100a1c9c1b8837d10a621c415981830b02260c15f871f058a21ba393c2bb10f91c861d4803d03191c7e1d3828d0ed90f1e1d3828d078d1c6e38c893a8637129c18d471986e20dbc16282810e2b0024159471388d20c944ee4711819e0282387c4fb0e1b0e5c244470984961c1e11e86868e0b0e5c1f884148e0316b412b46d58a7a095a201c3710805195607287bc8c3b25cc0c645cf801a001c04f45c1841e084c32a457f88b20f8a2bec18b00ae06c22b7c00700162982295c007001a266a241c3a7078911e623482f688bf083430e40478e8e06843a3819b008d06062da857c808f0604023845f07060e0439c445f8f060e3c3a040478302011c3a3445d86ea103222dc5c10b9d0e2e1cb845c83470dbc1ba8410830b15bc090416d864a0bca023c73d008e1cd40b687a7030a068c1c584ab0046117c0c3438b8512008c126821f023a061c2c485610e2a0a9601f805e830b149429784c30ed21a4a0b6c5250a5e1e0c3c284830e1a068c3b384c3095a1a4a023c1850afe011c0b687a7051600fc011824d08f2061c27d85890b0615842f6805f121e04742558247843e19643b7416d80ae11dc1c58a8b0f1a0a3c509874b151605b4123877282db092c111829f0da9011e545816d008e1d120b6c19f0e35011e2bf82890e1e008c1cb852b02da093412781870b02160c4c185ed121e12ac242848709f60ddc22d837908d206642f18335007600240238271056a0a94388457f95161df43c1870109070e9c1268017051a00fc0c385890b0615842f6805f078e04742558659043e1d9a23cc3a7072e0a340c385830bda0f141e3843309561176206840386f2120a123c4fd048d0e960018a4287171c4c54587650e0a1d8401181830b0617b448784ab090a13ec3af418588ba2a2c0c2877d0f061ce41d3819f0e1a0a3400b81870b0617b41e384ad033a1d9a0c2c45d08061cd41d2838b0e86008c0c2871f03461dc40c384ad08bf160c2f6890e830b0a241d3845f007e06144c185e304e20bec15f82a50f661e7c3cb832515110e2e1d2838b0e79100e22e84030ec226e417d879c81970094065809d810a0272201ca8b08061d6c4dc82fb0f0d100e38489b908060bec3cf440393720e2c17d873a8717008c14483a7030e0e2c2c185ed121e0f1423c84030bc5117622e87070afd1c2654587590e121d6a383ca8b0e0a1c1c38987098e6e1d8c011818307a6067c38447138496093412781e503c60ddc00581988e0f092c126878514ea1d62382c24b049a1d6c53a878e8aff092c12687b914ea1d8222ec45d0f060e963a087b7033e1c6c1d282bd0e4d0e961d282b70f290e96545878d051600fc011824d049e15fc0c180030b0206644c183a48aff0214545878d051600fc01181830b12158402e80bd01390e961ba83a5134a0afc138445d88ba1c142bf8701833e1c322bfc57f033e1c7a2bfc2b70e2609cc2bf83e90e0d15fe15b87130afe116c23187008e27067c3884701849a093c0cf8713057a1c6439087008aff008c387857f0b16060a387ca8b049a093c1d283a70332011c3874745833e1c3a383c19f0e0d1c1622e819f0e09117622e873595161e2222ec45d0e791c86192808505f20ad4005837503310f4e00c82bd056e0f4a22ec77f002e1eac15e82b703060f4e1d3828d007e16042c48583130615842f6897900ba0f1405484351431061600b8581030909ce125824f03870ff404781c283031d1c545824b049a093c1e9836f06fa0dc41b983a1072a0e741cc8199007600240058047038607ac0c08735050e11743c787b90eca1d143dd8755074e005c1f481830b02260c2f1827308c60c1417b87a088bb0a1c125824d03d6093c0e187210eb61cdc3b087490ec60e9c00b83e9030616044c185e304e611743ae47218f121e9c22f82870496093c0e183a713be260c2f1872112f21d4c15f83e705661d324efc5810e7a1d3e00b81848e430e9c39047358e8e0f4c127824d06de0664397c00304c11c864c185e312f20fac1f482bf05661e5a0c0c7210e3e1c3c38d87050e0e1c241f483a708be178c2c081808e5b0fa42f1472b86ea0aca394c1990006099a1e9c3d30e8d1c8e1c18a1f03091c0e4c1897887a72a2c125824d049e277c133825f000600140038011006a00ac018819906ea0ddc1d283d303861c8c297817106320bdc125824d03d61e243a787350e061ca4395872d0e5e0e0c01f807701ba00040c1474f8e9e) (ReplayFast.packedGroup 6 0x2a860ec80a087d7111429a42a9869a0d2403e83eb05512a7e24d84c0953b1e14192800d05f109b61a6834b04d906de072800e82fb00fc137407b92fa01ec0db813f0aa10186030817c9537162c3a7417f815605fa54cc47d08fe1d62527c24d093a14d203cc08f00f1014e0298a4e8097012c0cc4a97906220dc1448842949f0eec140422b8456293a54ac46f03c911ee23d8692952711c423685349523119c2328534951f0e7c244423989aa08e2300c0ab0c0124661c883e28ccf126424b837a8967086c50143d79232030a090c103092214f412b85a70ada173430181210cce0bfc25943cf879e0f5a13cc4d3099e149c3a4847f09c209e44d64a8d835e131a1ebc3d713592a2e2a28502951311f43a44a7586de0dcc08b84e105f2002c1404a6184fa269452dc3b70a6927463b883e28bef0dc41bc85f693770e6413246eb874209922fec54d06c117de26889ba8a7327440e941c98a721baa0bfc41f144605fc0e4415d883614e41e0843d0bee17f42e6815c94b32464060415d8b860572524c46905e5291e1bb83e28d0f06ac098445d86de117211fc687047e1a52505c03504c10f561fc82ae879b0f541e689ac92ff071c511817f8b86166a000c00102fd25ae163898c809f039c027485b8886216a1c3c38f070d1b4626986d0925f11044bf48e5883e282a427c4a7109d156e1a6855a8ecf0b2c3b348d79242210415c8940919f0fd415748a3873227c2380c3b305a21e52308c611144917fe2a087010bfd1f361d982cb08611f163e282890f991846308843a90c327e40a7485b873223ea42cc85910c20bec42d4765870625aa1c3c3870702228a350c38307120e3c497423d847a0c0417e88e4847b235c17f88ce842308f4108467384fa1d9c33986a106521d92521c2d1014928464b8813492cb24944b282fb12a51a863b3867300160be223ac475142114ce11e86a0842304ec519418584220612298c5330a6221de07482f48dd70f0421e46738a5a0ecc08b89a48cd719cc37582130cd51abe357864690d321dc17d8868944b150412b4839851620e2351c23d0d4510ee2a0843a8dd719cc3754a1f87ea0b1c1574a198082063a509c16306c1231e46288cb056e231a508c0ef05f127f619d850293bf1a4c10986168c5b1a4c107862c8c6f090c31b45578aae017a4eec837051a210a4dec853003a201247fc82911fe0ae447b49bb890e140a436c2b910d919b6107866c9373196403149b7920e23dc14787da92030e4c48049a5876609f24bcc17906c104561b7897880ab00240018195022a01524cdc93512b60a343f948b1875222c241ec83d07660a7a4bfc391120125e61b884308db308f436c426b87ea0aca040c08100fe05ca0aec49104d60574184497787ee06fa304c60906b1253614787ca929700b439b80a2928f0da419f467d814e19f2249c37706f210c20c2c101092606123c7c2330f1e08d239ec3f70e7924061d683e291f70fb4208475988561d623cfc9010f3e23ea433c86710de0a2c3e9469f841a1a7a49fc8eb11a224f615e881c917f0874291852d117d045e18b8313022e0a0234bc20d0d2d22fe1f084c88b7b03cc321457990fa296440244e1863222fc1894141828216f426642c38156041c161415589c215e40aa42c384d6125416149158426190a0c2c185096514ee29d835a921f003400580ba8233046410448f3820e0c1a466c5230a5a1302161ca1105850bb617683068ddb084c10686ec917f044c17c48b790ce21bc144887a914b05a4104455580ba01d42aa4881866e0cc40a282f68da30cec19b415d82ba0b0a2c8c6d10b21208e1068684903723344118819056e206a428c14b02860be204dc0170e9e0a3401f809a909f0464103461d8c3a16023fdc00b00e516163fd892f051624f2203c4070b09209e4a5884f057224ba113c0eb044d209612189bc8fff258442182bd12451ff607482f88fcb1fdc492828b12711eee0a582388b6b0ea4390897f078916463fa87e50fbd089e11381e88b1f25fc0c7418d8b1e0632110c5910b6a08823dcc2bb05811e76002879c8d5f084c35747b7880a1a5207ac98701e91ece146828f12291eae25689648f4f064412e47a1904e0adc412479f857220b23cec00900e51e5e07381e68f2b0124140478f811606fa1e9c38707a5013e02787fe8f1b093c4db4769875a1da23a0c3970e810bc612582f0899b02ac51241418282133212ec10d04b91e260bb89ae8f0f00c43094785864a0ad23c1c03301f91df64c380fc8ee7129c5234771875a0ebc29a476f86b62924161476d80a209fa3b4c3ed07220dea3b3c3b305011d96299852d06a6045c18c804d809a05ca3b1c30111011d8623781e88ebf0d5405781728ebb0eec4d6475b85da21da3acc42706f51d560538a5306b11d4e054841b05851d36046832d05691d2e29185290a051d262a284c08ce7083c10686728e8f0de420747458e3e16d42c44743806e25da3a0c4fd081d1cf604181be8e770e5c243472d86fe1cb239cc4550825179e00985e68e6f003407a4735807a177a393c1db033a074a38dc3a9078918361f981c08b3f150c12b859f06ad156e2ad82c08b8f14fc30645a380820eac138458785ca07641714511873228021a8c46b03d10d3e1a78351067d132e1cf89c4895f082410f41c78156071a247c53f06b2))) (q (q (ReplayFast.packedGroup 6 0xdd4449480781d20bda27cc4f90a69200e43688729003200440382b7100523c6469830111e10a0652d82808473091412484f708de08e2252c4a509420dea593c3f90a69224e1bc84a8897b12dc25e85349117226c4458289112528f62548534920f003408d47e789d613dc29a47db964e1f6a3d9c05114791b2e4648907095a242a32bc6cb041a195a3bfc77f0e160a3c3bd45858b0a1ecc3f182890fcd26ae4d58414929b199c2614831908625344184b2989522bb2593c11f10c502de05b833e964b15142824b238a4e147c261498f8062263a590c11b02e52c7e33384be963b0b4c1744b1b8732104258cca9106f52c5e1da8198819b0c1426383970ccd031e06680c702e52c5607986168c9726b428146458c8a190432386490586192a376c6850cdb083c349433582920cd22ecc6ed0cda176208bc49b022d2c4e0468089133111be23781e69623131424b81e6947b0c4451e48fd8fb60a2c47e4b0f824a04a40404aa3811a0ad2307c24d021a05ca26cc2ab09b22a8c1694225844a17a2040c0810c1d1d9e2a4833b06c10ca61858327065214d40268766961b05dc0878130816302c40e9488383962b2a434c2c501691c3643488828d63022c0b946ad8d5a10143584467843a04ca232c3970e1a2afc232846707d6103a0a3c14702e5291e14b8318869f291c240404d869e013252dc34f14b50fae1a783ea88930d3c2244a95869e2a5207ac34f01e92b961a78ae495930d3c5644aed869e2bb255ec34f157924961a7892490ef0d3c43b4761869e1d824e8c34f13a102061a7808095270d3c5494a91869e2a42530c34f14c1012e1a7804a949f0d3c527477d869e1df24ccc34f13311dc61a7877085e30d3c178446f869e11ba074c34f01d101161a780448b1b0d3c2c643b5869e0ed225cc34f097112fe1a784be93230d3c4c84987869e261a29ac34f0a6905ce1a781729617199c2624b098b0617b42414b0786ee121a3d2c00d03810d3e1a787a49237009c07e48f386f20dcc20847fd84c2097c001836f05010d562178355049e1ff22fcc49511e50fae22983ea88c7118c536427184e2044c18a414b829613741b4823515961564504457789361312110c0a70bf1040608081030441127e1c98488809b014402643cb812e15da138c3130ee6127c0f34181830209c21e4c52d0a46130a110c22112350d8e1e583630791296e1d98a5a960b06840e9401f803e20321edc3db10b3126c1824675876e19d2085c47110b1018608580609513125c5444ac385222b0a339c3b30ce52c0e109859e9437152450d4b018b56094257dc249047209121ebc0a907ad2b7620d8610941b076420848e388aa076a2ffc4d30a0d10a621481d28beb14f41eb4449879a1122199c56706ad06de17e88e2816f0ce419984d3068902ce0b780b3016e04d40db8130887b17fc21e443b883a17d421d49d58a962bea245c48b141a27522b3c56709152ac624e8206930306fc11b48dd91ba207a231c981078d0c26146830881bb118c06e4a1985c60bac05782d2938f14dc1eb443d8a8210f22d0c0970ea9088e56e883083bb127410140dd81ba088c0ee85a1138d251647e8289120d245e4a28a19122e0aec4184a19856e28620c6c01d0319286615e883a92ab127455849278a4e147c262491b8756286243fc91b124e21fc17e895495ff130c57ec5270a092bee1ee84c294a7294c1ad4af9883a171a57bc1770bf9031604b80c495eb253c49082fb12bd244608783148fc324a43f0828d1221143605c850c95e711c41794af1880a171a577c39708212bb627a84e90a692bae1038ae9876e129c5424ae7876e126c5424ae587da0fbc29a4ae381e61992448c5450991223e445889705fa214a350c52d0a4613221c3c6a1070e22441bf888e95c311f423f837a95bf226c256889e8f571eac4b04add907e0bec4234adb876e126c1424ad994de131a56bc4fb15592b56130802b04bd116e087831789360c5a183c4910206106c05482c108b60c1a08cc4a702312b4e1928474930b07144c242ef807e260c2a882ef14d92b4604b861e959f0b143b649858e3e2614390432b87f20cac15a4acd858a014a565c08f07fa06fa564ca9305f12b1e04482c905612b161b8857e87ab0cac1ea4ac38e320b141328003000a1cac1404ac188d2268a534c177021a085c53444b3893a12ca55fc37106f212223bac39514f51c263848a710ee9289e016861286a70d4c5134abd88de07aa33ac311050917663768674836f009c0db45c982ce05c4097430386b60c0c2e485d895770dbc1bb84888beb17d426647fd81722a4c3fe4ab9893a132242cc32705e508f611e8858956f0f441ec837a956b234447082fd10b92ace1ba837107c52ac61ee854b043213224a9c0710265193e106864e924b009c3be48ed90fa249417e89528587107c161482b80ee1542375c0370dd5187604189b286cf033c307436589f613f441541b580c623b447082fb05fe2344500885c831b01dc1b3836506c606340da4367830618742c0836712fa06d250ec3830e9e28741e3461d8c3a060a2bdc0a70af52a9624d831281ff0cec07f414982922a92557c08905652ab61cb840c9553052c50489e915512aae0a58aa989ba08d2553c39d04bd2a960a2800e954705ac19c4a098296282226bc4d709b20dea39bc0050e6d) (ReplayFast.packedGroup 6 0x6641088190f8220441c08019007a0ea41e2427f88aa2a8422c81d904fe20c4124835086c7025c3124351936e025c31b427f84fe0b7c344427f95420d144b6427d85560cfa114c9ad0a0907762528a028297021c358407f88b201fc0ee814b050e298c16d8696829701fc5be81dd05be052a103c5850f8a0af43f041ef84fa09fc1ba871483bb24545be414b92aa19a2088c7d7040e234203fc1ef02960f7c03f854b03ba2ac424e8111098608a41a8414b87be01fc263807f07be052c0d889cf000610844e7800307b507be03f81ef093a152c0ee83df07d507be22a858f02960f7c03f81ef06c611fc0c4800300fe0f7c1ed84218eae19a20f7c07f07be131c03f83df0296163c2558433073e062400388df0842092c11f81ee884301fc22584208eaf0c142c8870b89322d72210c54b0e15052e1ef807f0842052a114c2290896293a210c49d03ba152c1f5c4c3156204441a883eb08d62a3c0d843eb88420bc20a5c07f0296231c53883eb04910cf6164817282970f7c03f858f029611543ab414b88aa163c0ec881703ae028440f823f02960cf23abc363099624fa385ca91151d163e1ef81b088431084211887286c72c8c33741ef808e1c2c3bf877b0eae00f41b183a903de163a34fc69f0ca1117e22f86148cfb17cc33e80c28d2f152c18289cd0b22126c53046698d2e191a1edc3db060a12645ac45f187ea17c21efc3dd00fd0b963e983010ff10a2e5958804840f0a2c46c409f91e2217a042c7d50f8101fe22a88ef035202142c8807f16fa0f7c32c8207058a245a042cb7d07be1aba03fc07f11de00bc0d483df03b2164404f8009010a213c4e240858cb22df203fc8ef005e2df41ef81d90cd2213c22582e5013e0024042807f05a62716141836f13892df622a88c7927e231c477c45903610f7e22a83de903f234c40f82bd11dd2dee26a824496eb075c56543df922a0f7c49f490d93a60da45a148f9921a23e21efc3df036200bc0ec8b75013e00245bb89c506de2d625bcc0c1146219f25bbc84f0cb12dd61ef81b1118f00bc0ec809f010a23444da88ea902f231c0178816918f231c04e88168bdf23a43eb828f11a10f162f783c496e7099c0038ac896e32a4c17948fd91fa23da203c40703052dbe05d898696db13ec2094b6b85c202825b3c053040d20f641e8b6696d300d43be4b6787ee0a7a5b2c8390a69043e087829e942300d450847b38f660b4a0b8c16702e204d22fdc1650bf52d8e1d88b30940328040994539885e143405c85388edb1dc41bd4207909e09f43b683b7040d2d8610a88fb03a52d7e565891696b710bc5ad4b5d89360a0a4a0c2b712812d6e05c81d29127224c14f4b59853e0b5c14243f78a6a296c254422d87ee0fec4c840a3845a0532041c08301452d5e05a829e96ab0e5c479848696a707344bb4b51897612d425f8a91093d2d3e07381e8913f10b40e94897912e214c17f889e8673052419c45258a5e149426047d9801e039e07387d89017202c2094ab98a9a152424248658a9a2ae2401c80710fd2006400880305760af4432440f872e2b94271840e93470fd415747858f0a0de44d14b4d91be11ac47ac0eb01ce23d40f24b4b87ea0ad2201cad709f6100a596c54509851d8e3b1892886832b841a04b27891226862498a9087eb0fd4593426b84d62682590cabf15592c7e1098692960b139c18c496989ca0c623b1c76312d11cae162872b0f29297e2a684c09343268429a4a079082054443c493585ee21fa195c32b05a50c66293851f0981070e17182d300f22aac0e1411386320c4c0898ac08513256c49082891269202e1cb84ef15ca104200dc9bd0036202a059c165016524b62178b0484f30f3c13c44d9884e1362451c111140d19d614d88a280a3014433a491d864a0dc415a800d06e60be21dac18b07691b36331820d0d99226658f8ae114bd225659081728fb303ac0b947d58faa0af43ec47ed90160aec44a47cf92b6226449a809b0fe51f1e3f687c7056e1f3a3f6c2bd05721fb2386c92d165a24743864b4981d22b225a3c49b1121245648a8692968b193410986bc86a70d4c29a424384861a525a1c08d05612d065488a34929b167c32646c18a521422355c53d0a6e1b02237c9e50d550ed602383b488a7167c3474449849a127422487491512139c23f89ef165d0116006808d008910264f4887e87d7102c2048453089e199c4a684e307d5050e11b814308de08ca240c39709012c860a48aa292e300340a74045808a2c82240ca910901128e25183bc91eb092c0b948cb95c21412016c02d0ef9043e028810f050907de1ba8284823707dc08d48c592e2003c4c381308f4323143d047bb849608b43dd48c5857623d240bc8cb102e0af44624b3f8232014c3b946e9821e12a2337c5470a0919a6374866f041e19a2417c409081626b44174b3d8936046a374c20d04261ba259dc4a504112ce61c8841093a30e4c27389d0966f02141ff4b358a5a148c26247bb82e6039c23744dd89ba1eea483c009120d2cce54982f69663013414148399522121c1b784a889f30ed402544ed89da13e2417c4a50a691f1641787c5051e20e2597c545149d20be4178835051a1f0a138c55904e12cb6386830112590d4e1a984a306f52cae180884693bb27743e5489385ae02d2439cae10791118e256846290db)) (q (ReplayFast.packedGroup 6 0x5d40ea8135021a115c09985fb03b21df4002804b00c20424344827d0826276438388fc84fb1f943d0854d07a20f6411481c38f6e1a42030c04b05ba1f1c2fd817502661df400281d904921d9c2a482b106c20a4c48b404b8f8e17ec0ba81330efa00140f1802d03aa04d4086845700c2076417185dd009604241888b350386200a025c1d90492091426a804b07a20f6459a8a8b05a609f444c404b8ed2012a0f1c02d0f8e0b841f08175026a0434188410983c601a423983791301012e5af8afa805b1f1c0ba8135021a042422b81330bf62da43be8757005a00140d881d500960dbc1ba8377077206fc0f38afb046220bc18882dd0e0e0acc47f482f898e2244244482b8a9225e2410ca5b050520661d182288f8f114c170821d03b2075410582cc88a7082c229427f8f8e09fa23dc47b0d29205e12189f30e0d20561ce8262900708c43f1c70713ca1a3a118cafb046106de46981b710bd1f761cd821488e3140c5bd850a83a313dc27587e703a211c23e1c36f160d17761c882e30bba23ec16947c183462462367c39d133d19b633686ce8f431bb4166476980d20dcc5108768865b0cb45a141f7801207da3cfc7a10f3d1a164248967057a24a2207c5270a3e103a161c6890d161a3434282c30ced022e126860f01ce022a3b4c37706e60f8c3e0463396c6177e18e81b081470e342ef408b8116028a21ec399082223ec0d189bb07e2000c52844218826068c21042cd8d221a2433b8693083a0f0421e427f8fc61f7415d87c284e31dcc13841598356056210bc4c306f9056622a81ad14ce05641cb846509de138c10b84b708fa09fc14f421782b211545aa4159835a1ce40ac8217059a0b5418c874915122bd424d84c2859b085c22a81590e7206b414f83190e922a2457a849b05e6220416282e8842f1ce40ac8545043a115453381ad042e233452f833b01f2126c319421788aa23cc39c815903b6087453381ad0ed20ba424d82cd01f205ec40141598e72115453381ad0e52205410b89e301da23cc27b84eb02b1205622a87390e52204e07c86178c2e248213fcae504fd1f5616f84128ed32bb421782e88c43029c05586208e53140407646f98e521f12317c34706960d3437c462b876a066206ec0dd1051050631586350c5e050431847379216240c17f8862819b113c06640dd902a204c41f80dd1075024e1f084c680b31cdc5b780f68003024c02c80008b9309342e4472b931a2432251c2970e5510ae21584a28e2b02e449646e98a4220e22e4c547105d141e27989d0891b151446543118dda114a03fcb5300fd092e0ce81b596b6076a0b8cb530a69051e0a3800e821f0c440b9407f80fe14d2076c24b00e203b40d188f3082606d42a489e314d21444274810f08020b54105869115ba1a2a087c10f0f1205c43b48a3c836b092c0da821701da04ac03881a311e6104c0ed81ad049e144414f82e9059a10bc13a880709522bb457a41b5849601c434980ed11e6104c0da806908ae17ec4ec87070d961da42ee87d4836b092c03880ed091a17ec0da424b81f203b607680710b921f4450289c9034623cc209824b0732104447d83f10d2e152438a86e915c9092e43f8a410ab207964ec8706836b076c0c881b107222d820acc29f05d20b2c13a83f6824326c40ac8a5281d7079c0f280eb13a503b6479841301da0e6413380070ff617fc17c81210cb2087c0da412191e603b41cc8267000e104c05087fb0bfe0be42a486930822093457284a70a0e082c090824a8a0f24540da423d8322076a076c8f308261fec2ff85070cb2087c11e855905f203b44ec87070bdd141e2ff8507102d17fe2a4833b0bfd205e40c887f05e6067408c45078a92205c386850709a611d240bc33b102d20664d482f3122a08f240bc47510fd048604b81208ff71a4c3218b030d1d1f860c8884e89b7136c34947d585d20a5416947c593ee06623e0c1990361080610182010f4b14845094783853e0b54142410f82ee0b54087477f8d961a4a087c10f02691dee14d8a008eaf00cc3be44db8426194a0f1c0e703c5092e402884705fe20fa0a1c3ef0496136c0a1824d03e62b923a3c3cb0b551a5e34b82ea8e2b05dc09746b190f2257c17f894e8d2f0a4458e466f928a23da31bc0070ff518ce5b8887e894b05941b041e1894a078445289d88c5b0bcc43f461790f20c044af45ef81f229022c9c9a1090d0b36166829e8b1f0b545ab4041808220aa238c4710a6916160738abc86fb21841be44a384f6128a261c2f305ee25c4440433d8e9a0cf2250c1ad053d048630b81210c6511c61da8430875f0ebc5764421935a141a1fdc4d315e508ce1b48475046608c4238885087d70e5c55c83610e1e13ec3a343df85e6124c5b843dd87e22a8a1edc8f503cd0d461f882c9112909fe52d837a845f0d5c2c9860080ff0fec11787a51579006600c807f04fe0d4456c813286a306c413fc3dd0033115413f845903b20064550807f06a2043411d8831026a05dc1c0427f88b206c413f807f06a2280c293866f14de04ca1a8c45906a2006455081d910620f1604b862c86a311642f7801988b206c403f8019078a09144518350878b115422c827f00fe00645018527094219bc51781b080331bb400c438193ca0d8a1a8c78302650066550845900fe04740ec843300322b4416f859f06c5) (ReplayFast.packedGroup 6 0x2d02309c03903d9184601c841082971c240a545cf91ee0af448445af88961f322d1cadf110d0e861f88ad685c71dc4264410b821621fa0f6c3f103d9093e1928a1f049d09fe40d827f023e2002153c37b135a2b942844267818e2b0c49b40d9923a099c00280070f09031e4a182bb1086250c15b892300621c2406c80c710f503661718a7d12c600c44a180210b5e16044c182ff12a2099c5078a2b132e0dc414382910fea24dc01f80d90aa201f415388bd0b46262c45a40d981ae036417b88c30ee6079a171c94305760adc171871110690b8e4a182e30742226a171c2bb0f7e1d0c40740f788960baa063c2e301ee038406385ce8a5f14b4297460d8e122c3a28bc5490a2d011e29680468c1707642ee414387da050a297c52f0dd1020638480808bab0e4c5a8451789a627f2160c0a9027a0a8c0a985710b76174416085170ba9052e0a581be8bdf087426345dd807208522afca37036114965b6872889d70fb421844dd939a1a841ff44c3805e184a025c1af009511d60d58b0c88bb0e6453d43e392661fbc1468950875f0aec4384203872224bc1f183af08b9015602a8692816b02d4101420f8d26083c369444d86f607760cb81dc881309c44f44407835e04ca1eec02d03b50f6e4b78b10878f076c1dcc1cb03610e0e00c83518e8606c2087c10f0a690cde1f88b1a84e709cc04787d8809f013c597433587de26aa0dcc16502de04c2058c00d000a06e40584307878e120c38f8a6d060e0a92187c3830e9e0a34584430b87060a3401f83b885e7127459642e3805a0282145c02d0b9d09de0d281a703361d0c00c424f969600345644247858a0a7a11cc94112b908c60038260845315141e883d90451088e23e8ab6842f148457e41f989e21394548876c83a3138431641cf8712101a0dec7c3073e2c620b3c19303b5053e0ed8149839e06c20a3c503009e022a084c1db0336227a073c55f05cd037e22687c0818f037c063408b9646140a027c4d1099e2ada023c16f0f6500e602783990072011c0ac80a108aa0e5c1c8808b08260bac17381770a921d9c1aa887f025a039c41880ff812e186a073cad10445022e07c84550072011c0ce804f073205641cb839106e6104c17582e70a9210bc04585ff08122d6c03c850d10fe17bc1aa82f3061a1c1c0b082e28117115401c8047073205641cb80f9035602841c8829312421d8c3f9828b051e2b42023c03908aa076c023803908aa0b9c04580e7072e0e4426389b881cf039c22a84130a9202e4217808b049e011c01c839b07220dbc0c887e114aa06c43ce8637150a18340a3833b16662522045c24f01ce011c1cb8391098e00e422a817708260b9c2a48767085e02e41b080ff0116042207fc177161a24943c440e788aa011c01c82ea808f011c3ea83970722131c01c84550e520b5405080e707320dc415788d681cf011c3ea8549072e0e44263803908aa1ca41b0816702c203b416a839b06e20dbc07f86d1029e00240738297050a06c418581d081cf011c3ea8549072e0e44263803908aa1ca41b0816102ce058c076839906e60a7c16a87d50da2053c006898d01fe13ac2618773148e14b411c4047872e0e44263803908aa0e641cd8373009e093c39c872905d203b427584f701ce0a7c0a3807100ce01b40bd8046828f143403c819f16b5039e174824f0bba09dc13a860b0361015638386ca809f00e4471404789d60dcc0a48335066e0b241638351100e0c3c3f34039872e0b0c0278455082613a4149802d07320e6c1cb839106e60dc406980cf019203540ea80f90362062c02384c700721a4c36587070f1e0f6c07381f9032a051a027c397058600b412380d501920e5c1c8837306e2131c0ea804f048a2d3c0de88170efd013e1cd839101a606c406780d503aa0e6401680f90072091c064845506e60dbc23a8acb08261354292871904620f6c027827100aa0d4410b4231846213741ee452585b227dc4f387c5014a1cac25387e688eb033c1cc88d6849b131c23a4247872e0e441268525048d182e0c8883c8abf14e40ed4475922a018a204c87f081215642f4855f08e9120627d84808bbf15644a48a4c8bbb0a5c1754321827a0c822e9c44d1671170e5278b3c8117064452a808b12ad155e07c885c818318442d585690b861ee4060422b87e22bba055c41d0c1602ac2e94171845605c22aac02d03b2193c34e434f87260d3a257c5230d8111ce53285de88df04542c9446d826605dc50840e981d22b021f5c53503e62a521dcc0170aad02ee02180ba83cb0794458893682a7025c0a941f58a6a07d458b43b3940e2412161c1ad05850eae1d98a4286ef02f43e742cd85ba0b843fe42c383aa0b0c10c82cd063300b43fd42cd85c2082c0ec82cc85870754229802d043e153416e82e1153e0b0a188c49b0e910b8e11a8527063212ba13ec03f0aa907961d383ab1169063e1d4818e83c70c2c1db846d095105d629185290a09042647981a31651012e0d68132805b1c2406980cf0f8e04cc0168a8702ea26bc22b81a900960a54319404b805a012c1c981750f8e04d4086813312de078c0ea84570bf607643be80050212079416e8ab907d626842c98ab7096a0fd448b41e584fa0794121427d91fa11ba084c39303b209242798afb0a0e139c3b8897716a1018626a85490a09012e0f1802d0f8e)))) (q (q (q (ReplayFast.packedGroup 6 0xa0427e85b10076014c3808487073e17dc11280a10b5e1f440e285bd100a215c42a818d10a509b60d881d70c55096e003859484ab0f8451a424184960ba20bec42d13de076a018c0310af5057e018815e82b713cc273849282ab1a34316415189ca124a0a3c545028d043e1c986e906f503c622181a3081e1a3448c40318e2205f4078803105fa1cc2018c03102a21e8c087835f0f3603a61928ac701d105460be82a90e49043e1a38349021e05f40a8825b0ded05461a48347021e0d3437e872505b20e12087c031021e03c4392834509fe1cc40a88776821f055439281d9021d05560aa802d04aa056c01882410b661de4155874084ab03c41a683470ce203cc399415b81e21c940a8873282ab1c94087c34706c503c60be87250062043c07882b9057a09043cc84fb068903c6392834d069203e4016826d01e2025c31d40f1821e03c416f815a81e300c407c817701e211a44ed83010ece1212078c031021e03e413680f102aa0cec18982fa82ab282412a833102aa149c4e54313890a0c0624d832884db09b416d810f02fa1c9415c82bd04821e6419d841284db0b6c07c8177005a043c392803114ba0c0422d89cb0a420d842018462848305f439282b90f25056e0be872500620ae415e879916da1e4a0aac03108ee14641a6815b0a260d2c37d81550ddd044e4f180f8821f043c08985b2830b0c4c3d28314822700c41f88241072e044c23489db14ba0cbc1a989ef11f5044e01883f10482043c0c2811305ae08aa120c39709de1144206411382fa00c40878185058e044c12083f1072e09b4271835284830d2c1a3825b0de906161f8839706fa1052089c03105b608aa087c031021e044c16d858b07421eb2089c10f006205f4392834906960d1c08986ff04b60af415586f505ae16e2089c10f058a0b1c018871302fa1c940898aa50a4212041cc410f81e200c4389810f05f616dc23b834d0a262a9448886990d6a0614324410f85f60f54196853106be0d741208ac7143e043a298c03102fa1c942c382bd0f5a13ec1f885311559090619683d502fa1c941af835d0676013414087d50731055612081548b6f00c438985b713260bee0be8725069a0d2c317825b05f61bc22dbc17d04b600c438982c5063605f4392834906960d1c2db86f30dea0aac16d82bd0b732b5c3d645b7806205f439282d716da0e622d9c17d0e4a0af43da458b8e4a0af40be44638f220aec3d64385812e18fa0bec781006205f41438aa686030d241a580970c790bee1a6834b05c20b5404b863882fb1e0417d83010e861cfc14883850b6e05f43c5438585322a6c3d4430180620e7453f871685f72a9c018426f86be1d5a136c705006106961ea835d092500c60d2872504de25d40188a2b04c21d0c148834d0f521c5c39f826d0f1505f61a6834b02f909be3c0826f06021ec417d86550f350c063d883010e6109be0d2872484db1d143a741a58f4609b40d2826f057a1e0406c82bb0f2109be13782bd0f0109be56a879a84db09bc3d641a584de1eb42d981a50f020a643d441a58b661ec41c2828706961e04148829b0f161c5c13684630b6e1dac2c581a50e9e1cfa2d9c26f07330af43d6426f8e221c94309826f07e214c4308426f84de1e04154c2b90f2109be1cc861304de07b43c8426f85320a44143878b073229fc1a6834b055209b4137803f0e390aa62d985b905521f243a846138e22275c309878105721c92221c44311f5184e30987908f9311542ee4531869a0d1c16f82d70d6508e611c89208653272c52281770a9a0ca457b4425910a0af444442f58fd21fc415d87c8859f1ca43db82cf05ce1094298890f05e9080e227820283eb124c2698784832f0a8c4384195832e06544d681f4877b28a41de82a68e4f076c21687268e1327843ce424f8e12093a171c70905c50a9e38482a6821f1c2408740458e120112101c70904051f1e3848b12837b1c240de41f98e1207e2240c709090105c638481708f8b1c245b943eb8e120faa3e0c709104103a638480e888df1c2423741f58e1207d22c9c7090b251ee63848b648eaf1c243ab43df8e120f7a02cc70900b101fe384807e8b0b1c242c2433d8e120cf23dbc70916e117c638485f087ef1c241fb47b38e122cca2eac7090ba908b6384822c8f431c245a5440f8e12103a3c7c709100d09ae384826a87eb1c241fa47858e12268a3bfc70913411df6384880a8ee31c245a443538e120d4a3b6c709118913b638484ec8a0f1c2428347698e122cc2140c709050113e638484f8897b1c2425e43298e120ca2232c70908c90136384804c8ec71c2452d40f58e1203d23b0c70915c91d7e3848ac88eb71c2449247298e1221da38cc7090ec11ba63848a908da71c2453046cb8e121d7a354c7090ef91a9e38489988d3b1c243b840ad8e1202b22c6c7090b1912e638484b8897f1c2425f468d8e12264229ac709130d124e384853482e71c240b942f785ee1c242498a9282bb1a4c34486910d16057434644898d4e1d6c354444d843a224220dc0eb13e5086e34e87090836086c24e86c1165a11fc102846b0b1a113220dc205083611ac24483930966086c24e802d060a08f2360c1a109651a76259802d0479106e24e84b3043600b44ea823c8183106c05480c11449193e1b48a1b047d18ce3848b2683df0b140f7462d8e12) (ReplayFast.packedGroup 6 0x191410686790d3210ec34d403d8d9a1824366866908722be433c8641024619fa018c5bd0aad005e07c85bd122a2172000c0010fae067c00b8063000229fc3eb401780021f5c069801711d6234449e80010fae034c468801711d6009404e89b4802f239c009c7c908aa01540da82e680031c4400088e9103a018c00981ed11b6117415c88d0802700044748775127d000601880630002181c46880131152066c443803d11d61d3c1e982b711b22b3446d400180ba015c00988a90336221c00b8031007a23ac031881d057a234413182bb10ba04cc47388db0c8e036456688e111b2036c000809a80bb00c401e88eb00c60a3c18488d111b6181c06840318062236c1df806f050e00f4475837f002622a40cd8883110e22e400b83e90e9e16042c48583130615842f6805d11b200fc1d3809b143a0c2c187871f14da0c1c03d85e3086e10d40548491020611840af405d9586028449f4031807a23ac1df806f00ae004c454819b00ba236414f80d1007e221c00b803d11d60f9c048898f11721d3c03e809b0b0225f44c1855100f604dc5368105006101764758291056e234201ec03d08aa053c4eb403d80c623440f688db05721c4440e4013877e015c0c581b1002601d44758455007a23440a786ea807b004c03a88eb14e60ae440e401391b6018c00981ed11d5004e46d818b077e015c009881d098606c2009c013017e017a009c01311b60c2401e82ef00ba063c2ae405f80260dfc01e88db0612041c0c7855d0bd6017c15e88d11586236408082bf090622e421a801306fe0ea401e807707d214741b681810b2e156c09f884a831f236c1d489730e420714396818e820f02442008107127d063e56588b8820f236c1bf803d1586236408384350e3616d42f5841f0e05041e46d8ac311b2041c2c08300820f0dac009803d130625cc38f8a6d031e1c844bf810700f6156a184c28d051e236456188d085df004c46d803d00ba0af42ae88d1130625cc561872111b21c7c4bf8a2300ee16fc2e682ee80eb0aec40e82b700ea2342177c03f130625cc1778a6d0bf2063a15fc98d15960afc4c2407580c61efa037c0cf103a07640c2893f11d201bc3eb8013050e02f414888d9007e017403a858306031d3c3a1888685f70e2446a41a585aa0692149c3751589090616181b083c7104417483f10a19061601c841107e2053c02a80cf11ad053e3a185dd0286053c120814f16360fbc479885b00720b0c25e8486829f25ec2098055029e00b40c28511076506160a184fd01261fea0a7c2990cea216c19b8143029e1a5a02ac18516da0b0c0c2802d01f206141498b6d00aa182c0a1833f06d21c1c52040558126182c0a1833f06d20a6402a418582860ba45b683010072104422183f10126056434b81678172076a0a1c2df02860b840c281db033e0c4c0b341858356050a0b3c2df00721f545b085490949050e1708309007211542ee87d5088607b40d188f3082215243b0814309fa14041b081db02c20594368872714aa131c2548167052206120b3c4c7053e078c57a41438faa1524170803908aa10443b088f303da2dac1848143062610841b0816702ca0bea0b3c9e305aa06c411e8167076627ec14f8adb0cb223720c2c7c503090c4e170830906022db4263414385c200e43ea845503da110c2ee8159034626b42a4841102860fac479872702d6059436883610f8a1c3c28888170e6d0c26227839106120b8410a8b3906260d840b2831583b60684214431385c2113c1f083008613113c2a484128603149420940c3814e030c3028a2283bb0dbc1ba81dc850b2b541f142138d6a084c32440b593520a141db80b485db040c17642fb87361f7408442d189ca13c424942cb8b82195a154c4590705048e081820d092a28942d3856d0b9a0c24091426595561024504425b81e6197212ac78f10fd089e291852d0ec22ce2112c225019e076421382c7167229e448b422583aa076408a825f019e0eb40ec84eb014a245a0fec52709361f020fdca6b098d010e02182d283cf001400487c700e5063624984d70f4105760bb860e8297161c26c833e81d7159c29d40d588fe11f42168b2e80ff033c03f846b0e7600b403f81d501d6087c0f88a3b01aa052a075c02d01d6002c0ae8371031a0b7450d82af0b7a03e4400418d801600b43f1894702fb03e41d9415d933e01fe005846b096e151410c807e81d7002c23586cf0a8a12dc0ae807f83ce03ac006807e82bb0864367400b89fa002c38884ff12d9002e005846b073a057412d81e682bb11ac243849d04320954417400b89fe002c01680f9007716f443c400b807611fc27984e70016293c235817c801700ec23f84ff09ce11ac279896f0f2e079c2ac85df062e001c00587c104ca05742de848910ce06bc45b415d807611fc27f84fd08d6079c003826502b900ee27f84fd08d600ec243839d00a6057601680a112d9014e10f89b8807713fc01d815b03e607f40fd899f07260e741cf81b115d60a24344403b80a600ec22581db085e0572029c0d309e6014c0ec850703aa00b40ec846b044e121c237839d0b221abc03181f101aa1b2a029c03b0596269201dc4ff09e613f4273846b094e264c3b9815b01de17a43b185f705f210fc168803b03b20754218403b894e056c3b989930bd213fc23580ef05f210fc16884e709e6)) (q (ReplayFast.packedGroup 6 0x1dd4016825f154e093203ac0d305c207540568085015601d416686eb03621dcc397819906de097a03ac0ad014a021403a80cf05c2034c0c2896c8157021403a80cf05c2034c05580b70b2207bc48b40b7815a0292055c2cd010a01d4069899b010a034c166807505c2075416e81d906ba0494142408583b20b8404282930ba61dd41df80ad03aa033c16e802d0002245c150869109b6084c2a080aa810b033c05680010a9a1dd40bc82dd005a07642fe80a5010a008448b80d1064a1d9c34880b70d3d03262c889cd0da501d60568075014b28e401e882a80eb045c03a80ad05c200b4334808590ca1274010892a80eb153406480ad03aa033c0bc82dd01a6076405e80fd103e206c042807507aa0cb40f48101014a1cd452784f901c103f6056877501fa131a064c11701920b84056802d0352219433440c98192045c08a835d05c21bac05680cf02f20b74016881b01a20c941378ab4822f02b400082e1005a1aba08ac2e1019e1bac4b640ad85ba0b8416180cf154e02bc0bc80ad122e28ec2428767055d02b616e82e1058604540678117154e0d740578179043212dc48b802d0f0a0fd415989070159045e0bc85fd105612141614115822a0b8416182dd005a087c59f807f0909045616181d502f20b8416e81d90a9a12dc2fe8117092604543bf867303da18ca08bc2c303b215340bc85fd096e06b44b48117064e29d4319411785862aec08b412584620bda068c3d5065a0ac450f8ac702e6002400680d0821f031c41340fd85c22a9a070c81111560af4453409d888e0b1c04e40cd949604a4013812d0f8e0b243b6408181c228ac0168129024a020409680cc81c3009c07e80e10252086c4b7802d024a02044ec8707021e03fc1b2410f805a04a40928081043625bc01380fd01c2276438381079456041a066c243020e2afc0668b20816f1014209896480eb10944044021821e008405b89148043116401083e105ce01d40ed402187c20894010418d81f2063203ac3d1096a12ec0d6842f00e9073654c84be821f06b400040e781e6198a05bc1a908b20e4c07380b7076206b42bf81af0266043c22d85b108e5043e0d68393016e039c1d8857f035e17ec0168469156e08b418a40b7835a101c073810f08b202dc0f08900816f039c08780b70526134434640b7821e1164073802d016e278c175410f835e06b422b80e708b206841a784b3021e14a44b78815049208d411f88fd0d11043e22c834f09761ba424f40e78532043c10683e104060e4c0e680e7133e27641118707020d088e14587bc839b080c0d681cc821f080c0d6810f039b115c070891a821f00b410684f309ce1a741118a77048a07340dd810e84470f841c9899f15f508361f08484840706b44a941fd8a9e27820fcc3cb160107de278848483db1d9c27041e9871e0bea0f0c2230042109c04e41dd879a1a320caca9902b5056607c8ae310b902be22a80ae81df03bc38c40af83c202ba095c12b129502be0ac82eb0e220b0c1cb810302b2161c0ea80af005a104c5b6822b0efa23ec277807f096e087c0ca8119087a235a0acc03902b207a4209854911f6077416e81d50b2507a6161815983d2056410a824b05cd07a64eb81e1829e05620efc9f90565077620784bc838b1c1c26a8242836b15141148afe811f05dc52b4087810e023c16940f1950a115c3b440e788b20e4c07880e708b20f841c584ef0c59055e09e809702ae28cc2b8850f0ba20c8a0acc10302b1063e1c48764831b1f6c4644029805228da0c2c59100ee245a0c0c96d0be208e20aec4570bf605720b3c3210a2a0bb20afc58d09aa0bc4211848c825700b40958127010105461d383a9116504fe2978150826f0e743bd41238dda0002083c5cf105104163d58000820707640c2405584320152080c49905c502c61bc80b081cf110411340e58efe0dea02cc3a500b103462e18492817f1eec2c240458112011205bc39303f1022e2a2808a81630dcc0f040a9812e189a04ec22505cd01f653c8aa7098d01ee0fe84c080ef0b142c3832d07aa0d7c1ae804d050101ce58f8664804715341ec868d1615007e163818c803b049c09581728023007416a82db01a6006c00885b102ce01ca00ec01d01f2006a00ec1ab003601dc07280e10d4e0b245468a81016e007c419801d1119007e011801e80ef006c00880fc80e701cc35380e101f900861e885d4803726f4010801a80eb124c4e685d5098901be15781f70561018e032876c808701240214029805200cc0994013805a1832007c013001e13ec263805f8cb20002009c03d0342004a007c00f0002245427a84e909f62cd4527400f89f6077402f800f0d820bca007c00f00c600f410a81db047a2d6c173400f80c6080c01e837308160e6c11e81db1406255c0d8852d15d201ac032806f001e077c073406f801a02c40f4406383ba00f428084fb00aa03b402fc4450b9101561f082f2807b015400084f509d213ec02f8b350aee293c0ea803c80bf015401681d90002140427a84fb00c61d8402f85ff05ba275c32c80f903aa129c1ef887e80bf018c1f881d900aa2acc27a876107da0dd4000805f094e28641418a85063a000c2af40638072283202fc1d500bd01560ec805480bf00b40ec84010bb219ac57c82ca80bb03e412d885c807b00b42aa850109f6100401e85ff05ba) (ReplayFast.packedGroup 6 0x1b7409e80970aea054a090c47f08fa00a43ac842d01e60cec01889ef0242139427f82c1015a158c2b285990ae626fc0a981b3027204ec11b86d682431b8416086e6817f11f423f802913de1a4423f847d00521d6421684ff01e602fc29f8097024102fe36f86c90d4602fc2b180ac817f16642dd85cb0ba226fc3a981b304d20da4119841b0dca0c6c0b386e280631b1c16086c4805311fc27285450926199c1f2849b097a293c27d84ff08fa137c014870708360ff40dd8aa9149200c403a8123026606e44768235034e187405f888f003605dc0e781010cee1684347403189ca151452784bd0062208c321410981e60422014c0f909ca12f42a28a4f005213fc09182350e0d048e0b0816902d604c43ad845682170a1c3e0866e821327d432d40e388fe073206fc00f122d02e611d864e8053038c1ed401f803e09aa011c10b0c2d003e01c802901da11540a181a1022e06bc06f80af124e2cd401183f3085205942fd85fd001e2a0a014c02908aa045a014c7c9012611540148b5b015500a60cf80ed015e131c01481b10322048a051c45715f500a605787430052028c05c839b08aa08544798108814702bc04980ed098e055c2c886af0145055e0578b6700bd03b623284fb01da044c01c40ed88ca13f427d87110765028e05780008127050c01cc4550826028c22a80af00861f2401c809301da13dc22a804303460cd422188f3019e045c0be80b914aa09d41fb40a388aa010c22a822b16da1c4405188d681b71b6c0ab80da809b1e0c026829e830712bc1de40a9818e2582016c02d015103fe01680fe82fb00b40f1417b805a29da0bcc02d059d057e016823c821300b4084414f805a092a0a5c02d0c4101660168058828300b40a040ed805a03b209bc02d15a104a60168380824b00b458a4117805a076a08ac02d02f5040e0168628820300b430d40fd805a189207bc02d0c2903ae016862681c300b430c40db805a187a06ac02d0c61034e0168622819f00b417440cd805a18d2064c243038a142203ec54d00d601f406440bb93f604ca059c11d031902ae01682e6814300b41e3409f89a211fc57082790eba10ac2c3408d85a207d42eb40878a8e0b5c0fa406588aa08ec0af8532807f03e401f4043805a0baa020c0210361004603586bd0a7a076402b8011168a0b5c069402793fe17ca008c01103b2075c035805700022d1426d89df01d6033a008c4591456004403581d901ee161c1828ae7004e021c02180410a1a0b4c0df80b30295010e550845516ea175a013c9cd0a9604042638859002201ac55081d901ee161c22a802712da0c14573806b03b203dc2c3801103720b4c020c33f064a27342a58101098e0cfc26c8ae10689009e0138a2d0082010c2eb83ff06720d02020c065019900460358aa10b0e07642558637034e067c008830512aa131c573808d000201041d28a4a80831154334891712da2b04020408d88aa2a840eb8b5e80ef027c23c81b680d728ac035404191162a5c22a83870866060c2c085830bda010415e81e507862582035c06b03b2028422a891680d7076416f80a108aa11640d38387033e075c16d854f08660a844c6807700d612ac263808d03ce1e7400d817703fa03a405d8a97111627042c085830bda01040f288b707860bf44a840418156244c457891f1176010443540bb8c3e1a9406a867a811b25540ec854f05be01dc16d80a1000202ec031866908be025c54b406b83b2153c16f807705b60a8405081d7034e11640008689152e023405d806309b6084c06a89de80c701ac0bb8062811b0224046879d02ee183c1e2407780ee1c2425140d5818615f40bf40d38c4a0f5c35940cf8c4e1af41998682817b07dc05bca3b037902b604b8a3081570f0c1d383a9115902960eb87ae814711540a7404181b6010203fc38d031d01d610e807f07c201d203fc075026e131a03ac075098e20541ce89f1026501d61ca826302660a740fd405590de24ec17f8932809f0b943ef403f84b6218a01ec1f1169900b6055803f014600f403a802d0416029405689e50d9a0154179807f009d02b611d81c5164900fe01f80ab8b3e01d4347403f80ea1a3c01680750146029401e803f01a6082c07c854513ca08ec38381c50c8614244a38823149e03544b5873d04fd029603a8318814701d40ec86910d1e1a54578841d03aa19da039c28700ee164201eca390146033c0578073005a00f426384fd02f9028e51c80af007a008401f802d102501ce0ea80af00ea00b4000840103b201cc5a28af909b5026e0f785d6810b228440682bd111901fe11283c8807f1dd403f8743014a00fc16185a2807f021403f877501a60a4414380bd01361fd44b18937007e028a04dc07f01a6029404d80ab0ff1026e042829100fe029405e809b127602ae25680aa814b021403f877505b21d0c05280ab85860002052c07501a6082c263824103aa062c34186bd045e1ad203fc0a5010a0a4416c810300ea02ac11d807f0a8a071438385090e56099419f407f805a01d44fd80cf014a02ac11d825903b20ecc19f86910a82245411d802d00ea11dc000894d00fe03cc1818aab0d4502ae05580a513f602b427f80f310c502b63a1808505221dd40698376815701d44f280aa814b092405240ab805a1932052c0cf13f601d41a283b2810b021455382c2810b))) (q (q (ReplayFast.packedGroup 6 0x1c44421809700ca0a1c035826701ee026404a87f5000209f408f80d701f621ea037c45908aa2582032c06b05521c4400c845908aa210c16b818b012e254c4fd85ef005a041415d81d701c205fc06a40198e22115422c810f0d0a01ac00c8459053e0194052406b88b21154037829b00d501be51f871108b211543ff406b8ffe032c0544069853e0112032c2c510d2264c14a89f715a602d2031c0ab00d6161a01dc013025604b4049891705320a4401d87eb0f960aec3fb403b815204ac48b811d00c620dc01d884480c702a448b806312721d0c185889c80c70aec498803b8e860c2c3f640138076018c01d8127144e1a240098a0b00ca02bc0bb806f00d225b2037caf700e6027425c406980e60a4c027406582ee147c1fc804f13c1018e505812b015e245a027c74d067a2abc0b9403f835a164201dc68900261e2401d8a0b00320c7401f40498036131a01dc177002617ec05587890092153401d804f0ece006c2638b3505a601e438a817b098d013e0bb80130f1201242a6803b00ea17ec29a800f0f7a013c2c881370d5a2112027c0490a9a013c1bc837300422c2a027c1770026012457b83430f12153401d80ab13b6136455b4049941605dc00985fb0a6a05743c480490a921d9c3de86a9000a037c3d0886d056901260bb8013026a003c0ae87890d1201245678711122d012600781110fca19b4202820e807f11642c84013807e1a9c096806b0026282c05582c901bd00fe0968122807703c41d883b70991007e002801e806f009408140338202082c2cf868f04160b7c34880c105aa1a2a017c287003615140178a3f14f2098456a8311119a000c00387b300f60f8a017c033006e1c4401781ab012e20c2019c033005e0a1c00d803b147e29e413087110e92000c385809713b900ee14380f9015e006c28b85450c2e21fc388835f02f2126c1278916806f0a1c22c80428067087401740318036051a017c02f0062006c2a284c5092e131c00789270a062cd42bb828701f2116453c801b0a8a21fc49a816d0f6e051436880428063015c00d8545098a125c24e84c708b2003c59a828700620092017c01b001e151401784c5092e12742638459166a0a1c01281af006304cc2fd85b100d21c2c02180ab05a6145c03c80a2805f006c26380f9050e06bc53c804e8053006c2a28503079e022a012c01b004a02bc10b82290e91009600d800f0369006e010801b005211f423f854500622bdc012852709ce138c26989cd005e06041488036805f139c12f81c5136e00fa012c0ed00521514284802f004a006c0198595000a00ec0b88117096e0ee201dc0290a8a00ec28440418e8e265201dc029006215141b0816100162bea019c029006200cc017801b0a8a1c44012847d08fe0a7c01d842d0756175a01dc493097a126c2c78040806700a42a28509005e009400d847f0156097c54c8195097a199c05083ff058a0112018c025019e2a64018801b005200cc25e8133007500de0ce8182806700c400d846709aa00c401488790212039a018c0f90062149c2264031805e006c07c821d008200a457b80390b621514284800b040a18ac1dc80a2805f11fc0c48029006e00bc01884fd12d900c6017803300520eca012c47d08fe27bc0ee801b0a8a00943a18595000600c45828449097a09b2018c47f004a097c23e89ef03ba0a4422a80290a8a14240c1819d1399009623e847f13de2a8422a8029009228a401280870bad00960148455009228a45508025005211542a280490a1200c423e847f13de0774550801b0b22027c04d404988fa11fc4f781dd00362c140ad8449097a126c00c80a5112601162c88688806311f423f89ef03ba2a8422a80290a8a0b7c16d8031160a056c25e849b00fa1a22018ca290119009603288f88037006c0d58048803700840d5800f08fa11fc4178667139a006c01289b301062cda00dca81034e067c0228031052e01c407c801b050e00a400784ab0d0a02140a88722806311fc23e882f093a2d1c4e680290062010c57b80f90ade01dc1448668808b00a4007847d08fe20bc514823b154201ac0948840805311f423f854509fe13ec2728029008a2a844f781dd149e12f408380b304ee09b42d881330c85011623e847f008a10b408b404980421a82022c02909ca13fc25e8045009202ec07c85bd10c50126272868d0a8a293c23f84fb009212f424984990936199c02280630df2064c4f381cb09b9018e27d804909ca12f434685450926126c022802909fe01043a184cb053e1e7c12380cf067601ba022c47f09ca151424986670936293c024802909fe28ac27d807100c628ac06787110f3e0cec1af80450561018e16a833f0e220aac3cf40498052139427f847d08fe151455380ab1532124c25e868d0936199c024803f017e00c404081b900860b4c1568062817f12f43468aa70926126c024803f0cce119c2fd85b113b61f0426c82d30542036a024c10b0cde01244db40318a8a1d8c3ca8ae701c500a6018847d08fe00a44f78759117e02aa018c47d08fe00a44f7842d0eb21064255803101ee1994329865f014e02fc331853f091e08843aa85c70ede0dfc2f340bf81ee0cec33080ad0c0a1332018c0f908fa11fc01489ef0eb203cc01880cf01aa0cec4678197019900c6079847d08fe00a42168759017e0cec01880a70242) (ReplayFast.packedGroup 6 0x40d580728023000400780090e2215e400c8ad501b221d2004c009001b0124005c005002d0026006800b05aa0014000833b06be1c4406f802f034a0cb41588009094e087a006c001001a1c4411d829100160b54002833b06be087c3b98011005e0694196800905610046008820b03f10046007812500310036002800f0052003c38885bd0031002e00080250e220cec2a4823b06be0b5400280d1001e00640348041024900160068475000200345158005001613fc19d85490f6e21fa006c0010676001400584ed06be04bc0068021008e01e402d8132801b0014000835f14ae0cec11d82d5001a01d4099820b0d2614f412985ab0b4a004406680d301aa0a8c18f40118e8e094a006c00106be04bc002800b09da0b5402884a10265002e0058001005e0032005c067085e008451580330265001608e8001001e0cec1af80250016007c5158133140a295c09789c90e52004414382910052005451d8a7d0b2a00f400289d9038203fc06e401580020d7c19d87290eea1d0c515800f112e0154388807f002900462a48021154e10bc0088504803f002c012800106760d7c2a48023004210bc1aa801f14ae04bc086813f10fd007e005800106be0cec2a4802300420d5443f8021085e007c16880470d0d008e012802300e2009a011c001001e0cec2a482170a0a133c43f802303a20c34523808e8053000400f802f042e0692013c00113920d7c52b87c300960132005c001001e15240138505099e002c3a1835f034e281452b8254804f002c3a180250a9228ec3e1802d0b5e013c16a81a7026600fc344400b804a15240058027154e28ec3e1839d05aa01b2013c00106be002c5158a570676281439489c9001e152410b850502ea0184008828705aa06941488055001e1dd444b807f0e6e28ac099820b023a005404880530a82050452c80a7006d005644b8015030e16242b082a505ea1fe417f87d2802300041af802104be09841b780050ed20caa005c04b0002003c2a4800b1032007c006c71101bd002e012800f0f86085c00589eb148a09ec010400b801e152401287c300461412000c00f0002142c2a48509099e28a401287c3054e0e74064871111f100060078001033a002c00d806e8017000401487110a92278416a8113043e0d840b1800b13da140c3a5820909aa03bc358400b8bee002c08c8209167614b41ce85d7055e263415980270f1a003400840298e2215242388aa712d900064f18029008a00c407c854900be01dc000802916ed017e00080290016080432c40458eea28ac1a84029808a00a42a489e100c6017a037c54916f6140a022c1a10089017600980f8808b018c02e85170a92140c26884d5099e01bc03e83bb033e0112037c261000a001c4c481eb029a2bea02ec01b010211dc11d89e300ba01bc12885410b4e16a430185e50d2607241e0851b09610206031801b0a92278432c407d8a92192c0cd83a280ef140c1fd870c807b05bc01e401180220bda037c01102b101b600880e480d70044348406980222b8a033c01107b9019600881c280c700440af405b8022053a029c0110db1013e00884308087004408b4021802202aa00fc011005e007c010833b158e01e40e9811680430044029804f019e0b2416280430042007c01782d109fe006c08b853903a6276402d81b100e201b4033811504e5016e0f982710a5d014e017801b0179013e01784f10dd21d341b8801b090d00de10886c2803f00442788037019e010c00d802f0c5a13941da8a3b003e067c1234037803628ec01782d10aa613c4272833b06be0abc074804f058a07fc3dc891100a500be00882c7005e287a00fc39d0b2a154c00f402f8676033a016c6e9016e0094547402b847600aa013c9c31476077a004c009001a022408d8172803320141d7887c8023004401b81d70032167c10582a90316009c070822f01a9009e0138417012e2de200cc0190d120b7c01b86b301fa016c016802f0b55016e00c868905be075c34080fd006e1acc008820b0552062c300859b005f15a4056402d84ae1b5412885370d7a08ec01286be804f176c1ab401180321a2416f8071002203f407b89e5142a2c0c11d8103004a03aa008c459006e006434482df00ae01c40d581d70cfa105c2ed85a9133a004402489550d6e1afc34f802680230d5c0084019806e0a1c00c81ab00c5006608081d70cee006401b868a80330064032828d00b623942e2859d0b5a15ac3008a1703160aa410582570daa01a4017802c80d314dc355821d0ca1019620f80370296075c22a867d0186122c2b18417031616642d482a9038e082c0d989c70bea094411d845300ca0a8c05c86ba80cb00bc50d82a30d7100de0eb80370a860d6c2ed84170202025c50b8676806f0b6c347401988b201bc38881d7018e0064105806500d2210c2e280970b5a1b541288825005a08ec01b406985b60a84421809701c2288c06a406588a60062015c0250485006600c806b0552116403780c700ca00ac22c8787108500ae22c845512c2006403582a908b2031c56680690056006412f402b803201ac1548459018e2b34344809106e20dcc015807701b2256a03bc45908aa2a74103402b88b2031c00c802b04c21164063801900d60aa4032cacd00d100ae00c806b05522b34344845900d200ac1f1401988b211544b0801908b2)) (q (ReplayFast.packedGroup 3 0xe12e81b10a4214b405b82168003000c07c80050006000419d801305aa00ec563832d00390016001800106be001c5058a2b0e861dd401a82d5000a03d40a48058800b0014003c00300020cec02e89a705aa0d9c15880de800b000c51589a708d9000e00380030036002a001c009000a00040018775001e152443f824f0e222002004c0050002000c3ba800f06760d7c2a485270a5a055443f87710ebe2b1c2958800800b00142de4007835a000e002800106761524004801104b60034515825f15aa098455383730006001c17c83e304b601a4007826900f61a4c1e0826712b1003600280090022096c006871101be) (ReplayFast.packedGroup 2 0xc000873900060004121824900ca03fc388882c8007000c349868f00562792001c68f0b3e082c002868f095601ac1ac85e10b5a00e4460823b0ff6040437687e30086018c06287a70162015c10b8a35000500162558345090a03fc388847b1099)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17132 : (runProg 6 (evenMask 217) (s17132,get4 s17132 0) p17132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u14 := (R (R (R (R (R Z5074 u22 22) u26 26) u78 78) u86 86) u90 90)
  have u32 := (R (R (R (R (R Z5329 u22 22) u26 26) u86 86) u90 90) u96 96)
  have u38 := (R (R (R (R (R Z5331 u22 22) u26 26) u86 86) u90 90) u102 102)
  have u42 := (R (R (R (R (R Z5333 u22 22) u26 26) u86 86) u90 90) u106 106)
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u46 := (R u42 (R u38 (R u14 Z2366 14) 38) 42)
  have good : Claims4 f s17132 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6891,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1388,Z2753,Z3854⟩,⟨⟨(R u65 Z225 65),(R Z7167 u46 46),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1814 u97 97),(R Z3012 u106 106),(R (R Z5323 u22 22) u86 86)⟩,⟨⟨(R u15 Z518 15),Z7710,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u42 Z2156 42),Z3223,Z5954⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R u49 Z2544 49),Z3488,(R (R Z6551 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6979,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1447,(R u127 Z2834 127),(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z7288 u46 46),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,Z1871,(R u127 Z3057 127),(R (R Z5353 u22 22) u86 86)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z7759 u44 44) u46 46) u108 108),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R Z2318 u46 46),(R u127 Z3249 127),Z6026⟩,⟨(R u88 (R u84 Z1003 84) 88),(R u113 Z2577 113),Z3557,Z6670⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z7027 u44 44) u46 46) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u14 Z1510 14),Z2886,(R (R Z4937 u22 22) u86 86)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z7573 u44 44) u108 108),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R Z2001 u40 40),(R Z3118 u108 108),(R (R Z5417 u22 22) u86 86)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7808 u44 44) u46 46) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z2397 u78 78) u106 106),(R u63 (R u32 Z3273 32) 63),Z6222⟩,⟨(R (R Z1074 u81 81) u86 86),Z2664,Z3684,Z6719⟩⟩,⟨⟨⟨Z172,Z7117,Z172,Z172⟩,(R (R (R Z1760 u97 97) u102 102) u106 106),(R u49 Z2929 49),(R (R Z4974 u26 26) u90 90)⟩,⟨⟨(R u65 Z437 65),(R (R Z7673 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u104 Z2074 104),(R Z3200 u46 46),(R (R Z5563 u26 26) u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z7846 u44 44) u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2503 u108 108),Z3357,Z6438⟩,⟨Z1274,(R u84 Z2693 84),Z3764,(R Z6844 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6905,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1393,Z2781,Z3866⟩,⟨⟨(R u65 Z233 65),Z7236,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1821,(R (R Z3016 u90 90) u106 106),(R (R (R (R Z5330 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z539 79),(R (R Z7725 u44 44) u108 108),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z2214 u44 44),Z3227,Z5978⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R u49 Z2548 49),Z3495,(R (R Z6582 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6987 u44 44) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1480,(R u127 Z2847 127),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R u15 Z309 15),(R (R Z7338 u44 44) u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1897 u33 33),Z3068,(R (R Z5377 u22 22) u86 86)⟩,⟨⟨Z602,(R Z7763 u46 46),Z602,Z602⟩,Z2328,(R u127 Z3254 127),Z6102⟩,⟨(R u88 (R u84 Z1009 84) 88),(R u49 Z2598 49),Z3617,(R (R Z6679 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7031 u46 46),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R u88 Z2892 88),(R (R Z4944 u22 22) u86 86)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z7638 u44 44) u108 108),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R u104 Z2007 104),(R Z3122 u108 108),(R (R Z5427 u26 26) u90 90)⟩,⟨⟨(R u79 Z659 79),(R Z7813 u46 46),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3293 127),Z6298⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z2672 u20 20),Z3708,Z6725⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z7133 u46 46),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1765,(R u113 Z2946 113),Z4981⟩,⟨⟨(R u65 Z447 65),(R (R Z7679 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u104 (R Z2080 u102 102) 104),Z3211,Z5615⟩,⟨⟨(R u79 Z747 79),(R Z7850 u46 46),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2515 49),Z3397,(R (R Z6474 u44 44) u108 108)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u49 Z2707 49),Z3774,Z6857⟩⟩⟩,⟨⟨⟨⟨Z35,Z6920,Z35,Z35⟩,Z1404,(R (R Z2802 u86 86) u102 102),Z3881⟩,⟨⟨Z247,Z7255,Z247,Z247⟩,(R u104 Z1845 104),(R u63 Z3024 63),(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z550 79),(R Z7737 u46 46),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2235,(R u63 Z3234 63),Z5998⟩,⟨(R u84 Z948 84),(R u113 Z2568 113),Z3505,(R (R Z6611 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6996 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1494,Z2855,(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R u79 Z340 79),(R (R Z7365 u44 44) u108 108),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1919 u97 97) u102 102),Z3093,(R (R Z5381 u22 22) u86 86)⟩,⟨⟨(R Z614 u108 108),(R (R Z7771 u44 44) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,Z2342,(R u127 Z3260 127),(R (R Z6151 u44 44) u108 108)⟩,⟨(R u84 Z1020 84),(R u113 Z2623 113),Z3642,(R (R Z6687 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7035,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R u104 Z2899 104),(R (R Z4951 u22 22) u86 86)⟩,⟨⟨(R u104 Z397 104),(R (R Z7647 u44 44) u108 108),(R u104 Z397 104),(R u104 Z397 104)⟩,Z2015,(R u127 Z3152 127),(R (R Z5519 u26 26) u90 90)⟩,⟨⟨(R u14 Z688 14),(R (R Z7834 u44 44) u108 108),(R u14 Z688 14),(R u14 Z688 14)⟩,(R u127 (R u79 Z2443 79) 127),Z3317,(R (R Z6331 u44 44) u108 108)⟩,⟨(R u88 Z1162 88),(R u84 Z2682 84),Z3733,Z6731⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z7147 u44 44) u108 108),(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1788 u33 33),(R u113 Z2955 113),Z5032⟩,⟨⟨Z459,(R Z7684 u46 46),Z459,Z459⟩,(R Z2109 u33 33),Z3215,Z5762⟩,⟨(R u79 Z752 79),(R u113 Z2526 113),Z3451,Z6486⟩,⟨Z1370,(R u113 Z2732 113),Z3813,Z6872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6972,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1429 84),Z2806,(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R (R (R Z7283 u44 44) u46 46) u108 108),(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,(R u104 Z1856 104),(R u127 Z3049 127),(R (R Z5344 u22 22) u86 86)⟩,⟨⟨(R u79 Z557 79),(R Z7744 u46 46),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z2240 u108 108),(R u63 Z3239 63),(R Z6014 u46 46)⟩,⟨(R Z969 u81 81),(R u113 Z2573 113),Z3536,Z6623⟩⟩,⟨⟨⟨Z87,Z7006,Z87,Z87⟩,Z1499,(R (R Z2882 u24 24) u40 40),Z4877⟩,⟨⟨(R u79 Z346 79),(R (R Z7429 u44 44) u108 108),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u38 Z1931 38),Z3106,(R (R Z5410 u22 22) u86 86)⟩,⟨⟨Z618,(R (R Z7789 u44 44) u108 108),Z618,Z618⟩,Z2347,(R u63 Z3269 63),Z6194⟩,⟨Z1063,(R u113 Z2635 113),Z3665,Z6706⟩⟩,⟨⟨⟨Z146,Z7108,Z146,Z146⟩,Z1712,(R u104 (R u88 Z2904 88) 104),(R (R Z4966 u26 26) u90 90)⟩,⟨⟨(R u1 Z414 1),(R (R Z7655 u44 44) u108 108),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u104 Z2063 104),(R u127 Z3164 127),(R (R Z5529 u26 26) u90 90)⟩,⟨⟨(R u15 Z732 15),Z7840,(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R (R Z2478 u16 16) u40 40) u46 46),Z3322,Z6410⟩,⟨(R u88 (R u84 Z1227 84) 88),(R u84 Z2688 84),Z3759,Z6827⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z7163 u44 44) u46 46) u108 108),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1799,(R u42 Z2968 42),(R (R Z5314 u22 22) u86 86)⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R Z7693 u46 46),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,(R (R Z2134 u97 97) u106 106),Z3219,Z5824⟩,⟨(R u79 Z793 79),(R u113 Z2534 113),Z3458,(R Z6519 u46 46)⟩,⟨Z1381,(R u113 Z2743 113),Z3829,(R (R Z6877 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6893,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1389,(R u38 Z2756 38),Z3860⟩,⟨⟨(R u65 Z226 65),(R Z7169 u46 46),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1815 u97 97),(R Z3013 u90 90),(R (R Z5325 u22 22) u86 86)⟩,⟨⟨(R u15 Z519 15),(R (R Z7718 u44 44) u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R u42 Z2162 42) u44 44) u46 46),Z3224,Z5958⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R u49 Z2545 49),Z3489,Z6558⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6980,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1452,(R u127 Z2837 127),(R (R Z4793 u22 22) u86 86)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z7290,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,(R u38 Z1873 38),(R u127 Z3061 127),(R (R Z5359 u22 22) u86 86)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z7760 u44 44) u108 108),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R Z2319 u46 46),(R u127 Z3250 127),(R (R Z6082 u44 44) u108 108)⟩,⟨(R u84 Z1004 84),Z2593,Z3585,(R (R (R Z6675 u44 44) u46 46) u108 108)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7028 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 (R u14 Z1516 14) 32),(R u104 Z2888 104),(R (R (R (R Z4938 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z7624 u44 44) u108 108),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R Z2002 u40 40),Z3119,(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R u79 Z656 79),(R (R Z7809 u44 44) u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R (R Z2399 u78 78) u102 102) u106 106),(R u63 (R u32 Z3274 32) 63),Z6226⟩,⟨(R Z1075 u81 81),(R Z2669 u20 20),Z3686,Z6721⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z7123 u44 44) u108 108),(R u84 Z173 84),(R u84 Z173 84)⟩,(R (R Z1761 u97 97) u102 102),(R u49 Z2932 49),(R (R Z4975 u26 26) u90 90)⟩,⟨⟨(R u65 Z440 65),(R Z7674 u46 46),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u104 (R Z2077 u102 102) 104),Z3208,(R (R Z5573 u26 26) u90 90)⟩,⟨⟨(R u79 Z743 79),(R (R Z7847 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u49 Z2509 49),Z3392,Z6442⟩,⟨(R (R Z1282 u81 81) u90 90),Z2694,Z3765,Z6846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6912 u44 44) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1394,Z2790,Z3868⟩,⟨⟨(R u65 Z237 65),(R (R Z7252 u44 44) u108 108),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1822,(R (R Z3017 u90 90) u106 106),(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z543 79),(R (R Z7726 u44 44) u108 108),(R u79 Z543 79),(R u79 Z543 79)⟩,Z2229,Z3228,Z5986⟩,⟨Z917,(R u49 Z2549 49),Z3496,(R (R Z6583 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6988 u46 46),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1482,(R u127 Z2849 127),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R u15 Z320 15),Z7341,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1911,Z3071,(R (R Z5378 u22 22) u86 86)⟩,⟨⟨Z603,(R Z7764 u46 46),Z603,Z603⟩,Z2329,(R u127 Z3256 127),Z6110⟩,⟨(R u88 (R u84 Z1013 84) 88),(R u49 Z2610 49),Z3618,(R (R Z6682 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7032 u46 46),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u127 (R u79 Z1595 79) 127),(R u104 (R u88 Z2895 88) 104),(R (R Z4946 u22 22) u86 86)⟩,⟨⟨(R u104 Z392 104),Z7641,(R u104 Z392 104),(R u104 Z392 104)⟩,(R u104 Z2009 104),(R Z3123 u108 108),Z5441⟩,⟨⟨(R u79 Z660 79),Z7815,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3295 127),Z6314⟩,⟨(R u88 Z1156 88),(R Z2673 u20 20),Z3716,(R (R Z6726 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z7134,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1770,(R u113 Z2947 113),Z4987⟩,⟨⟨(R u65 Z449 65),(R (R Z7680 u44 44) u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u104 (R Z2082 u102 102) 104),Z3212,Z5648⟩,⟨⟨(R u79 Z748 79),Z7852,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u49 Z2518 49),Z3399,(R (R Z6475 u44 44) u108 108)⟩,⟨(R Z1287 u81 81),(R u49 Z2719 49),Z3793,(R (R Z6858 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6941 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1413 32),(R (R Z2803 u86 86) u102 102),Z3885⟩,⟨⟨(R u38 Z251 38),(R (R Z7260 u44 44) u108 108),(R u38 Z251 38),(R u38 Z251 38)⟩,Z1848,(R u63 Z3025 63),(R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z551 79),Z7738,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2236 u108 108),(R u63 Z3235 63),Z6006⟩,⟨(R u84 Z949 84),(R u113 Z2569 113),Z3517,(R Z6615 u46 46)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6997 u46 46),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1495,Z2859,(R (R Z4820 u26 26) u90 90)⟩,⟨⟨(R u79 Z341 79),(R Z7366 u46 46),(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1920 u97 97) u102 102),(R Z3094 u44 44),(R (R Z5393 u22 22) u86 86)⟩,⟨⟨(R Z615 u108 108),(R (R Z7782 u44 44) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,Z2343,(R u127 Z3261 127),(R Z6155 u46 46)⟩,⟨Z1023,(R u113 Z2632 113),Z3645,(R Z6694 u46 46)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7048 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u88 Z2900 88),(R (R Z4952 u26 26) u90 90)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z7648 u46 46),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,Z2029,(R u127 Z3153 127),(R (R Z5520 u26 26) u90 90)⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R Z7835 u44 44) u108 108),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,(R u127 (R u79 Z2446 79) 127),Z3318,Z6342⟩,⟨Z1181,(R u84 Z2683 84),Z3735,(R (R Z6743 u44 44) u108 108)⟩⟩,⟨⟨⟨Z189,Z7150,Z189,Z189⟩,(R Z1789 u33 33),(R u113 Z2956 113),Z5052⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z7686,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,(R (R Z2130 u97 97) u106 106),Z3216,Z5774⟩,⟨(R u79 Z757 79),(R u113 Z2527 113),Z3452,Z6498⟩,⟨Z1371,(R u113 Z2733 113),Z3823,(R (R (R Z6874 u44 44) u46 46) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6974,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1430,(R u63 Z2814 63),(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z7284 u44 44) u108 108),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R u104 Z1857 104),(R u127 Z3050 127),(R (R Z5347 u22 22) u86 86)⟩,⟨⟨Z562,(R (R Z7754 u44 44) u108 108),Z562,Z562⟩,Z2241,(R u63 Z3241 63),Z6018⟩,⟨(R u88 (R u84 Z997 84) 88),(R u113 Z2574 113),Z3542,(R (R Z6655 u44 44) u108 108)⟩⟩,⟨⟨⟨Z88,(R (R Z7011 u44 44) u108 108),Z88,Z88⟩,Z1500,(R (R Z2883 u24 24) u40 40),Z4878⟩,⟨⟨Z349,Z7450,Z349,Z349⟩,(R u38 Z1934 38),Z3108,(R (R Z5411 u22 22) u86 86)⟩,⟨⟨(R u15 (R u14 Z621 14) 15),(R (R Z7790 u44 44) u108 108),(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,Z2377,(R u63 Z3270 63),Z6210⟩,⟨Z1064,(R u113 Z2636 113),Z3680,Z6710⟩⟩,⟨⟨⟨Z159,Z7112,Z159,Z159⟩,(R u42 (R u38 Z1723 38) 42),Z2912,(R (R Z4967 u26 26) u90 90)⟩,⟨⟨(R u1 Z415 1),(R (R Z7662 u44 44) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u104 Z2064 104),(R u127 Z3165 127),(R (R Z5546 u26 26) u90 90)⟩,⟨⟨(R u15 Z734 15),(R (R (R Z7843 u44 44) u46 46) u108 108),(R u15 Z734 15),(R u15 Z734 15)⟩,(R (R (R Z2479 u16 16) u40 40) u44 44),Z3325,Z6414⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z2690,Z3761,(R (R Z6834 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z7164 u44 44) u108 108),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1808,(R u42 Z2977 42),(R (R Z5317 u22 22) u86 86)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z7695,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,(R u42 Z2144 42),Z3220,Z5827⟩,⟨(R (R Z810 u78 78) u96 96),(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3464,Z6522⟩,⟨Z1382,(R u113 Z2744 113),Z3830,Z6881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6896 u44 44) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1390,(R u38 Z2767 38),Z3861⟩,⟨⟨(R u65 Z227 65),Z7228,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1817 u97 97),(R (R Z3014 u90 90) u106 106),(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u15 Z525 15),(R (R (R Z7723 u44 44) u46 46) u108 108),(R u15 Z525 15),(R u15 Z525 15)⟩,Z2189,Z3225,Z5962⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R u49 Z2546 49),Z3491,Z6566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6982,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1478,(R u127 Z2841 127),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z7291,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,(R u38 Z1874 38),(R u127 Z3062 127),(R (R Z5374 u22 22) u86 86)⟩,⟨⟨Z593,(R (R Z7761 u44 44) u108 108),Z593,Z593⟩,Z2326,(R u127 Z3252 127),(R (R Z6083 u44 44) u108 108)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z2594,Z3613,(R (R (R Z6676 u44 44) u46 46) u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7029 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R u88 Z2889 88),(R (R Z4939 u22 22) u86 86)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z7633,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u104 Z2004 104),(R Z3120 u108 108),(R (R Z5423 u26 26) u90 90)⟩,⟨⟨(R u79 Z657 79),(R (R Z7810 u44 44) u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R (R Z2400 u78 78) u102 102) u106 106),(R u127 Z3291 127),Z6230⟩,⟨Z1129,(R Z2670 u20 20),Z3688,Z6722⟩⟩,⟨⟨⟨(R u84 Z175 84),Z7129,(R u84 Z175 84),(R u84 Z175 84)⟩,(R (R Z1762 u97 97) u106 106),(R u113 Z2940 113),(R (R Z4976 u26 26) u90 90)⟩,⟨⟨(R u65 Z441 65),Z7677,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u104 (R Z2078 u102 102) 104),Z3209,(R (R Z5577 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R Z7848 u44 44) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u49 Z2510 49),Z3393,Z6446⟩,⟨(R (R Z1283 u81 81) u90 90),Z2700,Z3769,(R (R Z6851 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6913 u46 46),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1400 32),(R Z2800 u102 102),Z3875⟩,⟨⟨(R u65 Z238 65),(R Z7253 u46 46),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1828,(R u63 Z3019 63),(R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z544 79),(R Z7728 u46 46),(R u79 Z544 79),(R u79 Z544 79)⟩,Z2230,Z3229,Z5990⟩,⟨(R (R Z940 u17 17) u20 20),(R u49 Z2550 49),Z3498,Z6590⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6990,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1490,(R u127 Z2850 127),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u79 Z328 79),Z7353,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1913,Z3086,(R (R Z5379 u22 22) u86 86)⟩,⟨⟨Z605,(R Z7765 u46 46),Z605,Z605⟩,Z2330,(R u127 Z3257 127),Z6118⟩,⟨(R u88 (R u84 Z1014 84) 88),(R u113 Z2621 113),Z3619,(R (R Z6683 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7033 u46 46),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u127 (R u79 Z1598 79) 127),(R u104 Z2897 104),(R (R Z4948 u22 22) u86 86)⟩,⟨⟨(R u88 Z393 88),Z7644,(R u88 Z393 88),(R u88 Z393 88)⟩,(R u104 Z2010 104),(R u63 Z3140 63),(R (R Z5517 u26 26) u90 90)⟩,⟨⟨(R Z669 u78 78),Z7816,(R Z669 u78 78),(R Z669 u78 78)⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3296 127),Z6318⟩,⟨(R u88 Z1159 88),Z2678,Z3719,Z6728⟩⟩,⟨⟨⟨(R u84 Z183 84),Z7135,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1786 u33 33),(R u113 Z2952 113),Z4988⟩,⟨⟨(R u65 Z450 65),(R (R Z7681 u44 44) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u42 Z2084 42),Z3213,Z5650⟩,⟨(R u79 Z749 79),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3434,(R (R Z6476 u44 44) u108 108)⟩,⟨Z1341,(R u113 Z2727 113),Z3794,Z6861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6966 u44 44) u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1418 u20 20) u26 26),(R (R Z2804 u86 86) u102 102),(R (R Z4735 u22 22) u86 86)⟩,⟨⟨(R u38 (R u14 Z256 14) 38),(R (R Z7267 u44 44) u108 108),(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,(R u104 Z1850 104),(R u63 Z3037 63),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z555 79),Z7739,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2237 u108 108),(R u63 Z3237 63),(R (R Z6010 u44 44) u108 108)⟩,⟨(R u84 Z951 84),(R u113 Z2570 113),Z3519,Z6618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6998,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1496,Z2860,(R (R Z4821 u26 26) u90 90)⟩,⟨⟨(R u79 Z343 79),(R (R Z7389 u44 44) u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1922 u97 97) u102 102),Z3099,(R (R Z5395 u22 22) u86 86)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z7787 u44 44) u46 46) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,Z2344,(R u127 Z3263 127),Z6158⟩,⟨(R (R Z1046 u17 17) u22 22),(R u113 Z2633 113),Z3649,(R Z6695 u46 46)⟩⟩,⟨⟨⟨Z139,(R (R Z7063 u44 44) u108 108),Z139,Z139⟩,(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),(R u104 (R u88 Z2901 88) 104),Z4953⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z7650,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,(R u104 Z2061 104),(R u127 Z3154 127),(R (R Z5522 u26 26) u90 90)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),(R (R Z7836 u44 44) u108 108),(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,(R u127 (R u79 Z2447 79) 127),Z3319,Z6346⟩,⟨(R u88 (R u84 Z1214 84) 88),Z2684,Z3739,Z6819⟩⟩,⟨⟨⟨Z194,(R (R Z7158 u44 44) u108 108),Z194,Z194⟩,Z1796,(R u113 Z2958 113),Z5054⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z7689,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R (R Z2131 u97 97) u106 106),Z3217,Z5775⟩,⟨(R u79 Z789 79),(R u113 Z2530 113),Z3455,(R (R Z6514 u44 44) u108 108)⟩,⟨Z1376,(R u113 Z2738 113),Z3826,(R (R Z6875 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6977 u44 44) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1440 84),(R u63 Z2815 63),(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z7285 u44 44) u108 108),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1860,(R u127 Z3051 127),(R (R Z5349 u22 22) u86 86)⟩,⟨⟨Z565,(R Z7755 u46 46),Z565,Z565⟩,Z2295,(R u63 (R Z3247 u31 31) 63),Z6019⟩,⟨(R u88 (R u84 Z1001 84) 88),(R u113 Z2575 113),Z3543,Z6662⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7012 u46 46),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 (R u14 Z1503 14) 32),(R (R Z2884 u24 24) u40 40),Z4889⟩,⟨⟨Z353,(R (R Z7480 u44 44) u108 108),Z353,Z353⟩,(R u38 Z1943 38),Z3110,(R (R Z5413 u22 22) u86 86)⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z7794,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,(R (R Z2395 u102 102) u106 106),(R u63 (R u32 Z3271 32) 63),(R (R Z6214 u44 44) u108 108)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2645,Z3682,Z6713⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z7113 u44 44) u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1754,(R u49 Z2920 49),(R (R Z4969 u26 26) u90 90)⟩,⟨⟨(R u1 Z426 1),(R Z7663 u46 46),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u104 Z2065 104),(R u127 Z3166 127),(R (R Z5561 u26 26) u90 90)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z7844 u44 44) u46 46) u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u104 Z2494 104),Z3351,Z6426⟩,⟨(R (R Z1260 u17 17) u26 26),(R u84 Z2691 84),Z3762,Z6840⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7165 u44 44) u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1812 u97 97),Z2992,(R (R Z5319 u22 22) u86 86)⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z7700 u44 44) u108 108),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,(R u42 Z2145 42),Z3221,Z5828⟩,⟨Z864,Z2541,Z3465,Z6534⟩,⟨Z1383,(R u113 Z2745 113),Z3831,Z6882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6899,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1392,(R Z2775 u22 22),Z3863⟩,⟨⟨(R u65 Z232 65),(R (R Z7233 u44 44) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1818,(R (R Z3015 u90 90) u106 106),(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u15 Z531 15),(R (R Z7724 u44 44) u108 108),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z2212 u44 44),Z3226,Z5970⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R u49 Z2547 49),Z3493,Z6578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6984,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1479,(R u127 Z2846 127),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u15 Z308 15),Z7333,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u38 Z1875 38),(R u127 Z3063 127),(R (R Z5376 u22 22) u86 86)⟩,⟨⟨Z594,(R (R Z7762 u44 44) u108 108),Z594,Z594⟩,Z2327,(R u127 Z3253 127),Z6090⟩,⟨(R u88 (R u84 Z1008 84) 88),(R u49 Z2597 49),Z3616,(R (R Z6678 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7030 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1548 u86 86) u90 90) u96 96),(R u104 Z2891 104),(R (R Z4942 u22 22) u86 86)⟩,⟨⟨(R u88 Z382 88),Z7635,(R u88 Z382 88),(R u88 Z382 88)⟩,(R u104 Z2006 104),(R Z3121 u108 108),(R (R Z5426 u26 26) u90 90)⟩,⟨⟨(R u79 Z658 79),(R (R Z7811 u44 44) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3292 127),(R (R Z6274 u44 44) u108 108)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z2671 u20 20),Z3697,Z6723⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z7132 u44 44) u108 108),(R u84 Z177 84),(R u84 Z177 84)⟩,(R (R (R Z1763 u97 97) u102 102) u106 106),(R u113 Z2943 113),(R (R Z4977 u26 26) u90 90)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7678 u44 44) u46 46) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u104 (R Z2079 u102 102) 104),Z3210,(R (R Z5578 u26 26) u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z7849 u46 46),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u49 Z2514 49),Z3395,Z6454⟩,⟨(R (R Z1285 u81 81) u90 90),(R u49 Z2706 49),Z3773,Z6854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6914,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u32 Z1401 32),(R Z2801 u86 86),Z3879⟩,⟨⟨(R u65 Z239 65),Z7254,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1834,(R u63 Z3023 63),(R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R u79 Z545 79),(R (R Z7736 u44 44) u108 108),(R u79 Z545 79),(R u79 Z545 79)⟩,Z2231,(R u63 Z3232 63),Z5994⟩,⟨(R (R Z941 u17 17) u20 20),(R u49 Z2551 49),Z3500,Z6598⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6992,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1491,(R u127 Z2852 127),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u79 Z335 79),Z7359,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1918 u97 97) u102 102),(R Z3092 u44 44),(R (R Z5380 u22 22) u86 86)⟩,⟨⟨(R Z613 u108 108),Z7766,(R Z613 u108 108),(R Z613 u108 108)⟩,Z2338,(R u127 Z3259 127),Z6146⟩,⟨(R u88 (R u84 Z1015 84) 88),(R u113 Z2622 113),Z3620,(R (R Z6686 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u127 (R u79 Z1599 79) 127),(R u88 Z2898 88),(R (R Z4949 u22 22) u86 86)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z7646,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u104 Z2013 104),(R u127 Z3151 127),(R (R Z5518 u26 26) u90 90)⟩,⟨⟨(R u14 Z676 14),(R (R (R Z7833 u44 44) u46 46) u108 108),(R u14 Z676 14),(R u14 Z676 14)⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3298 127),(R (R Z6330 u44 44) u108 108)⟩,⟨(R u88 Z1161 88),Z2681,Z3721,Z6729⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z7140 u44 44) u108 108),(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1787 u33 33),(R u113 Z2953 113),Z5019⟩,⟨⟨(R u65 Z452 65),(R Z7683 u46 46),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2099,Z3214,Z5681⟩,⟨(R u79 Z751 79),(R u113 Z2525 113),Z3437,(R Z6478 u46 46)⟩,⟨Z1343,(R u113 Z2731 113),Z3799,(R (R Z6869 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6971,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1428 84),(R (R Z2805 u86 86) u102 102),(R (R Z4737 u26 26) u90 90)⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R (R Z7278 u44 44) u108 108),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,(R u104 Z1851 104),(R u127 Z3045 127),(R (R Z5342 u22 22) u86 86)⟩,⟨⟨(R u79 Z556 79),(R (R Z7743 u44 44) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z2238 u108 108),(R u63 Z3238 63),(R (R Z6011 u44 44) u108 108)⟩,⟨(R u84 Z952 84),(R u113 Z2572 113),Z3521,Z6622⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7004 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1497,Z2870,(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R u79 Z344 79),Z7396,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u38 Z1930 38),Z3101,(R (R Z5396 u22 22) u86 86)⟩,⟨⟨(R Z617 u108 108),(R (R Z7788 u44 44) u108 108),(R Z617 u108 108),(R Z617 u108 108)⟩,Z2345,(R u63 (R u32 Z3268 32) 63),Z6182⟩,⟨(R (R Z1048 u17 17) u22 22),(R u113 Z2634 113),Z3651,Z6702⟩⟩,⟨⟨⟨Z141,(R (R Z7077 u44 44) u108 108),Z141,Z141⟩,(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),(R u88 Z2903 88),Z4964⟩,⟨⟨Z406,Z7651,Z406,Z406⟩,(R u104 Z2062 104),(R u127 Z3162 127),(R (R Z5527 u26 26) u90 90)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u46 46),(R Z7839 u46 46),(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,(R (R (R Z2477 u16 16) u44 44) u46 46),Z3320,Z6406⟩,⟨(R u88 (R u84 Z1215 84) 88),Z2687,Z3756,(R (R Z6824 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7159 u46 46),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1798,Z2965,(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z7692 u44 44) u108 108),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,(R (R Z2133 u97 97) u106 106),Z3218,Z5779⟩,⟨(R u79 Z791 79),(R u113 Z2531 113),Z3456,(R (R Z6515 u44 44) u108 108)⟩,⟨Z1377,(R u113 Z2739 113),Z3828,(R (R Z6876 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6978 u46 46),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1443 u90 90) u96 96),(R u63 Z2826 63),(R (R Z4789 u22 22) u86 86)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z7286 u44 44) u108 108),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R Z1868 u108 108),(R u127 Z3056 127),(R (R Z5351 u22 22) u86 86)⟩,⟨⟨Z579,Z7756,Z579,Z579⟩,(R Z2317 u46 46),(R u127 Z3248 127),Z6022⟩,⟨(R u88 (R u84 Z1002 84) 88),(R u113 Z2576 113),Z3553,Z6666⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7022 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1504 32),(R (R Z2885 u24 24) u40 40),Z4894⟩,⟨⟨Z354,Z7487,Z354,Z354⟩,Z1977,Z3115,(R (R Z5414 u22 22) u86 86)⟩,⟨⟨(R u15 Z630 15),Z7795,(R u15 Z630 15),(R u15 Z630 15)⟩,(R (R (R Z2396 u78 78) u102 102) u106 106),(R u63 Z3272 63),(R (R Z6215 u44 44) u108 108)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2647,Z3683,Z6714⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z7114 u46 46),(R Z165 u20 20),(R Z165 u20 20)⟩,(R (R (R Z1759 u97 97) u102 102) u106 106),(R u49 Z2921 49),(R (R Z4971 u26 26) u90 90)⟩,⟨⟨(R u65 Z434 65),Z7665,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u104 Z2073 104),Z3177,(R (R Z5562 u26 26) u90 90)⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R Z7845 u44 44) u46 46) u108 108),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,(R u104 Z2495 104),Z3352,(R Z6434 u46 46)⟩,⟨Z1273,(R u84 Z2692 84),Z3763,(R (R Z6843 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7166 u44 44) u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1813 u97 97),Z3002,(R (R Z5321 u22 22) u86 86)⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R (R Z7707 u44 44) u108 108),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,(R u42 Z2146 42),Z3222,Z5853⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R u49 Z2542 49),Z3467,(R (R Z6550 u44 44) u108 108)⟩,⟨Z1387,Z2750,Z3832,Z6884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17132 ok17132)
