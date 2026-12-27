import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s22728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086933016) (lf 57349) (lf 57349)) (node (lf 6510092321) (lf 12885688384) (lf 6510092321) (lf 6510092321)) (node (lf 59929625468997) (lf 7231862342004387381256) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980599003) (lf 134153572876356) (lf 16980599003) (lf 16980599003))) (node (node (lf 22541666230281) (lf 1080969474624847936) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452175) (lf 1135020364117311566) (lf 11745452175) (lf 11745452175)) (node (lf 51133398229021) (lf 103363488743436) (lf 51133398229021) (lf 51133398229021)) (lf 3162371)) (node (node (lf 1187857) (lf 837755296490422296) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 105015709827108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449927719) (lf 6936777502612443775012) (lf 7449927719) (lf 7449927719)) (lf 3506487)) (node (node (lf 6107144219) (lf 8043699236229295472668) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 1004413780731969604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856946281) (lf 8560172049193664806954) (lf 62129856946281) (lf 62129856946281)) (lf 3514795))) (node (node (node (lf 1204359) (lf 1080953531236483100) (lf 1204359) (lf 1204359)) (node (lf 10773348921001831055364) (lf 14630518874) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998051014) (lf 765686709618032648) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329366109) (lf 134154512400466) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5033517067) (lf 1135026965952036954) (lf 5033517067) (lf 5033517067)) (node (lf 16107700368) (lf 1004384089891045384) (lf 16107700368) (lf 16107700368)) (node (lf 1585337444088922204) (lf 1098955282677727244) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3457297)) (node (node (lf 1812111379) (lf 786456) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393267) (lf 1004410480183771174) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642341) (lf 846766897147379748) (lf 66528037642341) (lf 66528037642341)) (lf 3522881)) (node (node (lf 33537319477269) (lf 12214255656) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931077) (lf 122608834936902) (lf 13758931077) (lf 13758931077)) (node (lf 16577896691) (lf 11946131506) (lf 16577896691) (lf 16577896691)) (lf 3342701))) (node (node (node (lf 4630683653) (lf 12885450816) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 918836586618650682) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728661) (lf 7453367386077380771848) (lf 1728661) (lf 1728661)) (lf 1007735)) (node (node (lf 9887797112474236461066) (lf 837748699420753936) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12013838485) (lf 122607895674892) (lf 12013838485) (lf 12013838485)) (node (lf 1876163) (lf 7453331363877431509012) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 15944596496389) (lf 138546787385368) (lf 15944596496389) (lf 15944596496389)) (node (lf 1423205656265465914) (lf 122606955757610) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16846250155) (lf 6936741474914936373286) (lf 16846250155) (lf 16846250155)) (lf 3391821)) (node (node (lf 846764701413228684) (lf 918836583665713192) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1908935) (lf 1826924) (lf 1908935) (lf 1908935)) (node (lf 1675407238955417700) (lf 14094368850) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 105561170116672) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398278219) (lf 6051198665889813790732) (lf 51133398278219) (lf 51133398278219)) (lf 9445859000902036996286)) (node (node (lf 1171471) (lf 819734302790434832) (lf 1171471) (lf 1171471)) (node (lf 1098979476094877844) (lf 1004410478975811604) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7852630117) (lf 945837291782946836) (lf 7852630117) (lf 7852630117)) (lf 3522857)) (node (node (lf 3691192343) (lf 138548935098396) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 1827000) (lf 516143) (lf 516143)) (node (lf 7584210991) (lf 846767996659007526) (lf 7584210991) (lf 7584210991)) (lf 3490135)) (node (node (lf 1564827) (lf 113261375242286) (lf 1564827) (lf 1564827)) (node (lf 113813212455051) (lf 6936606350433440595976) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880247) (lf 127555966140476) (lf 16577880247) (lf 16577880247)) (lf 107212047712272)))) (node (node (node (node (lf 548869) (lf 138551552344088) (lf 548869) (lf 548869)) (node (lf 105563922071696) (lf 113263388508236) (lf 105563922071696) (lf 105563922071696)) (node (lf 12249052438445024641036) (lf 9002749773083725561864) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250203) (lf 1098986069003436100) (lf 16846250203) (lf 16846250203))) (node (node (lf 9740061028098951421958) (lf 1080976071694614604) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 96218744414351) (lf 138546787385430) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057693) (lf 8560172032700990390284) (lf 68725987057693) (lf 68725987057693)) (lf 3285391)) (node (node (lf 1224988445433233416) (lf 981870486713761816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 1004410480049553444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577798375) (lf 945857087824085028) (lf 16577798375) (lf 16577798375)) (lf 3440955)) (node (node (lf 10537361547) (lf 9298077833243826683932) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 14966882372) (lf 680003) (lf 680003)) (node (lf 1657395039200723048) (lf 111062083518506) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309923))) (node (node (node (lf 1335435) (lf 327715) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 16107044960) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092016033906830) (lf 882806691161735176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 114852675792889672658419804) (lf 15570141288) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13624254603) (lf 138551552344184) (lf 13624254603) (lf 13624254603)) (node (lf 12550856883) (lf 1004406080123928584) (lf 12550856883) (lf 12550856883)) (node (lf 1585337444088922144) (lf 8560027921910960783380) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3277077)) (node (node (lf 10134659219) (lf 864793387331960856) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 1004418176765280294) (lf 138001260044443) (lf 138001260044443)) (node (lf 13282196222757368004648) (lf 9002893903664964468772) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227973)) (node (node (lf 51131384569869) (lf 13825065000) (lf 51131384569869) (lf 51131384569869)) (node (lf 13758931077) (lf 1004418179181199434) (lf 13758931077) (lf 13758931077)) (node (lf 16577880243) (lf 8560235103986494619698) (lf 16577880243) (lf 16577880243)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 13690830915) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1135009369001230394) (lf 22542605918217) (lf 22542605918217)) (node (lf 2007237) (lf 882780301003620360) (lf 2007237) (lf 2007237)) (lf 2105595)) (node (node (lf 112709673787531) (lf 1134986279256391696) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685090965) (lf 14966423564) (lf 12685090965) (lf 12685090965)) (node (lf 1892547) (lf 7453367392674450538516) (lf 1892547) (lf 1892547)) (lf 3522847)) (node (node (lf 1243006692703223812) (lf 837755296490520604) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 139101174472891) (lf 1004410480989077554) (lf 139101174472891) (lf 139101174472891)) (node (lf 68727060930661) (lf 6936777503711955402790) (lf 68727060930661) (lf 68727060930661)) (lf 3457359)) (node (node (lf 270351) (lf 1135012667535654952) (lf 270351) (lf 270351)) (node (lf 1613961) (lf 115461539463250) (lf 1613961) (lf 1613961)) (node (lf 16980549861) (lf 16376070260) (lf 16980549861) (lf 16980549861)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 8043708269816829296716) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357961242) (lf 6125057699778824273932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067553)) (node (node (lf 5301723147) (lf 864770299735310352) (lf 5301723147) (lf 5301723147)) (node (lf 30239992635415) (lf 9932890132) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564517) (lf 828753601907441700) (lf 7852564517) (lf 7852564517)) (lf 3309867)) (node (node (lf 12282159251) (lf 837755299040804892) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 127556168122472) (lf 1564847) (lf 1564847)) (node (lf 110620845065368920025317422) (lf 127554489745446) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490139)) (node (node (lf 1564815) (lf 12214517814) (lf 1564815) (lf 1564815)) (node (lf 8634058124478226456770) (lf 8559919828922833928200) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13872528070710259515496) (lf 1044938474623041596) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 927848735286345744)))) (node (node (node (node (lf 286739) (lf 878304192388087836) (lf 286739) (lf 286739)) (node (lf 417827) (lf 131955086458956) (lf 417827) (lf 417827)) (node (lf 112713499443340) (lf 7231871349203642138632) (lf 112713499443340) (lf 112713499443340)) (node (lf 2072701) (lf 115462277578826) (lf 2072701) (lf 2072701))) (node (node (lf 79174032212100) (lf 1135020368882270286) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174817455) (lf 1135039055815114848) (lf 16174817455) (lf 16174817455)) (node (lf 12839492374438441746460) (lf 9002920912068589207564) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3178761)) (node (node (lf 9731956877) (lf 327704) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487979) (lf 12819136548) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 1098979475154960420) (lf 16040911015) (lf 16040911015)) (lf 3244349)) (node (node (lf 14698111123) (lf 981870487116922908) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 107764958199876) (lf 1728707) (lf 1728707)) (node (lf 140753663541480) (lf 134151828045866) (lf 140753663541480) (lf 140753663541480)) (lf 3228009))) (node (node (node (lf 872488965) (lf 112161125400616) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 138554572243056) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470404365078690807826) (lf 101164197445640) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754468946164) (lf 1099005860212736104) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 13624500363) (lf 1134986279256260624) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 9127583752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 765693306687799316) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 12013723795) (lf 1080969471201902616) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1099000915765919782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925227) (lf 11006607396) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 86322065875085) (lf 16107044904) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 14093639762) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224480056519836713138) (lf 1098981675520393276) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178869))) (node (node (node (lf 11074183301) (lf 1335382) (lf 11074183301) (lf 11074183301)) (node (lf 1333088032240467976) (lf 918839885153534016) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 134154513055892) (lf 127552476479496) (lf 134154513055892) (lf 134154513055892)) (lf 2105535)) (node (node (lf 112710479126669) (lf 112159850332176) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443187349) (lf 1004392886789505044) (lf 16443187349) (lf 16443187349)) (node (lf 1925283) (lf 891794096254402580) (lf 1925283) (lf 1925283)) (lf 3260709)) (node (node (lf 1220755) (lf 85768349745180) (lf 1220755) (lf 1220755)) (node (lf 16980123837) (lf 945860937054306354) (lf 16980123837) (lf 16980123837)) (node (lf 13429734148749317144652) (lf 1044936279760633894) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3195219)) (node (node (lf 86441664369572614215221262) (lf 6443155496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 1099000918718709842) (lf 1663051) (lf 1663051)) (node (lf 8121147507) (lf 134152767570028) (lf 8121147507) (lf 8121147507)) (lf 3539325))) (node (node (node (lf 13355901063) (lf 107214598225974) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 981896875395989580) (lf 61026049810471) (lf 61026049810471)) (node (lf 999919527894007962) (lf 6936723446222775697420) (lf 999919527894007962) (lf 999919527894007962)) (lf 8658034753)) (node (node (lf 9731956871) (lf 1134986279256768528) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 105013293318164) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443547813) (lf 747687704271306788) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 18143619751945) (lf 864776896133988380) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705601568) (lf 12616982588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194287) (lf 9003056034351061729318) (lf 16175194287) (lf 16175194287)) (lf 3277149)) (node (node (lf 2214830097) (lf 112162668904506) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 7231790284410349322248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693423836756607080) (lf 891820484533469252) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 107212852920344)))) (node (node (node (node (lf 1204357) (lf 107212853395484) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 131955220676686) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 9002758780282980319240) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727732019261) (lf 134153975529546) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5033271307) (lf 119857706958938) (lf 5033271307) (lf 5033271307)) (node (lf 16107700398) (lf 105012756471820) (lf 16107700398) (lf 16107700398)) (node (lf 778327) (lf 9396125708) (lf 778327) (lf 778327)) (lf 3244301)) (node (node (lf 10805715085) (lf 13690830872) (lf 10805715085) (lf 10805715085)) (node (lf 67623924949035) (lf 122606553235492) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076870068535266164902) (lf 103365099356196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 8043618171440365453450) (lf 1134992876326617116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940561512599404548) (lf 1004413780866187334) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852679251) (lf 103366038880306) (lf 7852679251) (lf 7852679251)) (lf 3195245))) (node (node (node (lf 1409392645) (lf 12483584058) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 7527136375461634375738) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698569875) (lf 846751502910849032) (lf 14698569875) (lf 14698569875)) (lf 139105000128700)) (node (node (lf 42333143932939) (lf 8043483056850111528976) (lf 42333143932939) (lf 42333143932939)) (node (lf 16443187379) (lf 1099000913752653832) (lf 16443187379) (lf 16443187379)) (node (lf 106994141370981130044981282) (lf 801722103706828820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)) (node (node (lf 14161436819) (lf 6443155480) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 11409285162) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 1044925280483508260) (lf 7181262891) (lf 7181262891)) (lf 3162443)) (node (node (lf 103914386137229) (lf 927837185984806952) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 1826908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13724936103172250681444) (lf 1044942878038360132) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3342709))) (node (node (node (lf 1006706695) (lf 1335392) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380318601250) (lf 1135012667535835200) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12617996332616565440534) (lf 74774039199752) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2023663)) (node (node (lf 918813498284261508) (lf 9664462864) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443023509) (lf 1004400583371014164) (lf 16443023509) (lf 16443023509)) (node (lf 7315726437) (lf 9932865556) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 1220741) (lf 119857237147676) (lf 1220741) (lf 1220741)) (node (lf 1564735) (lf 122608164470844) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 7453331373773036159014) (lf 1957999) (lf 1957999)) (lf 3342675)) (node (node (lf 1564833) (lf 138546787385384) (lf 1564833) (lf 1564833)) (node (lf 99739700883462732043010058) (lf 5460866824533992112136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986896983) (lf 8560172059089269456956) (lf 7986896983) (lf 7986896983)) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 1135014320964337722) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 1135019264605683788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555817037) (lf 97865930522636) (lf 53332555817037) (lf 53332555817037)) (lf 17249050865)) (node (node (lf 13892706443) (lf 79172891050000) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 1099000914557960212) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449944167) (lf 7453250307880231714852) (lf 7449944167) (lf 7449944167)) (lf 3326259)) (node (node (lf 1261025489527685128) (lf 864776898415689756) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559201) (lf 105015977672764) (lf 12953559201) (lf 12953559201)) (node (lf 16040911023) (lf 1044936280029069354) (lf 16040911023) (lf 16040911023)) (lf 3408225)) (node (node (lf 4362346521) (lf 112163071557696) (lf 4362346521) (lf 4362346521)) (node (lf 42336231399437) (lf 666607518889443336) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389615675) (lf 115461874925636) (lf 8389615675) (lf 8389615675)) (lf 107214061027352))))) (node (node (node (node (node (lf 90117) (lf 119859854393368) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 131954281152576) (lf 10805813393) (lf 10805813393)) (node (lf 51132458639373) (lf 90169080578056) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980598971) (lf 107759388033092) (lf 16980598971) (lf 16980598971))) (node (node (lf 79790579942186610048679940) (lf 927853684363739212) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 1135020364117508174) (lf 16040452267) (lf 16040452267)) (node (lf 68725718605853) (lf 8560136003903971360780) (lf 68725718605853) (lf 68725718605853)) (lf 3187075)) (node (node (lf 9346855575561) (lf 864776894657298456) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 122607895871524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798663) (lf 97867541135396) (lf 7986798663) (lf 7986798663)) (lf 3522871)) (node (node (lf 3959644179) (lf 918820092333621276) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 13153894463) (lf 565315) (lf 565315)) (node (lf 70926084186217) (lf 882798992701292586) (lf 70926084186217) (lf 70926084186217)) (lf 3539297))) (node (node (node (lf 1335431) (lf 1080971123422527516) (lf 1335431) (lf 1335431)) (node (lf 10773348921001831055364) (lf 131956025983066) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 999912930287337614) (lf 8560054936911655288840) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329366077) (lf 15570108508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9597722763) (lf 131952334995552) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1004400582565707784) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348640) (lf 1044912086612508684) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3490065)) (node (node (lf 3422724115) (lf 16107044888) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 1004413778718703654) (lf 103916399583387) (lf 103916399583387)) (node (lf 62129454227497) (lf 107763145932836) (lf 62129454227497) (lf 62129454227497)) (lf 3547567)) (node (node (lf 33537050976269) (lf 12482723880) (lf 33537050976269) (lf 33537050976269)) (node (lf 1876165) (lf 1099000917913403462) (lf 1876165) (lf 1876165)) (node (lf 16846332147) (lf 127555295051826) (lf 16846332147) (lf 16846332147)) (lf 3211631))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 9298077849736501100602) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443400389) (lf 107761266884616) (lf 16443400389) (lf 16443400389)) (lf 1007727)) (node (node (lf 9887797112474035109892) (lf 864770297587630096) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16443138213) (lf 882810539720867852) (lf 16443138213) (lf 16443138213)) (node (lf 1876131) (lf 103364025614356) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 10182728842672787832836) (lf 1135039055815114776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423205656064114716) (lf 1099000916034355242) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15772246187) (lf 93469628776486) (lf 15772246187) (lf 15772246187)) (lf 3359055)) (node (node (lf 846763051944411276) (lf 1135009369000722472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630345) (lf 16376127604) (lf 1630345) (lf 1630345)) (node (lf 1675407239156768868) (lf 1507420) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (node (lf 837765199679471754) (lf 1135012667535917120) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 67626206978131) (lf 6567707499954620760076) (lf 67626206978131) (lf 67626206978131)) (lf 2105473)) (node (node (lf 1140973575) (lf 9297978747454954586128) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675118133396) (lf 1004411578487455764) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 7315693637) (lf 81371108966420) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 5838675991) (lf 7527055294175667142684) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 115461540216914) (lf 1581247) (lf 1581247)) (node (lf 7449960495) (lf 107763280150566) (lf 7449960495) (lf 7449960495)) (lf 3539287)) (node (node (lf 1826971) (lf 11677728814) (lf 1826971) (lf 1826971)) (node (lf 129207314784459) (lf 7231754255613330292744) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781943) (lf 12617351228) (lf 16577781943) (lf 16577781943)) (lf 10939924496)))) (node (node (node (node (lf 90119) (lf 10940022812) (lf 90119) (lf 90119)) (node (lf 303139) (lf 13690912844) (lf 303139) (lf 303139)) (node (lf 112713566560397) (lf 6272640657369000624136) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250171) (lf 111063962566726) (lf 16846250171) (lf 16846250171))) (node (node (lf 9740061028098951421956) (lf 1135019264605519907) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131403384971407) (lf 119854821277786) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718491165) (lf 882782500026875916) (lf 68725718491165) (lf 68725718491165)) (lf 3293443)) (node (node (lf 1224996691971784716) (lf 85768349646872) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12953526455) (lf 1004411579561197604) (lf 12953526455) (lf 12953526455)) (node (lf 15638257863) (lf 101166076362788) (lf 15638257863) (lf 15638257863)) (lf 3506491)) (node (node (lf 12550643867) (lf 981870486714236956) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 945863686705791044) (lf 1614019) (lf 1614019)) (node (lf 1657395039200706664) (lf 11409260586) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342691))) (node (node (node (lf 1597579) (lf 1335336) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 983136) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 12349145096) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658288700) (lf 134155988795496) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11476787339) (lf 9663873040) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 882810539452432392) (lf 12282388627) (lf 12282388627)) (node (lf 876645) (lf 91269397528596) (lf 876645) (lf 876645)) (lf 3293461)) (node (node (lf 10403094675) (lf 1135009369000722456) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 122606687322150) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175145191) (lf 108862657576996) (lf 16175145191) (lf 16175145191)) (lf 3260741)) (node (node (lf 85837127537679366701088780) (lf 704552) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 122609103372362) (lf 1630279) (lf 1630279)) (node (lf 16846315731) (lf 12617973820) (lf 16846315731) (lf 16846315731)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 13691805772) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 7600977398250670227520) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613973) (lf 111059801817096) (lf 1613973) (lf 1613973)) (lf 2105591)) (node (node (lf 112710479093899) (lf 100065222246416) (lf 112710479093899) (lf 112710479093899)) (node (lf 16443220153) (lf 945860934504169484) (lf 16443220153) (lf 16443220153)) (node (lf 1892515) (lf 107762072190996) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 1243008891726479364) (lf 864776894657396764) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685107357) (lf 1004411580500721714) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930637) (lf 97867675353126) (lf 68727060930637) (lf 68727060930637)) (lf 3490127)) (node (node (lf 516129) (lf 927853678659469352) (lf 516129) (lf 516129)) (node (lf 15637979273) (lf 122609640112210) (lf 15637979273) (lf 15637979273)) (node (lf 2072821) (lf 12348915804) (lf 2072821) (lf 2072821)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 927853679867445324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 828752500785184780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067521)) (node (node (lf 5301723143) (lf 9298023783451228373008) (lf 5301723143) (lf 5301723143)) (node (lf 11437512784544503578646) (lf 14966489108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778560549) (lf 6936723459416915230756) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 12282159239) (lf 8855274910680699322396) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 14966784108) (lf 1581121) (lf 1581121)) (node (lf 16175194347) (lf 11140956198) (lf 16175194347) (lf 16175194347)) (lf 3539291)) (node (node (lf 1826959) (lf 12214599734) (lf 1826959) (lf 1826959)) (node (lf 8043708269824413548682) (lf 6051198663690790535176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1693423836756623476) (lf 1044938474891575356) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 107212048089104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780749122306076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 13691191372) (lf 1351843) (lf 1351843)) (node (lf 13758972044) (lf 91268592222216) (lf 13758972044) (lf 13758972044)) (node (lf 68727732084845) (lf 13556744266) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1138699) (lf 119859854393430) (lf 1138699) (lf 1138699)) (node (lf 16174669969) (lf 138546787582048) (lf 16174669969) (lf 16174669969)) (node (lf 1826911) (lf 115458116829196) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 9731956873) (lf 100059182333976) (lf 9731956873) (lf 9731956873)) (node (lf 33539064487963) (lf 14966620196) (lf 33539064487963) (lf 33539064487963)) (node (lf 16577781959) (lf 7231970443788607258660) (lf 16577781959) (lf 16577781959)) (lf 3277117)) (node (node (lf 12550627467) (lf 981870488727535644) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 122608700719172) (lf 1613893) (lf 1613893)) (node (lf 1990771) (lf 1098971775352143914) (lf 1990771) (lf 1990771)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 11678277678) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137479) (lf 16912449656) (lf 56628540137479) (lf 56628540137479)) (node (lf 12470512451469747699730) (lf 1098979473275912200) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1153060609606975676)) (node (node (lf 7453250302387237781643) (lf 702640709391581200) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090995) (lf 945860934235734024) (lf 12685090995) (lf 12685090995)) (node (lf 942183) (lf 7231925398996240449556) (lf 942183) (lf 942183)) (lf 3490073)) (node (node (lf 14161207443) (lf 1135012667535654936) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 122607895920682) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449976939) (lf 127554355527716) (lf 7449976939) (lf 7449976939)) (lf 3211591)) (node (node (lf 103914386186381) (lf 983080) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504384708614) (lf 14966997074) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007157) (lf 13154844740) (lf 2007157) (lf 2007157)) (lf 3228021))) (node (node (node (lf 13221798021) (lf 1597526) (lf 13221798021) (lf 13221798021)) (node (lf 1333122667058085924) (lf 9298077853035035983936) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 65426781003847) (lf 9127690248) (lf 65426781003847) (lf 65426781003847)) (lf 2056439)) (node (node (lf 112710479093893) (lf 113259361976336) (lf 112710479093893) (lf 112710479093893)) (node (lf 12684927125) (lf 1004393986301149204) (lf 12684927125) (lf 12684927125)) (node (lf 1990851) (lf 111060607123476) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 10537312389) (lf 1134992876326158364) (lf 10537312389) (lf 10537312389)) (node (lf 139101174472861) (lf 1004418177570586674) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314408012) (lf 101166210711590) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227987)) (node (node (lf 1319067) (lf 119853210615848) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 134155384815708) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147495) (lf 7453367414664683094076) (lf 8121147495) (lf 8121147495)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 107214866661434) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 981896877006602316) (lf 61026049810447) (lf 61026049810447)) (node (lf 1126021967331868826) (lf 8560036924712169029644) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8657969249)) (node (node (lf 11745239183) (lf 981863890047156240) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 122605479362580) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369543845) (lf 747687705345048612) (lf 15369543845) (lf 15369543845)) (lf 3227955)) (node (node (lf 10330320810210796666888) (lf 8043645193033766928412) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806492703664705601568) (lf 12617244732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943823) (lf 97867943788586) (lf 16040943823) (lf 16040943823)) (lf 3293533)) (node (node (lf 4362346525) (lf 12483035194) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 81372987424776) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 891820485607211076) (lf 2056315) (lf 2056315)) (lf 286744)))) (node (node (node (node (lf 1335429) (lf 981891931620196380) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 786518) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 6936741458422261956616) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926889558125) (lf 1098989367538188362) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2885804043) (lf 119859854442586) (lf 2885804043) (lf 2885804043)) (node (lf 16107552912) (lf 107764958093380) (lf 16107552912) (lf 16107552912)) (node (lf 778319) (lf 134149814779916) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 10805715081) (lf 13825064984) (lf 10805715081) (lf 10805715081)) (node (lf 94905178124558541550665754) (lf 1099000915631702052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 7748479277853414228004) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 1286173) (lf 9298239962830412316700) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 13288333382) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679219) (lf 8560136024794692288562) (lf 7852679219) (lf 7852679219)) (lf 3244397))) (node (node (node (lf 2483134469) (lf 13087752250) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 864793389479493690) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970752647314) (lf 8560136001704948105224) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 140754468896956)) (node (node (lf 42333143965709) (lf 702640713149677584) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685041829) (lf 860268902083624972) (lf 12685041829) (lf 12685041829)) (node (lf 1892581) (lf 12349243412) (lf 1892581) (lf 1892581)) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 119853210615832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 14966669354) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 1044925280752042020) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 6936696433977169445004) (lf 837769590141796392) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630405) (lf 15570108511) (lf 1630405) (lf 1630405)) (node (lf 13724936103172250681444) (lf 107764488437828) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1597536) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 981890278326222912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 1044909887589253128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1958111)) (node (node (lf 918820095555379338) (lf 131951059927056) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 846777896962130068) (lf 846758098034458644) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 7852597349) (lf 127553281785876) (lf 7852597349) (lf 7852597349)) (lf 3260711)) (node (node (lf 1237015) (lf 10469769244) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 107764958822468) (lf 532543) (lf 532543)) (node (lf 7584211051) (lf 103365233573926) (lf 7584211051) (lf 7584211051)) (lf 3359063)) (node (node (lf 1826977) (lf 131949449314344) (lf 1826977) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 6051162634893771505672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896951) (lf 108864268189756) (lf 7986896951) (lf 7986896951)) (lf 3473791))) (node (node (node (lf 22541666164743) (lf 918839888039215168) (lf 22541666164743) (lf 22541666164743)) (node (lf 11142328850567594819598) (lf 113256140816462) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057755) (lf 882806691430170636) (lf 68725987057755) (lf 68725987057755)) (lf 17249050817)) (node (node (lf 11745222791) (lf 1134986279256850448) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 1004393987374891044) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274567) (lf 93469494558756) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 1261025489527668744) (lf 9298023790048298139676) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 17248559293) (lf 103360469106748) (lf 17248559293) (lf 17248559293)) (node (lf 16040714415) (lf 103365502009386) (lf 16040714415) (lf 16040714415)) (lf 3440993)) (node (node (lf 6509830169) (lf 113262583201856) (lf 6509830169) (lf 6509830169)) (node (lf 59929625469003) (lf 6272631650169745866760) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255135803) (lf 13154091076) (lf 8255135803) (lf 8255135803)) (lf 107214597963800))))) (node (node (node (node (node (lf 155653) (lf 131954482479128) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 12885884992) (lf 12953329821) (lf 12953329821)) (node (lf 59928551661581) (lf 738665111853760520) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315739) (lf 1044942872938086468) (lf 16846315739) (lf 16846315739))) (node (node (lf 9740061023700435124228) (lf 112163272966220) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 119853210615894) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057741) (lf 107761535320076) (lf 68725987057741) (lf 68725987057741)) (lf 3219847)) (node (node (lf 18143082815497) (lf 918820090991050776) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 860290893927120932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 882806693040783396) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 6107389979) (lf 8855355975473992138780) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 13154902084) (lf 581699) (lf 581699)) (node (lf 1657386792662171752) (lf 9002893906963499352106) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162467))) (node (node (node (lf 1597575) (lf 107212853674012) (lf 1597575) (lf 1597575)) (node (lf 1315106069256880132) (lf 14630715482) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 97865662087176) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329235005) (lf 884828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10403029131) (lf 138549404860512) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 105015709597704) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12987084341976450695200) (lf 90169885884436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522833)) (node (node (lf 5570207763) (lf 983064) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 12819152934) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642281) (lf 8560172045895129923620) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 51129237020685) (lf 12885426216) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613957) (lf 13556768842) (lf 1613957) (lf 1613957)) (node (lf 16443662515) (lf 11946262578) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 13690830883) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1135009369001033786) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161584277) (lf 882780299929878536) (lf 14161584277) (lf 14161584277)) (lf 974959)) (node (node (lf 9887797112474236461060) (lf 918813493921382416) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16443138197) (lf 12818939916) (lf 16443138197) (lf 16443138197)) (node (lf 1925351) (lf 7748479269057321205780) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 10182728842672787832836) (lf 10469310492) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423205656265465884) (lf 105015709941810) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1126030764498567338) (lf 8560054953404329705510) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408207)) (node (node (lf 846764701413179532) (lf 918839882200645672) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15637995657) (lf 16375513183) (lf 15637995657) (lf 15637995657)) (node (lf 16980549875) (lf 15570763880) (lf 16980549875) (lf 16980549875)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1335416) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422562) (lf 9298239982621621616704) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 67626072694811) (lf 7231790286609372577804) (lf 67626072694811) (lf 67626072694811)) (lf 8658067577)) (node (node (lf 3154255887) (lf 7527136352371890192400) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675520786580) (lf 1004413777510744084) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 7315693605) (lf 6272640672762163413028) (lf 7315693605) (lf 7315693605)) (lf 3195179)) (node (node (lf 5838659603) (lf 7527091322972686172188) (lf 5838659603) (lf 5838659603)) (node (lf 1564859) (lf 122609640865874) (lf 1564859) (lf 1564859)) (node (lf 7449927727) (lf 9002893904764476096550) (lf 7449927727) (lf 7449927727)) (lf 3359067)) (node (node (lf 1237135) (lf 138550143057966) (lf 1237135) (lf 1237135)) (node (lf 120410282221707) (lf 76974940848136) (lf 120410282221707) (lf 120410282221707)) (node (lf 135805928259766) (lf 134153036005436) (lf 135805928259766) (lf 135805928259766)) (lf 13087408144)))) (node (node (node (node (lf 155659) (lf 13087506460) (lf 155659) (lf 155659)) (node (lf 319523) (lf 119860458373196) (lf 319523) (lf 319523)) (node (lf 13758972100) (lf 828753600028393480) (lf 13758972100) (lf 13758972100)) (node (lf 16846119099) (lf 13288308806) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731907719) (lf 1135019269370642508) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959233624260750) (lf 1135026961187078234) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492374438441861196) (lf 9002893890470824935436) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3318163)) (node (node (lf 1224996691971784712) (lf 1080949679992307736) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12886417590) (lf 1004413778584485924) (lf 12886417590) (lf 12886417590)) (node (lf 15638257831) (lf 1044936279626416164) (lf 15638257831) (lf 15638257831)) (lf 3522875)) (node (node (lf 14698127515) (lf 85768350122012) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1004418178778546244) (lf 1630403) (lf 1630403)) (node (lf 16175194345) (lf 127554758180906) (lf 16175194345) (lf 16175194345)) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 548904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 16912449632) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 101164197314568) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672121417788) (lf 16375513196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11476885643) (lf 864770297587499024) (lf 11476885643) (lf 11476885643)) (node (lf 16308953267) (lf 1004410478170505224) (lf 16308953267) (lf 16308953267)) (node (lf 942181) (lf 8560036929110215540756) (lf 942181) (lf 942181)) (lf 3326229)) (node (node (lf 12013707411) (lf 918839882200645656) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 1044926379995160614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16175145189) (lf 111061680865316) (lf 16175145189) (lf 16175145189)) (lf 3293509)) (node (node (lf 85837127663781805736280084) (lf 14630469672) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504854511682) (lf 1099000918181838922) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846315699) (lf 103366441795644) (lf 16846315699) (lf 16846315699)) (lf 3506545))) (node (node (node (lf 11074117765) (lf 13825761358) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 8043699256020504772672) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007189) (lf 115457848393736) (lf 2007189) (lf 2007189)) (lf 2105583)) (node (node (lf 86321394720901) (lf 102264245534736) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416491669) (lf 1004418175020449804) (lf 12416491669) (lf 12416491669)) (node (lf 1990891) (lf 882786896999645204) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 1243008891927830532) (lf 918820090991149084) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16980091067) (lf 12819251250) (lf 16980091067) (lf 16980091067)) (node (lf 110016824881924623630630988) (lf 882806693175001126) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3539279)) (node (node (lf 221207) (lf 112156629106728) (lf 221207) (lf 221207)) (node (lf 1908873) (lf 122609640243282) (lf 1908873) (lf 1908873)) (node (lf 2007269) (lf 134152767570012) (lf 2007269) (lf 2007269)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 878301994572759086) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 981896874993303628) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 90169349013516) (lf 120410684874907) (lf 120410684874907)) (lf 8658034801)) (node (node (lf 5301985295) (lf 918813495263854608) (lf 5301985295) (lf 5301985295)) (node (lf 11437512784544503480342) (lf 1004418175557320724) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16443580645) (lf 7231871364596804927524) (lf 16443580645) (lf 16443580645)) (lf 3457327)) (node (node (lf 100065692762246) (lf 837755300651417628) (lf 100065692762246) (lf 100065692762246)) (node (lf 1441187619047702560) (lf 134153237889140) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16175194343) (lf 1044926379995136038) (lf 16175194343) (lf 16175194343)) (lf 3178845)) (node (node (lf 8191210140627507527822) (lf 131953610063926) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634004080183119200394) (lf 6124985639985762959368) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1693419988264583272) (lf 9003056046445689634876) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1080971122617221136)))) (node (node (node (node (lf 1106053) (lf 918841536836894748) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 138552156323916) (lf 1368227) (lf 1368227)) (node (lf 112713499443340) (lf 747672311108517896) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727732084797) (lf 127556905664586) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1006739467) (lf 131954482479190) (lf 1006739467) (lf 1006739467)) (node (lf 16174817425) (lf 1135039055815180400) (lf 16174817425) (lf 16174817425)) (node (lf 794719) (lf 9395994636) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 88520417976457) (lf 12482723864) (lf 88520417976457) (lf 88520417976457)) (node (lf 33539064422427) (lf 1004418176631062564) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577781927) (lf 7305757420083579682852) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 14698111115) (lf 9298140883638609985564) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259950268482) (lf 1098986074036666436) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7986913395) (lf 882806693980307506) (lf 7986913395) (lf 7986913395)) (lf 3342697))) (node (node (node (lf 2483101701) (lf 13087653934) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 9298023799943902789678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12470512453668770955282) (lf 7231970428395444469768) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1153060609606975676)) (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (node (lf 12416606373) (lf 122604674187272) (lf 12416606373) (lf 12416606373)) (node (lf 942187) (lf 97866467393556) (lf 942187) (lf 942187)) (lf 3522841)) (node (node (lf 12013756563) (lf 981896874993221656) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 1004410480452206634) (lf 1548349) (lf 1548349)) (node (lf 7315742795) (lf 11006738468) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 88521223348365) (lf 16912449576) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 753727) (lf 15503843527) (lf 15503843527)) (node (lf 68727597867123) (lf 945863686236028996) (lf 68727597867123) (lf 68727597867123)) (lf 3277173))) (node (node (node (lf 7231862348606289805445) (lf 14631067738) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 9298086860234290741312) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 134149546344456) (lf 47834326425623) (lf 47834326425623)) (lf 2056431)) (node (node (lf 702640716170477700) (lf 9664380944) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443220133) (lf 1004396185324437524) (lf 16443220133) (lf 16443220133)) (node (lf 1990819) (lf 909808494763917332) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 10537312389) (lf 105563585773596) (lf 10537312389) (lf 10537312389)) (node (lf 16980091037) (lf 105015306584114) (lf 16980091037) (lf 16980091037)) (node (lf 13429788191944845590604) (lf 1098979475289178150) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277139)) (node (node (lf 1319063) (lf 131948912312360) (lf 1319063) (lf 1319063)) (node (lf 58829979623499) (lf 134153237332076) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 107764756545596) (lf 8121147479) (lf 8121147479)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 981891933633462330) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 9298140910026889052236) (lf 61026049777679) (lf 61026049777679)) (node (lf 1126021967331803290) (lf 7231889365801174908940) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8657969217)) (node (node (lf 13892722831) (lf 981863891657768976) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 105013293449236) (lf 135802102669479) (lf 135802102669479)) (node (lf 1099005867796758692) (lf 9002758795676143108132) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3277107)) (node (node (lf 1261025489527685140) (lf 864776896805077020) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1441222253865320480) (lf 14966816828) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040943791) (lf 882806693443436586) (lf 16040943791) (lf 16040943791)) (lf 3318163)) (node (node (lf 6509830173) (lf 131953878499386) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688581) (lf 666607517815701512) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389615731) (lf 111063828348996) (lf 8389615731) (lf 8389615731)) (lf 1335320)))) (node (node (node (node (lf 1597573) (lf 89620667432988) (lf 1597573) (lf 1597573)) (node (lf 1315073083908046852) (lf 16107044950) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12322920488879339945998) (lf 7231889363602151653384) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926889558077) (lf 14093615186) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5033287691) (lf 1080983768276009050) (lf 5033287691) (lf 5033287691)) (node (lf 131954281660560) (lf 860268901815189512) (lf 131954281660560) (lf 131954281660560)) (node (lf 1827035) (lf 1044912086343974924) (lf 1827035) (lf 1827035)) (lf 3326221)) (node (node (lf 720655664502898824) (lf 704536) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550600218) (lf 1004400584578973734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642343) (lf 846766896073637924) (lf 66528037642343) (lf 66528037642343)) (lf 3473729)) (node (node (lf 15944730714125) (lf 1134992876326813724) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 14966898758) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255332403) (lf 107764085456946) (lf 8255332403) (lf 8255332403)) (lf 3260781))) (node (node (node (lf 4630618117) (lf 12885426211) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 8855301948771138011194) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728709) (lf 846751503984590856) (lf 1728709) (lf 1728709)) (lf 1056887)) (node (node (lf 9887580933094851559428) (lf 9297861653864642740240) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685041813) (lf 1004392886252634124) (lf 12685041813) (lf 12685041813)) (node (lf 1925349) (lf 101165002620948) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 1220629) (lf 1135026961187029016) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 1004418177033715754) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 9003056033251550101540) (lf 16040943787) (lf 16040943787)) (lf 3260747)) (node (node (lf 720662262378037388) (lf 927841584031383592) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15637995717) (lf 15571083368) (lf 15637995717) (lf 15637995717)) (node (lf 1675407239156768882) (lf 13289062470) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3375481))) (node (node (node (lf 4764803079) (lf 16107044899) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 9298140903429819285568) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 9003056017858387312648) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1958079)) (node (node (lf 918820095354028164) (lf 9664659472) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098981675520901284) (lf 860290892853379092) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 7047258181) (lf 9932996628) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 1677910035) (lf 131951865233436) (lf 1677910035) (lf 1677910035)) (node (lf 516155) (lf 1507391) (lf 516155) (lf 516155)) (node (lf 7584211047) (lf 846767995585265702) (lf 7584211047) (lf 7584211047)) (lf 3408215)) (node (node (lf 1269911) (lf 105564793733166) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 6124949611188743929864) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986798647) (lf 909830484996472892) (lf 7986798647) (lf 7986798647)) (lf 3506559))) (node (node (node (lf 13745036271621) (lf 981890282822516800) (lf 13745036271621) (lf 13745036271621)) (node (lf 91277957943849737030778894) (lf 1135020364117229646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555816989) (lf 12349177868) (lf 53332555816989) (lf 53332555816989)) (lf 17248952513)) (node (node (lf 13892706439) (lf 1134986279257047056) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 1004396186398179364) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047274535) (lf 8560054952304818077732) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 1269787) (lf 7600977378459460927516) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 1099000917242314812) (lf 12953526433) (lf 12953526433)) (node (lf 8855513644349823500462) (lf 8560136020396645777450) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761)) (node (node (lf 4362346513) (lf 12885606464) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688525) (lf 828752500516749320) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980599027) (lf 127556503011396) (lf 16980599027) (lf 16980599027)) (lf 107214866432024))))) (node (node (node (node (node (lf 286725) (lf 13087211544) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 138551351017536) (lf 12953329809) (lf 12953329809)) (node (lf 59929625468941) (lf 738665112927502344) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315707) (lf 9003056050843736145988) (lf 16846315707) (lf 16846315707))) (node (node (lf 9740061028098481635332) (lf 981896882039767116) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040452263) (lf 1135026961187029078) (lf 16040452263) (lf 16040452263)) (node (lf 53332555702301) (lf 882782498953134092) (lf 53332555702301) (lf 53332555702301)) (lf 3260675)) (node (node (lf 10035172900632860393480) (lf 85767678558232) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 1004406082002976804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040927463) (lf 12349374500) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 10537361555) (lf 918820093944234012) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 13154115652) (lf 614467) (lf 614467)) (node (lf 1657395039200723052) (lf 891806191956049962) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3260771))) (node (node (node (lf 1204363) (lf 1135014318951071772) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 138553095848026) (lf 15369281669) (lf 15369281669)) (node (lf 1071978770998018190) (lf 801715507710803976) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792364093) (lf 16375513180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11476770955) (lf 138551552344160) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 860290892048072712) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12987084341976450695200) (lf 738671708923527188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178773)) (node (node (lf 5570453523) (lf 16912449560) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 14966636582) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282160193960349040680) (lf 882795694166409252) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195205)) (node (node (lf 51131384569877) (lf 13690830888) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369609413) (lf 14966931530) (lf 15369609413) (lf 15369609413)) (node (lf 16577880275) (lf 134152364916786) (lf 16577880275) (lf 16577880275)) (lf 3375473))) (node (node (node (lf 10000343173) (lf 13691543628) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9298239979323086733370) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443400341) (lf 8560172030501967134728) (lf 16443400341) (lf 16443400341)) (lf 115457138689183988937637950)) (node (node (lf 86321394720907) (lf 79171279978512) (lf 86321394720907) (lf 86321394720907)) (node (lf 12685090981) (lf 9396019212) (lf 12685090981) (lf 12685090981)) (node (lf 1990887) (lf 846758099980615700) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 1243008891927830546) (lf 819740897712603164) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12953559227) (lf 860290894866645042) (lf 12953559227) (lf 12953559227)) (node (lf 68727060930667) (lf 765703203366191142) (lf 68727060930667) (lf 68727060930667)) (lf 3440975)) (node (node (lf 270359) (lf 105559559241768) (lf 270359) (lf 270359)) (node (lf 1908933) (lf 16376389748) (lf 1908933) (lf 1908933)) (node (lf 2007283) (lf 1507436) (lf 2007283) (lf 2007283)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1597560) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 1135012667536113728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 104576584825608357357961290) (lf 81373255860236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8658067569)) (node (node (lf 5301739535) (lf 8043645186436697161744) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 12819005460) (lf 1499191) (lf 1499191)) (node (lf 7852564549) (lf 6567788577942053109796) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 5838921751) (lf 7527109337371195686940) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 12819300444) (lf 1564855) (lf 1564855)) (node (lf 7449731119) (lf 108862791794726) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 1826967) (lf 112162400469046) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 630578720796672008) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528440393833) (lf 945859282015502396) (lf 66528440393833) (lf 66528440393833)) (lf 878297594512916496)))) (node (node (node (node (lf 548875) (lf 878297595318222876) (lf 548875) (lf 548875)) (node (lf 352291) (lf 13690994764) (lf 352291) (lf 352291)) (node (lf 112713499443340) (lf 6936723444023752441864) (lf 112713499443340) (lf 112713499443340)) (node (lf 9298289549712696230074) (lf 13288439878) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731907717) (lf 113262784593998) (lf 9731907717) (lf 9731907717)) (node (lf 12953444497) (lf 1135026961187274842) (lf 12953444497) (lf 12953444497)) (node (lf 12839366271999406604316) (lf 111060070252556) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3326211)) (node (node (lf 1224996691971768328) (lf 1134992876326060056) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1531963) (lf 11006369828) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 101166076493860) (lf 16040911047) (lf 16040911047)) (lf 3178813)) (node (node (lf 12550627475) (lf 1134992876326535196) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 122608700588100) (lf 1663171) (lf 1663171)) (node (lf 17248952553) (lf 11409391658) (lf 17248952553) (lf 17248952553)) (lf 3211625))) (node (node (node (lf 1089541) (lf 107214061027368) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 16107110512) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668972421186) (lf 1044936277747367944) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 114852675792886373586534460) (lf 1099005860212703324) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13624369291) (lf 79171279847440) (lf 13624369291) (lf 13624369291)) (node (lf 16308986035) (lf 12818907144) (lf 16308986035) (lf 16308986035)) (node (lf 827459) (lf 93468420816916) (lf 827459) (lf 827459)) (lf 3375385)) (node (node (lf 14161191059) (lf 105559559241752) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 122606687453222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131957033582820) (lf 115459727441956) (lf 131957033582820) (lf 131957033582820)) (lf 3342661)) (node (node (lf 85837127663781805736280076) (lf 786472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027664488512300269574) (lf 14094426194) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16309182643) (lf 103366441926716) (lf 16309182643) (lf 16309182643)) (lf 3539313))) (node (node (node (lf 13221601413) (lf 13826023502) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 918839883542921280) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443285653) (lf 9127559176) (lf 16443285653) (lf 16443285653)) (lf 2105567)) (node (node (lf 112709673787525) (lf 105562780467216) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443187365) (lf 1098983321835044876) (lf 16443187365) (lf 16443187365)) (node (lf 1925315) (lf 882786898073387028) (lf 1925315) (lf 1925315)) (lf 3227941)) (node (node (lf 10537312403) (lf 85767678656540) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 11946156082) (lf 12953559197) (lf 12953559197)) (node (lf 13429788193594314408036) (lf 12349390886) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 188431) (lf 1135019264605519912) (lf 188431) (lf 188431)) (node (lf 127556637982856) (lf 1098993770618060882) (lf 127556637982856) (lf 127556637982856)) (node (lf 2023543) (lf 127555697737832) (lf 2023543) (lf 2023543)) (lf 3506557))) (node (node (node (lf 11208417415) (lf 1135014320159031342) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 112156629188684) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126021967331868874) (lf 8560027917512914272268) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8658034785)) (node (node (lf 9731956875) (lf 79171280355344) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 81370034987028) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638241445) (lf 91270471270436) (lf 15638241445) (lf 15638241445)) (lf 3506479)) (node (node (lf 13745439023113) (lf 7527136358968959959068) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441222253865320508) (lf 1004410481660166204) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16175194319) (lf 1044926380263669798) (lf 16175194319) (lf 16175194319)) (lf 3244381)) (node (node (lf 2214830105) (lf 105565599039546) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 6936642379230459625480) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1693423836756623464) (lf 108864805060676) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 107212048367632)))) (node (node (node (node (lf 1138821) (lf 927848736091652124) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 13825212494) (lf 1400995) (lf 1400995)) (node (lf 13758922892) (lf 747672312182259720) (lf 13758922892) (lf 13758922892)) (node (lf 68727732019293) (lf 13556875338) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2885787659) (lf 138551552344150) (lf 2885787659) (lf 2885787659)) (node (lf 12886327440) (lf 105012488036360) (lf 12886327440) (lf 12886327440)) (node (lf 778331) (lf 127552744914956) (lf 778331) (lf 778331)) (lf 3178765)) (node (node (lf 9731940489) (lf 12885426200) (lf 9731940489) (lf 9731940489)) (node (lf 67624059232299) (lf 122606553104420) (lf 67624059232299) (lf 67624059232299)) (node (lf 15503777959) (lf 7453331372673524531236) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 14698373275) (lf 85769960816668) (lf 14698373275) (lf 14698373275)) (node (lf 1459208065340948484) (lf 1099000917779185732) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 8255348851) (lf 12349489202) (lf 8255348851) (lf 8255348851)) (lf 3178861))) (node (node (node (lf 4630585349) (lf 12215148598) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 7527136373262611120182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309248211) (lf 103363220307976) (lf 16309248211) (lf 16309248211)) (lf 140754468946108)) (node (node (lf 15944059559947) (lf 702640712478588944) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416606357) (lf 1098983321566609416) (lf 12416606357) (lf 12416606357)) (node (lf 876611) (lf 7748434233061047418900) (lf 876611) (lf 876611)) (lf 3375389)) (node (node (lf 14161240211) (lf 112156629106712) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 12819185706) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742763) (lf 134151425392676) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 103914654638221) (lf 819750793317302312) (lf 103914654638221) (lf 103914654638221)) (node (lf 13893165191) (lf 778332) (lf 13893165191) (lf 13893165191)) (node (lf 68727597867109) (lf 107764488306756) (lf 68727597867109) (lf 68727597867109)) (lf 3309941))) (node (node (node (lf 1105927) (lf 14631329882) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 105559559422016) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248672326) (lf 1044909887320719368) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2056415)) (node (node (lf 7526974222789667537028) (lf 119856431841296) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443220117) (lf 860285395295158292) (lf 16443220117) (lf 16443220117)) (node (lf 8929278100447367282850) (lf 909808495837659156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 1286293) (lf 112160655638556) (lf 1286293) (lf 1286293)) (node (lf 1135012671898730652) (lf 1099000916571226162) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429788193594314358860) (lf 7231970444888118886438) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3293523)) (node (node (lf 1319055) (lf 8053850152) (lf 1319055) (lf 1319055)) (node (lf 58829040082955) (lf 134155384815724) (lf 58829040082955) (lf 58829040082955)) (node (lf 8121147447) (lf 882808887232200764) (lf 8121147447) (lf 8121147447)) (lf 3408255))) (node (node (node (lf 1122313) (lf 107214866939962) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852390) (lf 112158239883340) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956382669815962) (lf 9002776796880513089548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657838145)) (node (node (lf 11745222795) (lf 9298140877041540218896) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 122605479493652) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892455) (lf 6936741473815424745508) (lf 1892455) (lf 1892455)) (lf 3309875)) (node (node (lf 1261021641035644936) (lf 8855301932278463594524) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559225) (lf 945860937725395004) (lf 12953559225) (lf 12953559225)) (node (lf 16040911055) (lf 12349423658) (lf 16040911055) (lf 16040911055)) (lf 3375457)) (node (node (lf 2214797329) (lf 138550948364346) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 8559955857719852957704) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389615707) (lf 909834884116725828) (lf 8389615707) (lf 8389615707)) (lf 1597464)))) (node (node (node (node (lf 1138823) (lf 107212853477404) (lf 1138823) (lf 1138823)) (node (lf 1315106069458231330) (lf 16912449622) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12322920488879339913230) (lf 93467615510536) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926889492573) (lf 14093746258) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2885902347) (lf 119859854639194) (lf 2885902347) (lf 2885902347)) (node (lf 131954281660560) (lf 666607518017028104) (lf 131954281660560) (lf 131954281660560)) (node (lf 1827023) (lf 76973062455308) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 1204243) (lf 14630469656) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 1004406082137194534) (lf 103916399648939) (lf 103916399648939)) (node (lf 66527500754985) (lf 8560136017098110894116) (lf 66527500754985) (lf 66527500754985)) (lf 3506497)) (node (node (lf 33537051025429) (lf 11677319208) (lf 33537051025429) (lf 33537051025429)) (node (lf 1679557) (lf 122608834805830) (lf 1679557) (lf 1679557)) (node (lf 7718199347) (lf 8560172053591711318066) (lf 7718199347) (lf 7718199347)) (lf 3309933))) (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 864793391090106426) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2007251) (lf 9002857859474782650376) (lf 2007251) (lf 2007251)) (lf 1056879)) (node (node (lf 9887797105876965343236) (lf 9664004112) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16443220147) (lf 105015709630476) (lf 16443220147) (lf 16443220147)) (node (lf 1990885) (lf 7305757411287486660628) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 15944596496403) (lf 131948912312344) (lf 15944596496403) (lf 15944596496403)) (node (lf 1423172670715281436) (lf 105014769713194) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16846250187) (lf 1098968476817391652) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 846764701413228692) (lf 864793387331960872) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13356277897) (lf 884831) (lf 13356277897) (lf 13356277897)) (node (lf 1675405039932162148) (lf 13557497930) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3424633))) (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (node (lf 102816082649227) (lf 1080969471202164800) (lf 102816082649227) (lf 102816082649227)) (node (lf 1794139) (lf 1098953083654602760) (lf 1794139) (lf 1794139)) (lf 1827007)) (node (node (lf 918820095555379332) (lf 138548129792016) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1098981675520901268) (lf 882810540257738772) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 7047258149) (lf 134150351650836) (lf 7047258149) (lf 7047258149)) (lf 3424553)) (node (node (lf 1677910023) (lf 10469965852) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 1564856) (lf 516151) (lf 516151)) (node (lf 7584211023) (lf 8560136018197622521894) (lf 7584211023) (lf 7584211023)) (lf 3424599)) (node (node (lf 1269903) (lf 112161863598126) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 828739306377019400) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986667575) (lf 12617220156) (lf 7986667575) (lf 7986667575)) (lf 3539327))) (node (node (node (lf 22541666164741) (lf 105564055797824) (lf 22541666164741) (lf 22541666164741)) (node (lf 11745452199) (lf 981897974907617358) (lf 11745452199) (lf 11745452199)) (node (lf 68725718605901) (lf 1044936278015803404) (lf 68725718605901) (lf 68725718605901)) (lf 141304157569216)) (node (node (lf 13892968591) (lf 10469212184) (lf 13892968591) (lf 13892968591)) (node (lf 135801968320663) (lf 1004400584444756004) (lf 135801968320663) (lf 135801968320663)) (node (lf 7449927751) (lf 828760198977306660) (lf 7449927751) (lf 7449927751)) (lf 3473719)) (node (node (lf 3959660571) (lf 918820091662532636) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 1004411581708681284) (lf 17248559289) (lf 17248559289)) (node (lf 1974385) (lf 107763548586026) (lf 1974385) (lf 1974385)) (lf 3490145)) (node (node (lf 6509830161) (lf 119859653066816) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710733) (lf 6936714436824497684488) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980599019) (lf 13154222148) (lf 16980599019) (lf 16980599019)) (lf 10939449368))))))
set_option maxRecDepth 524288 in
private def p22728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7418e4469892e11a222bc49908ad116e24c845a88b3126422c445d8932117220fc49b083d0f661c383d887bb0e1c1ee4435871210d2252c4950949128624a84a0894712542514f0d842e3c32783c2011e0d2f9e1b28be69ddf0d8c7774ef38caa3bca77dc2171df5129e0ff84a69d3b19dc74e4ee18a723b8275fc38f1d7d3b061c78ec09d8f16bc7634e6587063992790c4e51cfd3ac61c78eb09d2f0e1474b4eaf893a3aba726c3651c990a361b4828c8853127c2144263842e098a133c21704cd099610b826488df127423743f1871e0fc21f5c38f07d50fa61c783e88847127c2114421893e1082213c49f084d0c0e1b38302860f0d9c183430986ce0c22199c36506650cb61b2832c86570d941954245842a0912120c2150481091e10a824684d3085c134443b872210ea11fc215047d0c061b38300860b0d9c18242b184320ac2135c21704d50ee61c683b887db0e3c1f643ef871e0fba1c0c363070138e62b78e3888ef127423b4473893a11ca238c49d08e111d624e84749c6b0e3c71a4f09871a3c2234bc2170d2d3c7e0ba8f1d8ef61ac63e086b09e3701041cd4f1982963b6c1cd46df8f821b7a78bc7010ec31e043b046fd8f821bf278ac5bf1e270e6c788c72d0f6d3c3e0918efc9e1b0a0405582669e171aac3db4f0980e6145c1dc40fb81f603dc016439b87060e6a783c4950cee1292782c6010c693c0e0bf81ac9e0307d43c181ad0d7f1c8c35f4eff84023a925f3c603065912a624a84a88adb15b42b584d697c31dec3dfc7c10f7d2f665f08be7034e06a45ec4be797ea068c5f34bef8a1a14ba5f0cbef17c2069461c405389e6014a77ec3830082052476d839a9d4b125433b84a51d4a0dca77dc38f0a86135a77cc04b0aad0cbe1b2832e9def01240338090804b007401280909deb00840484ef38c9a18da778c5150a221982152c211054929065288987066e290274dc6791d353bbe33d83809ddb021c3c9c7930d2b1dd434a4eeb842a14341204ee981ca09ea198c36506611a5e2a180b104d102f604b8537017a1a5c77345798af215d426b4ee7841e025c12e4ee589ba0e6a34bce4b0d2d3b8e01e839c9dc3083c050825c873b138c1ce4683880a138c29b8383041e025c01e86828e5b1dd439646ab8eea1aaa76fc58f0b1a198276ece991db71cbc356c7150d59014e02982288c1f1314263860e9c77145c71d4ed98cf618da76bc56106c2039413c43718cd60dc2253c4950ce6129a76ac4e1006a39da769c4e10c461552768c4e50a6e083c04b8e7f04b63b3e72586ca9d9b028412d46f18f8e1bc2765ca0f0a9628b26a6cd4d04923412694cd2909d213947044d299a4e13846944ec99d9237fc2738e2c9d9313842718e009d8f04e421d42eb86be0baa349c6930e4d3a761ad8e9c873300dc1cc4ec5871a01b407f83b89d87083c1088d729d8302a41f54ebf831a06241f546eb8faa1baa0ecc1d903d2047275ec7790d731f3435c45fd8bfe17f426b40df88fa283206dc0db002e037a121c21504853ac605483ec9c77085471d43f987f237fc7588df487f33af41fc83f719313af670b8405191d3aee1248d349d73310c62983f718953ade276852e9d6b180431b4eb3830211aa758c3ff07ee3212212c49f01fe1092757c605086e11ca756cc4318a610145f24eab9d5637fc2018c989d5710042038c849d53325471284051bf53a9e24a82011d3a129c752c71f0eff1e043bf4ea389de3a8602682289d3f0d7c74ec20106e9182e1b2860b1d3715ac33041c5893a0d9430686608387070c0e981c49d0712e474185549d33048c0a5422389be088a74bc50500c20eca74ac2491d270884748c0851d1f1b34349c7c90d253a363cd86ce9d171d6c3ea86ae9d13093c1104e878c42101c2aa4e858e621c921cac38307293a0e3cb87c70f093a0631085c09cff082c01d82249cfb14d42a84e7b808a045c06c4e798336052a73bc20b044939d61c1839c9ce714dc2a84e718c4612aa737c3990aaa39b6394879b8f761e6a735c57f053504560db811501a939a626184bd04cd399e31185c08dc7399c37146898d121ed42e0468384ba1b8c341872507391ce639c8e678f8e1c92732c4e700820e72731c1250295398627482249cbf07d40e884a50d821f543bb4e5d8712166409284348d53052c36887a50d51396e39c87c70d2d39660b185d502f217bc72ac6b30f021f0a2abc0a701a9154e1c78e548957155c25585529caf14d41fd85549cab150c05883ec9c9b182c196412b814e09fc1334129825604a40f646d78de21f1c3d8463b9c9a1b5a212c57b084918e631c86490c75394e038802c9ca3127c21247378eea1cda39fc73f0dc51e9e32385890fa61f543d34e4f8f8e1ce2398c6830e6139363e3878c9c971f1c3714007800e000c29b825a8eab1a243aa478f89f60ec2342c6850f1d1bd634486f48e671a143994e4989de08a239fc7c70f2d1b663e486d88d1b1a3439f4e478cda17aa114c213045139163e386d69c871bcc373c7bb0dcd39063be86a18f561a8271fc16b02d200b271ec601031a11ca71dc073048938e624e83df08490dce1ad83729c6f10046274e35831206341f74e3383ae077c0e0422184160882630c06b00de07b21cbc383072d2fae7198beb006200d46304beb9c662fac01d8bd89c6700cc01c803f17b5) (q (ReplayFast.packedGroup 6 0x175422d4fd98daa1b227ebc2a30b660b8a35fc33b0d7d1c0e38187829fab38fc01682ab06093b2e7658a289fa707d40c0847d1e65289e0b085d705d925862ea8fcd0f861dfc3b084a9038e116a4acc959144e11f44b0495988f612244ac4f298a4a3ca27e8c47b121d3f3e0fd81789f9b17542f549e982c2058c4f44133826e04cc0f64995890a121c23c89949f97055c0dd4fc98cde3dde0fd8f769f3303f42b78f989f8f062c1984fbd831a0f8c23a43a981a60ea420b4f759eea3ef40164fa184ce15cc7d04fb58af603fc2134f6982ce3ed279ec2011e7917ee2fd8f689e1b077c78683309f173e2c0854f3183fe3cc40864fc5808a0352766c49502c63b342544fc380b608e27e0c489090a261a7dfc41d0e921df27dec187029e06f278ac4a51e2a18aa3e9c7030fa53eee1c8838f08e13ee60c581be9f6f073c0864fb58bbe0baa7d9c19508e93ebe7d781788e9b1b0c3a64fb188ea077c72846bf82fe17e435f81ae9f5f1ac43604fad809603527d5c1df08e93ea605f8fa78d3a1cba7d2c68b0dd13e5634287269c6703447ca4047838638cc0e0811d008e02347c64ea59d4a0dd27d1ceb301213e862a18e509f3f0edc2114d21987a35841248d208f9b19dc3e64f9d889e18e27cdc75f0ef53e661db84269f2f19e431b4c5198a2300c1258c129f2b070c31c844f082d3e4e3b387788d7b0dcc0d786bd0e3d3e46073810a9f1f3dbc1cd415f8eb61ddc254415d82be057415286f50d0d3dee0bf8f7a9f1b061c0c4802c9ef70cec7bd4f8b8d421b123a2c7670e893e260c3814f037d3c1634e87a0888f3c1422381be9f0f0f4c7c2c567083916a62d486609f07159c13c4f818a523dfe34286cc86e30cf41b8456583e23a0419d85649efb19a42524f7b8bf20c727bcc3730c5a1c663da87188e971d2c3c54f7789523c740bc4f7581a605540de4f738d0a1e627b8c2211edf1b543974f6d8bf60f4c2354f6b86e63a9679681789cbf38fc18347d181da107a2eec1f309123a9223bc60d08ed15962fc817f06ba122433481f5092a1ddc3bc87050d721ed418e831b035a06bc316862b1cbe025c29b859b024602ec2a887971c961bc43c2825b054a17742b287868d7f18b435f87d09ed306142354f67873e10427b2c50d1ec13d8e1ef840c9ec3019c1214f5f8ae216427aec50d04853d6e0b181789eb3063423a4f578abe10727aac0b5082d3d4e0ef811c9ea3060424185f708d53d3e1278c529e9b13947908e619d1a15523e7cf2f0b0d1dae0cb860d08e91ad673087ce8b171ad43b545858b1618fc2c24f4b8cea0dca7a4c39f082d3d1e351871e9e8b08047a1c67706e63d0638f8f3f8efe12a279ec67706e53cee1e085909e731a840864f378f52162279ac0a901b93cce0d78ebd9d7a12923d7c7210f5d3cc6350877d09513cbe3d684a89e5b1acc38f4f2b81c20432794c55f0b111eb63bf87ac9e4f1d0c34f4f258ace09ea352c10d0d4a1622791c7550e553c563da87789dd3129c720810c9dcb03440de4ee38e5a1b1a766c68f0eed3ace031806503d90f960c680d107ca04740de80ef01e205540a7802c87cb06341cf8117011a023c0de840f029e0f940164eab83a21e2a352c6a50f5d3aa62b784269d4f011406a8e9f803e024274dc4e71e293a662b785909d2b17dc3d54e8781ce0432740c6691cdf12242524e618efe1292386c70d0f05397e31584e10c591f7e24a8e5e8fbb0e0c73747db806a3a523ecc4e11d011f5e2748e668fab138474347cd86b63a9a3e5ceab1d511f262028ee28f8f00dc77245ff8bfe3a6a3e0c3611dd10dc61ad8370873b0e0c1ce439987060e623ddc5391d991eae24b8eb28f1f0e143c74781807e39823bac4e91ced088e10582228ed319dc74f4115808a0452391c0411d3104ae10b812a843b082c10e437586b60dd213cc36104f10966107825884bb083c12e425b841e096a1d6c38507590ece1c283b285db0d7c1764239841a08e211bc20d046d08d6106823484f70d8413d43db870e0f6a13ec36104f909de1b08276843f082c10f42a784220a9a1b7c35b06dd0db61ad836c88670e2421943af870a0eba1d8c385076110be1c4842e88630e24218446b892e11aa20ec49b0839119e24b84668d871c8c36147218e461c82386c7230e191c0e39187028dc31c8c37046b58e461ad2352c7230d4907463c081d08d7b1e0435e474b8f021d2a38ac7810ed11a8e3c086a28d671e0435940138e2a004a36ac7150da91a7638a869c8df31c5437c468b8eea1a2a3b9c7750ee51a6e3ba869a8eaf1dd43ab47a98f561ea23a4c7ab0e911bb63d586ec8ebf1f043af47b58f9a1f2a3b3c7cd0ecd1d063e687408e0f1f3438347878faa1e1a347c7d50d1d1d963ea87648eb71f543ad47438faa1d0a382c7d50e091bee3ea86fa8f4b1e943da47718f4a1dc2389c7a50e251dbe3dd876e8e771eec39d47118f761c4234cc7bb0d3115a63e485688f0b1f1c3c246818f8e1a023a7c7c70e9d191e3ed86468fa71f7c32347a38fae191a3c5c7dd0c8d1e263ec86468f0f1f4c32345698f4615a225cc78709711e163c284b88d931e2c25c46c78f1212e20e8c6c703a11b1636281d08d871b240e846c18d860742347c6c103a1004e34780128d171a2c00946878d0e004a340c6810025089610584e104490c6e1ae831a863b) (ReplayFast.packedGroup 6 0x114c20d84191d5503ae00f80d481d303a407586809e6f1efc2f74f0b893a2e12763c6570c9e18c25eac47d12692f3e2018e748c6b172c31a493d9e161702484c909179e24ec244893c979f11f424189409793247c23d8926978703b47c14baf8b9618c25cacb8508a1051676d814497172e2c1ba4b918ce6129c3d6c7ad0b112e2e79b871c8e331c64315412f825e10ea5a2c59b02460e6c392872f0e561bc43568b44970b0e44763462f8cd218ba5bcc60d032e0cc2494c33d067624a25bbc66b0bee3de21acc4e306b12d9e2ce85f9054d2d8e24285eb17c21292484c9091fa2242a5afcf950a4d2d560e98f5296a30c3c1344b4784fe090a59fc09907fa40e259bc6cb1e412c4625a84348eaf1b243ab86f695eb19642c84af1a04e10ba18fc31f04d12b76300846e95af150c1f74a9989fa3f0a54bc6ad029117262e486328e2339dc1a187110d9d28d601d803517c508be09382a7166e39da04ecb11013a2a6454b82e315ae13ac021822f15ba39dc09186cb0da61d3c355872d029639d421f8b7715ea2de2117c04309d639dc369872d1cea1aac36586d515ae2bc42e586f107060da41b181230296069c21f8bc90b3e0a9c152831106760cdc59f822f14692b5e275804315ae2d1c73b86d30d562d440d38b54968b1e9456fc2a70e460cec2e04a9795322c4404e8adf05c213ac0218b5b0da61cb473a8af100862d6c36986ab06ca0d8c5a28b5103362a5a5a8c14b024a10fc5a84b5b89d62d360218e76968b048c27580430d961b4c3a786ab0e5a052c73a843f16c62d9c57ac4810d912b7e5888a99013a2b7a573c67106e62b142f54adf95ce0b2c5a68bc3024613ac0218ade95e32bc42008af495bf39dc2cd8ade966f1bc43654a9995322d6a35ec1f30d792b7e1b283630da61b4435587a50296403c2e04acf8f7e1aea364c1270b3e10d2118d0250f1508be592820d06ca0da4118822f0d921a04298809304d52b2e00682a6958b1c843e246f9854e1be43644ac38de21c3a55fc1f906e92aee338837493ef0cf44fb4ab7841a026c02f80129567167c09387970de20a92555c46108692a5e2e58356813b027454b8b10953b066c06e4a9b8d021a9a54bc2b516bd1dd67228236813b027427584e51721027604e90308b17006401380d88867007c06c43599cea39b42a8409d86b21dd42c58a97008640445738b5f15362ebc11086cb0e9e049404e8599093210ca54dc2b91785027604e822095330d9c1b1830c952f2c941248a971576045c54e4a97964a010c808820d152e2a645658abf05722b3c04e8780952f2c941248a97022e2a9415c8ab6952f2c941248043202239dc08b8a97013a2aca1acc7750b1640445928a9b15862e2c56f803f20622b1404e822104922aaa04ec599024a0e24592820d06b21b2c36986d10e9e1aac3d28433086a398c0a485bf0b8217540b185f7090606040f786650bde39643e1805b0e2a0744340809d08d52b165ca82b916b52aae08b8aaa955f16647334775856e2d6c15b82a3168a010c7c787748b17162c15b8b5e8b172b9c5c2804307062c9427e824b2022083411186cb0da61b44355872d0f4a2abc73287c7175e1d3c09285991cc605243c28433086a17040f7816307aa17dc24087ab0b1605e2557cac5155e402459b4aaf80862c9412582230da61cb43558bd5179e047c1c1814b1cea1f1c0cd83f3155d2f56369872d0d560e0c59284fd06ca0d9c092814b1cea1f1c0cd83f317aa0ac4557c019004e035c08b8aae97ab164c2d28383164a083436587850a6e2f523eac5370fa940e623083dc853b076414e4ff9843e3a367468550964b19743288b251ff1407e06184831cad1e4e04287930a4d390e1888e4289e713cc7504e8f89f6149a10ece8f04392db6313901e968b2db41628b44979f0d941b39011056216945e75037806e0e6c3498084a06b1cdc36350338e4a0e6a39ac6890e6940861b2836706d2099481082628d831bf4360503186d20d8c14b502f834e052a816ce5502e9408e0219022a0570d941b38369047e008415884c7048102fe04b80bea0531a1429350239f1e08827bfcf7f0a4d3cfe29b8784964b408c59247019e7e1c02813c7550e693e0626f8f810445409624d80ed03a1408e1b383691dd54086262801f048d407e2728e771d1a395a80ec0990da61a6c06143ad89f60eb280dc0a10a720f7280cc0990185403e0cd900ea02f068c0a55015867627ba7fcc36906c63fe2809c6d10f4a16ea808c36506ce04e609c85af0561403e3088356a01b1e6c2a74e438006001412e8e43054d402e2788228a0130d941b49002a00f099413184bd002e08a2802cea31ff13c5e04b80c29dcf14dc77345df9e2e177a801c0a704c5400627d805d07653ffe2df8ffd8f4a1b427fdc59b0b7d3fe62c882989fef15842c34ff586ba17e43c346fb8df61c5a7b8c0431ee20e522d4c5ad0b5118b62fc862c843b00fc10e4ff381da3e127dfc1ff01ce3efc2544ff181a23fbe10181c09fdb3a3c1104e5383da04cc72946af8baa058c33781fb02ea1abc359875b0f8611742f783ab0a360f3a7f5c1970c1a11ca78ac6691e293fa607780f100593f9e7a38374863705fc2fc831a9fcb178c1844fe388f20f4c7094f9183fe3e427f0c39f08a13f7e0ff84a88bbf177c0b382ec9fbb12240d74fdb82c6))) (q (ReplayFast.packedGroup 6 0x166c09182a696bf2d7c73a4fed82460a923dec7bd0bd53f7600f82669f0f02b41334083806a020a0b2c38902c93b362728ff8845f167c11745df83f63b320b3c1670bbd3e160fa8fdc900307d44004f6d807608827a9c4dd1e352f3e01e8bce9e7f0d848124f3581da3e1a790c1851ed93a262758bac8e7300d439c4a99849a2a6251ac04314690c6e19d831a9c7b07cc1b84dd383ea3a023e4c3830f911f1e1c187c68f77083c3dd478184161e025e9c0491c912f4607a8ea89797127471e4bad808639d25d5c4fb09fa359a5d4c4dd07312e7e027840b1e692d362758b4c84b7025c29b825a808f080c0234b9d8a0e14243304b478a1a2d1a175c5d705d52e660c68472971f196432a85b10ad92e061f8840c96fb14ec1f8406d80da07b25b5c20301e207b25b4cc1f17ca314c7688c02846f13f411b4b65964a092c5b4408384923fb40414b5983f205d2400c47d09491ffe3ff880109ad1d4e3b7875296a72d4c20083f71bb92d4e6eb83fb1ba52d462b984d6969b010c7a94b33814e09a2583c64d0caa18c2581c20507012b363378fcc854b166c152415f8cde07ec0af8fda94db1274243847d14d925fe24e897f131611e44c64aab824a2aaa560c12502462d4a354c03f0d520882008c01108922e2255ec1b91df1004600882cb00221134575804109ba0e6c39786d50d5a2b345998b4d024a01041678abd202e2c1a008cacd1666137428d8ac1002200e4092839b0e5e1ab4581851b16662b04008803909ba0e6c39786d51e422daa581cb0305aa405c5ac4acd9666137421f851b159a004401c839b0e5e1b545a88b6496eb3f6c5abcfcd0eb71d6c3de4b5189ba10fc1678b4d16292cce5998393164e0eac28d8b21079d2d0e3c285310c3d2cfe3378fd2962f2c5c0d38b06964301145904b1188c22c4459f4b41804e006406a4b3d873e036259dc4f116552cce24f8b271e122e722efc5df08b12cae024822896471bc41088785054e14c45a84b2180ce196a579c1a70c4a403a576c02104892b96020839b0e4a1bc409182a5144e3bf256acffd0441052601f814894ff1ca4445c79b0a991a4672286908e97029c133465b822e024230fc49d093e02a41f84617841e136479f45b997ae2f4c3138b7c858b0b345b042c1809a402a0b2c1270b3e1be2008c2c10cb62b44008845315aa222c5de8af302ca13641628af9087e11245768ae114fe167c1618ad8858b101c29b820f16461884570843d15da0e2430f42c19116196c00882c1177a114c57e8b17058a112c58442c5880e14dc04b84d9070600f45918b1b08822c543e487250e5e1ca43a7869d0f360b14061855515fe120c36442c18022222c2258bbd09b2114c30b82c116822cd41c18441167a1f2439587a50e9616642dc474b88a60b645a145b98c4216e2160c44b177a11043a582c1089a2e5a160cbbd089611043a58ae509b229fc2268bd10b3e0b045ab4ae5977a13f427d844d173d29fe1c18537041e1f723a5c537041e13643a5838316462cac5e585990fbb3b8c3e4474b8a6e083c26c8b8d16421d2c5c7461788962ef426c84530882113430b8b35171a2c845c78b97041e14dc3a5c389080e188430fc5991d05185e22983d10c2e0b34599461796762dd429b8097080a00f426c8493093a127c3ee8ae51cea187c30b85d10e4a1cbc3948e4b0d3a1e6c773825b1e2e02fc2a8835d09061224072858114fe1d2c7c24b7585b22f4a59dc405007a11045918bcb0b322b92591c3830faa39b43e44ae58a6e083c26c83831cea1c9439487850f3614742a8488b8cb62bdc58c82cd16d5196e32d8bc08fb7016c3ed465b95d6196c44549358e5e1a7405f465b977a196c3278591126a101c5dc49358076137c79086d30d361cb478b8e75126a2e245ba8537012e00ec5dc8b230f2e1e7c725869b15c92c8e3ea844f178d2b9612d80bf04da04045b08377053d24d60d48bb8911700442298b3a8e9b3e541cd473d89fa016c12682368e73137c74446af86ee0a82008c01115d5059624f84fd09f62b4c7848ae28023112c5dc8ae5016a2ef432b864f088200441c184dd007a100c0b286af17522eb42cc8e750e4a1ce43c28631082a2eac310888a8e73127c27e84fb16463c245cc46af977a13743578403007a2cfc39c8e748d5f11045d94165888205945d48535179916fe3a6841c82cb2e9c572853517ae12d45728bb90022100c01e8bbd09ba39d4392874f08c210d421781650e561e9405a873d0b7e103c24e8a710d5e24d239ec0b5093a01dc2df840f14e23f2449a46c781ce3cc2008c441177a2e045cb8b8d09b61664590901f08c20e1c59f873d0d1a1d54363801108692c8624f84fd09f62c847848b7ea0630eac1e7501f8a6a2e4a5cfc49f16623c245d1412f893a04ba595c49f09fa13ec5958f09173d2b962268af315ca407c57b4e7f89be39fa813c4610d91407e04c83fd177a136429a902715da110c570803d1cea1c9439787291c9e1a743cd901f07b9409e29a8387167e393c39287c908922b8280fc099203d3bd600c8ef4a0231efc3c4500f8b3224f4731500983f63f4633784a51f072f842f74f7982c607ec3348f1f09491cee1fb85350ea61d5439d872b07ba000c1ce4f6f8d121caa7a9ce751ede2d3254bc4cd0875115654b872e88a7127424f841b8162150c1f8441988aa) (q (ReplayFast.packedGroup 6 0x43760fe8372a1b70e3c1c5840ca1b315843c350d78caa19242c84f418a5614b42fe49c98b9618e24dfc671029b08047a0401180222ef20a3c14d000a051a4a4c3391291266e4a589c9067626fa4bac339133525a64b48974a1ab298c2418a5a955f138455750c989d6432251dc66f14751f462b387d0a1a713947b644378c0a10da868c6011eb1413e28b904e9f7b18247de441989361062729c38d1ca516fe24d85be8df3084437c4b638cca2d8a0aec16102b942fe85f905ca16f37146a7824b1a0d3fc66e38c7d080a36ca6a9c57b071e354c84f4f4b8cde1292796c54d1e2739b41ca4935926a39d275dc18d1fe135be2018c7c9adb283c77f89f89aab14ec1f44d53805215e269dcd5b1a32092c6f04d3982f23cb41b6406780ce430a3b7c48d0ede1ca20ccc0af08da0662679c04100863292678cd2318e7358c1258dfc98b7139c0208f130b85315e15a8308982b3054678824f049235b2288c511048130c66878c310492354a60bcd6b1d76314a603cc071ade34ec1248c5a980f315c603824b182d315e1278cf28f5f3d2c3d790b6982b3054602824b18ad31be637824918e52fa61248d5497bb2f741258be898d331bc1268c6899e334e41268cf09f1f2d6c27580431f1d4336866830c99e733cc1268d3aa19f0b94866c2ef05c5343626f8e3099db33a45fe8c2f99da30ba674d0cb19d2093468650cb849e09246a850c989c6137469d50c789be13942758e04a18714441214ced84963032348c24d0d21308e2cd85c098033494676824d1801302e611824b1815357e2cc85c09877357c61d8bff0496303a6afcd5f1a3e09346754d5f8492093c6af45c58492430a0bdc6550c9a18cc0bd85c50ad943164d78eff134918d61a886349a8b353c6838249185533f66e28d4f049a30aa628d0c518a1339667e824d049e339267eccfd04923512862d0c5049a093c67750c59a6609246b450c380b613947494e9b80823a6a5f8c03f17e143062728220a143138c6944d6780ba016c6b34a45948a428285fc6730f59428685290a0958b19c45628374a17b1754824489d803600a406e48219dfe208423e889ca17719d41ba50b989d63dc285bc6750b0d3d067a08e9c84ef0bb437f82768f9f19cc3e750b58192033c71f50b383aa079408e44578baa115a522d0a503f207cc4854969948a0ce419e8968948b291419b89988e1b374c3868f7a94931c8479e496d94920ce419e896c9493267419b8a48a04b19bc8128acc958b2b142f650b180c208e2857c157038539be3328e6ea15b1ab43ca4a3b8ce228ea37fc6ed0dfd425623d8972818b19bc2ea80c494870aa484a832e91c31754470427d81da09f251dc66514c51ad624486b492eb25d451d833b14c5259e52189890672259a521c6b3066e290a4a1c6b3128542ae28783b8a15303d421150498ce24122853c0f100e93a4e01a8e92a09719c482550a5840207d40fd8902a14703c40b580748afb12ec2be4a3d94ca25dc19d8a3ca14324bc0f789748afb12f42be448b8916120c538509f8a760fb284ec0a5014607b284dc53d04cd426605681eca12f0aec199509583ba0c12849c015003e0372848c1df0665423e3328485094942362d985eca117056c1844f8587223fac4504ebd89123af47c2502d8baa058c81685eea11301342ab5087879210324f0c0e513c12b0e0bf8f3e86872b0c1a15085860a0c0c0b58242a1070cb47c3cf87065d27a64f487dea0ff41fc18450819e3a129283fc1dd066541f60c5834b05520cba83dc0d1038541e62e58b06a0ef085410c8302a0eb14f43a5507397c217b25a8c6550c9a18ca433c5070a5d15de2bb8b50886f10dc5cc45af84320e442d784d690b71fd43fb84d68c7b219443384d68be3216442d84d68bdb17c431e85ec894319a4250507181a206340de44a1890a128279ac0ab04cd1d1679087451e693a2e7458fce894707ec0b084a29ed7058c7b5503180ee40c235ac6b50c5941be3348f76a0db0494354506b867a256a320c665090a07ec78a864116c541a681685ea9e3f19bc25444a39e3e128a317c1ef0cca122435a862e9e033c04252506783f607dc46349db8cde276a832ce8b02f11ace244833d1dfd05de3b086b308b605dc2159063827a1142830c1dd06110bae0b082ea8e0319bc380505f8baa1172380c1fb0e01417633984a88e031c0451343a38746173427a505b8cee3dda1d3c5cd074e13d26e6c6270c46373282cc6130f0d3a4601a873900ba3a4272ac66f02f239542f5500d808608823bac7750d951e8680686ce800f1e5c3d08e4b0daa001c11045c9807e08820bdc6550c9a17220bbc17b038e05da82bc6711ed541563398fd2a0a70d2c06e4f6b83f23daa821c0a5208541460cb8332a09f01cc121408580b60212826c4fd0e7a18ee31d85268df719c40fc86faa09707e4824c373158a17ba755c5d702c23aaa823c06700ca0c22822c66f03f612a2075c01501d5410e0d980d4a0830fdc1cc503f9cda0e7239bc6dd0e6e3a5a81ec0a50366037237dca270df60dca81dc033180140e60fc8f42a06f3c7c2544f8380b640da349c133087503167c184a88183175c2f74003818a000c0604085806e02143498398a04b2f84254501fa02217ba80bc0a701b12a6e54d814a8d2300dc02d873d0d220212805c04501b13ff60b18f769ff3) (ReplayFast.packedGroup 6 0xd1c317813f1bae37746f3873b086906ae0b285b307160e3c89881ab081a1062235c18b225d06ae898813d0cd2134c260802b099e132400e838d10b6215c0fd85f7094a3c543bc83350f6a070c31490db22920364425886317a2080c42781bf07a605f4235416582ca055c89885b310ae06ac23d82cf1979106623d8485110d06ae33484d30982133c1c584c9071e216c42b81fb0bee11ec2528ccd19aa329c3bc8b4d0f6a0fdc31441658b660e442268165066a0afc0d588a719c232e409382c30bee1d5c5b342c39e663c540fd87f0835719a41c7839108de17cc799906882cb19a41c6838f072205946608cbf15b633146638489103e1fc47dd846f03f605f40ef85f30caa10a440c8419102d059633485b307160e3c43b88a7199a33540d5830f02ca1fc440d81fb0bee12943bc87b50c520fdc206881482cb0e34668838f19aa0e2c666839119c219a42d9849503ea12943bb87790f6a059431485f710ad059657786190a6a138c1fb8b4d194e0b0c65c821102ca13fc281878683570e2c4538ccd0cd216cc01584cf22be1ff4408887503f6060419e880111361de413586b90f6a32c40d5868322b5457e1c788a719aa0e2c66686690b6600ac267833b06721fc4412889b03f63d2c135877919621ed4188915b19720fdc1618b4d194d21de334838f072211dc43b833b20d31fc44129069103121de33488770ffa21cc834c5d502c607ec834515d867a445a8adc6290bf217dc43a4e9587a63a528acc5f70cd618aa8abc1e30cc14036275900ca2ab062c1954fd98416139429a8fd91ced454e01a84e51d1a088275ec6691d793a960fc86711d4941062719040a2a3138c2a88e6d073142c628290b0a29f213c076883490db0d7c1b0886c8e8b11e43a2514d81ca452e0ff810aa2670e341c79132914f207c45388269137226c1478842a293152c4254c6f89a6130426784c910b51a9633680e70abe14943524c6998d2093c637514789a6130426784c90be145160e98380a287134c26084cf099218f244dc02b003a226c86d80d8a2830fdc70948a7914e11f4450513f8d46043256ec38f07222b723e7c55f0f9d226e1c5838f082a0fe4425481f903e120c244889a903f207c23d881aa27b055c228462d867618b289dc6a10efa438a89cc1dd03aa06fa89bc1d7051944d61c6838f0ade10a2899c56f084144c60c68fbaa25f08141a781bea25b07ec737870305d544ae1f98b4ca11b3cf438d87bf211a1142863c0af07e1291e0b08fce947b1acc4594975935e26944a286b3136925ae51e897512d60cf45234975866e25d2693c7430fa1349686390c91a4e136469250298d9a12c481440f786d203dc05781eca253099c1318541065d44368868c96a24f010473a512581ea03bc1f65123807a43de26e84fd16bd2b2e1888acb04b9408e2759022a0cb058c832905e9d17058c745905ea15715bc855500181ea43da78fc1ff1e3d2bc65789000a24302c42a18266a23f101c6d0417381ce126c38d871f0d621a8c0e88173033a041a7a3cf4702111b060b086c105d544760bf833b035d3a461278e90966f392c59b42338de208342cd81230f0a1a0411982a4953b2a74391511b8b520ac20e4c2850485043e10181be821304240e4810e9e7719b438d871d0f7e1ea479d85eea2330d7c0b086c2a22f19ac0c084830d79445623c83d308d53e4e2f082ad061111ae2528f9308d53e567ca87c6a22709342f746038c063b6284cc241047e13147ee40ab84c602ac84c51118ac21eb633987ad21c5443e8878c9a96a72d4c6f1510f9c021014716510d9bfa10147144e3189c613742738e30a217101469a5109898a12f429751078992130429751058996130c29750df842e437a881cf8d0375440601c81a3018543fe2728e8d21a543f627e8526915f07e40fe88ae9fbf19bc7ef50fb8a6e1552028c0511c9143e610780970d013ea67d4839895ab13a456a8d5e9f17102c02780d68eeb1dd41104f33891207d478a476781ca3e2a3aec7670eb906560fa8f32832306540c850ed808a43b21f3c60509ae0f9c23a4fab832e18341974191832200b25b2cb6509ad182621084230caa3eaa23bc19708ed1816302860909ad43de2b78e50979f139c5e750f581ea109a879c27f209d43c602680d48d5f15fc35750ef815203623a9c26d053510be24b84990b3212343a9842e891b125c24a848ca1db02a4016448d8c421232791c0a3015239421d6c49b09320eb23b6cf230861123e0d2848e8863125c24c812508610f661ec8e4f0ed9060e725809f04ba060c3404ecf8a6a0f72671d05d1f361172370c62309c2153a129c22d0182094c37087c499af07dc0408e5895af02c456b4ccf86aa18e2630c01b00520362123cc61048d16ae7678e768b4f338c66783f519ad168e2d585a70cc116862d185a10cc13c960768f24829b19dc0a64fdf8e3e1dfc7ef45878abe161a873c1fd21cd43ae2ea85eea1d307f404090e79fce0432856d0ad0295416e040905aa0bf058c82f50e5869e2c0a871c6731fbd17a63368fdf0ef61df43df87a90bd23cee322858888cb159c1b084970e361c7c38b875f1e7e1e1c232845a96cb00a41f7408b97a215bc33c8f3a81132d9458040018116000404450e189ce1c8c2cd893c82a70d2c7e340d382a6034c0e145138a26198286fc2150519)))) (q (q (ReplayFast.packedGroup 6 0x2026401829510bd201610c8215042e0cb4195865320c10e060ea838090072164011801b100620ac43487e30fda19a40ff8091100a135426184d10996214431e880782c619a42ea8e551f9e18948404805842608546078bff0496219466b885090071f8c41587ff81021fb23fcc213042a085c6a0824919ed1fae33484a88f5f09b473545898a4a16220d6c213042a06b467645dd905621643d788330bba1fac10a82170ae20a3433b80e121d21fb626a84c309a2132c42d47eb90661774148883e8f5f20cc2ee82930fc51c6633c85908bbb20cc2ee87190ff2216419a84d10fd600a41f68213042a132c3ff828f01e6437c2ac87af022e31444028eb7160e1fb23d7c85f107e3bfc10088030f5d1ffe26887eb00520fb4109821518c20a841fc83771a8a0f2c3ff480387f6101c64747f98bba211a38cc83309a21fac01485dd07da084c10a87f90e32314408b884707920fe238cc5dd09a220cc3f5802907da1fe407990df0caa193414784cb0a363adc3198803100a3b2c3f688830e322222402c213042a305a401c11707960fe442347ff8426085485b47fd81ce439a38cc71910f517762ee87f9a20a008c10982150036024462845dd8ffa1ffc419828f0ff2200c41f880b10d2177442c480381a23d223fcc3351d761fe23ffc83301e641e486f47fd90660a3c01484d110661fac1f88413106603cc86f80b501a21fe43ff87fd1042228a3fec7fd10063d1440e48038cea00a426888330fd60fc40f988031e862262401cfd3114a10342248b068fff2204409887d20aa21fa3fec80b222e21523fcc3350ff220fc3fdc80b066e20e23fcc219042e0cac19681df0caa437a3fbcc6917ba2f6a3f8c1e505191fbe19c90dc8fdb217c2a588688fd703fc2bd90de8fd302440408bfe8fcf44142928d1e8c13065c30443df87be3ec22bac57505191f9633890e68fc30c2c87247df8ca6192c1a39145065d1d6e00e8b55019a3e323abc5d702c21ac437e87bf02ea0bac2f5813d1fad1cee1a98ed88e6b0cbc19585410e951c66100855f09a51a0e875875b20bd190e2588a7e828b01040928145073518be335871906dd18666408ddf034a330a304c219042e183419944ff852a0c32269c6751715133e273839a899319cc1c544c18d421c741b64429810230aa1c8c0e1085108c61b08230871f175c2f5438d83f242ea00ec01d22850e2e0fd9036803b0e2c1c684ff003a441c1e7401d8722436c4428077072213fc44a9147099e132426084d30ffe07ec00e8add11260e341c790450efa1a84304888f2152108c79587ea8c1341143bb874307a63d5c0e78fc88a0713747a984fb1dc513fe8a3839109fe007220ec643083913fe56e8893071e436c89988851fc6223a1c8c39118dd1296337880088ef058c752439187221ac438d84770ce22afa1c8c01d0b96058c1c5839108ee418c5ac4477803a172c421841986a218e21b9cf1d1e950dc626d87350f1d0b0e0fd908e835b0ddc61d401d803a451a0b2c67d21c900ae1a58fb8804b1494875401d8fee21ac012801d0056059442b41ab86763c0a0b2c4890cd207d425287790d720e2c1c7839108ee11447dd813d02fa06b419d8f7910e500ae244866903ea12943c18721005638f4421402b86d6226c24485f70cd206048a181ab091219a40fa84a50efe12541b5889b0fca00ac0b241ab906a0d8407287df02c6214a0b2c29510c500ae41a83610ac2140c3c540258fee00741c58391004a44f44124025804a1ac43bd9044804b00741c58391227a07ec1c583911032058c8318174803b16cc00e8809115207ec33780252262228401584a508f2436c4464025803a22a440485b3004a209a015c77b0f7e00aa012c025113621bc0b287c30055059633781fb071a0e3c3bf880111423eec304817d11223cfc0b18896804b19bc0fd802500572b3444b40258f861f143bf872110020dcc7c2833710f100760d5801d11361acc406401d82ca06ac33485b3071e0e44161846f114e007442190a51e0e1dec3bc87830f7e1ed43908025104a227c19e9158804b0dc427f85ea803b0e441c7846f0cd216cc24a8419066a0074325867d004a201c40187f10ff220142fb880106760d842b087770f0e17542eb802b0ff5009633e833507220e3c2378669092a134c26084cf099207ec2528777004a0cec31e81fb094a1dec3df864b159a17ac2eb887100570c2c5218872804b2094407881b104613fc1b085f721b1007640685b308321fdc19a86690676067c0158025003a18643f0882f01ca0d843ef4619804a00740fd84a50ef61ac430c87e70c5302040bc402b8056133c103838104ce20ec15c832c8c330d840fd84a50ef61efc2d98025003a1f7c07080e501da1fbc3f485ed226a14943f6401d827a00ac1c5801d02de30b45ec8c45059e035c8958c0485870b0c7dd88a70fee134c26084cf099218f433485b303f612943bd87bf0bd6140e2ea885289ff175440c42c38caa17cc3348495071a0e3c0be81df08520b0c24487f1104a203c40c881703f60d840b185d504610b0e1c68655071e077c21481d302fa19242f985b3058613fc4218f07067a1dec41288190f7e2b3227fc3350cd20e04185886d09a6130426784c9101a216c8a789e88463159c118441987160e3c1c882c30be617e42fb85f508de21d444f881b1006) (q (ReplayFast.packedGroup 6 0x747f443e5803a3f521e2c01d1ee90d3600e857883e300741f241ad803a15b2045c01d0bf900b600e8e3e805300740164023803a135a00dc21510a200a42ee826d004a008c00d87ed10ca07c404582970fc602441bb80811819022e0d688390baa058c0148025066a177410c8213042a022c14a8789101620fc30881ef02fe19c4825905706de093c03d871b0e3e172c6738cf50ebe3cfc2cd837120bd07c643280290bba09b4012821510be0a64882852506ee35420d6c02509aa130c26884cb06960d341a3880b10d220fc35985f0805317741168029106e1c5433b40298ea600a42ee822d004a0cd410c82150fda06b414a88370e2a20fc180886502b642cc03b9056835b17740d6826d004a0a5c1a88868835b1d4c3088789004a0cd4011801b078a0d3c3f1880b03e221443fa809110ca02040d686650a3639621e2c7530c220f143c4c02501160a541ab47538bba09b40128213042a1c5442f8299069e21443fa8865220a202c0f7866d0a4a33a472c4745849638a205dc489172100a601282190bba08b441b826d0052132c00d87f50e2a42142e780bb052e0d3c06a40bb804a219419a821309860854265811719da146c297904b01751c5642887f502c6009419a8377107e21940fc90570baa093482446f98246166c37c46778bba09b410c82150996085c33b46ef99ca302c5fd46c1a0f21c6235ac1f91a7119de180908503ba194c199466b83c2455a18ac1f5062918fe0fa8ebc8c7b19ac3f7462f88fe3a522efd0cb185d16ae10088ae882702a47c540fb803a09b42ee80fa82ef058c0bb43cb86be3aaa18cc1f51e010c5633486b484ef07ec5b1415d84220572003c4e5000d09ce337896084df07bc73741f38ca60c22045c859011602ee14a883e8117022c01283351dfe080c434847b090a2154423815720e1022e012833506a620fc7a288588107138c2a6402590560074012831504de211c33c808309aa130c26884cb1d6a2d940f98025062a02ec42c808b0fc607fc0418213042a345c31f8d588177009405d84d104de00a41f690d104ee1774423884d10aa1d1442c426f84de09ca18ac62f062a217c13b80830bba086410a8217105608b46a08d4906321f4c3368864862b009405d867b0fc220da137c0bb1c660092041c2730176009471988470826086410b802517ce20e413981010bba0d841098029042a216433983cb062a0c446a58da51a0609bc272911f18f239ec612805b0106177c42843cb908e134405d8273040600941e58217042633ec10a8d43005239ec60f82491055104e05d802504e6104c0688219042e2f9c2ee802909a220e442f884710b2022c1f6884d21a21d1442a44138b5609cc012802909a2217c33c808b108e104c75a83f08b5702ec0128273040613441e5c3f30386070471a8f9d07f109ce3f1882b004a18f433c8eb504ee1774072836110aa125c0c2885104e61fd213bc219042e00945f3883884e7058c0fb80811f5d095e82282078eae1dea05dc20710b202ec24a880b03ea086410b802517ce20e40bf85dd06c2084c3fd8311062e20fc3fa88650cde095c18588370bae1d5c36082730f11095e012821904260f2a05dc859101607d410c8217004a2f9c41c817f040e084c05d825710be20ac3f3886484af086410b802517ce20e41098d010632177410a8ceb04de09c4011801b04ae20dc13b883f052a1f8c41587e90fe909de24a85dd06c2086410a86771e7a1c7c38b81d110061e1a12bc5ab0bb902ee42c880b03ea086410b802517ce20e410382150176095c6a483190dde3574012847d04ee2152377c80b0bba085441f8f3d0e3e1c5c38a86eb1e4a213407a862f20020f4437788551c72211c2438d5c8ddf11f43d5425790a2095c42f867310561fd443282490496396212bc295107e20ac12590bd10c902ee42c880b03ea086410b802517ce20e410385dd04ae02ec31fc85110561fd44328249049619bc72c40bb803600a406a87e310160094308821518e202ec7a68d608c7b1d4c2ee42078c7a00942ee8207052a216441587e301ca1fe437782790c7e156438c88510fea219428d8cd68ff320ac14a87e30ffe1774072880b03ea44fa103c207105509de3008ed8840f18f401285dd04da0a6c42f82070ac23bbc2ee830b0fea219413b88368c7b086410b802517ce1774136883f10b220ac14b82990ff619dc1b787f90e2e306c3758bc307862f444264277845a05842eb82768797172c16e43c58bba09b414b41f3842608546ad8d19049609246f08c370796378c1fb8dd4804b07cc01285dd04da085441f8869105620e442c866b06723cf438b862f052e356c37585dd0426085c31e8cf70ff22f0c1258c1b109a35f41e28bd08c7b17744288859092a135426184d1099609c47fa85d50c79200e2e7908a8c5f1774136829883e721a410c82170656062c405802503e60cf441f46098b3e390c11741f38bba20140f985ab845a20aa0f9c215042633ac10c82171a820cac0c5832d0be618241878025107e2154405848303e6445c3178b77007613a42d58ee6804b086410b8803052a202440688690cce009419685f30fa71774415822d0ac20d8410a910510ca1fd429285d7144e2cb43e9480d804a20164028836804b1774404856106c220ac434883910a2199c2fc849910ca17543c487bf0049) (ReplayFast.packedGroup 6 0x26543ff442d885a176422d44538a0a1e121dec1fb0baa3f421cac6cd0d0a3a3a1c5c3770619089625f852e83cf093c81141cb89ce3c3a097c5990c2d009e5f783088043101485c401180222ee200cce4f0e9e2c42008cb6100320b3c008843f07160b2c11240118042009c1158019002213b421f86570cbe193c39b81cb073e08541f9803f0b8e0ae41658023081a14c4229812f0c0a0e5a097cb8d16922dbc5c98b3509ca0c44304402180320b3c1c58ad10716072c1cf912b15c100661c5812f03960e7c24f80271e120fcc24e8fe11e160f3c286840d082e008475180a90c3e090c12284cd22120b9c21d82930032047c06a819b03ce2b445a68ae083cf072c1cf83f303ce2e5c5848b490d123fb436b85928043127424f801f00422a5c1f8438b804e113409781cb073e127c784849d079e0b3420684170592114c05483f10a6244242bf82b703960e7c1c58b9716922dbc5c9878916690e2e0e583f307162d3458c438b83960e7c1f990a1072a1ca43cd854d0c4216e2097c02703960e7c59084170395009e1de838b164e2ef40e5839f025e009c16882b915d61194125843f08c511960e583f316122bfc58b84dd072a010476e446383960e7c1f982251582137c7b886a9034e2dba1dec2cb025d0e2e1e6812f087e11340e5839f004e0ae416582251712072c1f98e890086408c39786ad07160ef4560902e877b2c7c1248aa887172b4c1248aa0844b072c1cf83f315a22c2458a8b17024a079e020814b1db60e5a097c38b09a204bc1e08ba2825f1344112838b025e079c1de844b15c5079e1e08b7e825f13441c5812f0c420f045d0412f83960fcc23184e9175a1cac3d2839309a208941c58593025e11441e081e6825f072c7858b4b15b2124c0978465082d164e2748c2289a3118c112838b03960fcc1d585930fda1fbc27481e715c211445d68f0b0fea166c56c41e783960f340f38417081a012c054861f09a2054401447f589d23dba3f7c38b08c6164c5988b9703960fcc1e68ab9049242e23f6c2250fda2be416485b88fdb118c11285930d1213ac0e583f3008639d43928385041618845978af70a0a11045e68599082e2d0c2064689972e18845c94593873e072a231c2250716009c57d846315a1124e2c981ca88c72c6c58c8621092613840e583f308c60f045854465899a187a231c465041a1a22112c38b004e072c1f9822516362bec58c84e1041a1884232846307822c2c344c3850a0a3a0a231c5990b36118c58a4593877a1032232c5350a6e2c342298afc844b089427284e917ad08965e3813d039608942158fe0844b00fc2328b29165e3c2c58e859b0fb21ee436a822488cb00fc09e838b03960e7c7f084651e160f341248ab5155a2a8c2cd875c8717009c0e58bbd164e1fbc2c9824b071604f401f839f08cb072c1f984511e163dc41108b9717262d2436886210b361a221c5c027177a1fbc593859304960e2c57582c908ca112c5b7438b95d60cd41c5844b03960fcc3f68f71172d1fb60e583f31ee22e4c10f86d10d9e1e943cd87e98b8212d47694593804e2c4a249c5930b3204bc58a446583960fcc7b844639e162bfa22ac8bd117211ec45d438b8c4a16e2162c43b00323922100ce6500821152013c1cb059e0e7c013804d082d009e16281cb1fc20e7c24e849f045212f425f843b004e2e020e5c7ed141e1fb432b864f093a072c40487e904020e2c31885b3101e29ca1c5c7ed039611f44ab420197aa24120e5c1cb0fda284a0e5c1cb0fda269a0f1c157225d072e24e87ed0396078c3fc41cb8fda072c1c582010cde127424f8a0b1412283448c85d502c6416c468829313be119474e438b8fda27e2139ca4d08f6294a0e5c7ed093a072c3fc8a0e8397072c2268ec683c7195c39d41db82c60e2a0e5c7ed0cae193c0ed81e30ff606f43fa8809101a202c4c2855f0ce618c424e87ed13021fa424985b3130e175413990251f9a118c0e59010901f07ec812480b8ff6202c575480d95d6078c0ed87fb037a1fb44c1880b834a2b22404c7ed093a20163ff8a7914e2120c4c147ff9006262423d89808ff71fec3ff88051d962f02402c7fb0ffe12743f687f8900711f42448a748fff195c327843f0c611fee3fd849d093e3b045d347fb97661fb424e846114191fe6506847b14291fd63f6849d093e29a4535847d12f910ce00a84328fdf136c26f8b1a8fdb1fb45e083fb174d1fb624e849f1d822f042038ac88fd329b44bf47e7890a1f323efc92912020ce448144a19e421d943bb84a087030c2c3ef8a43060a19241c047e3802e3a7a3e9c0451f451eae1b1867d0b451e262cd84e10c4614dc2e087b11c961bc4565475d89ce10043108f6f07391d4e15882bf16f119de07286768037006c418450f82c2058c28741eb803620aa0f3c1e703d601d2038c18d0ea501b6038806c8c6b19ec31a41f3a0fa0aa401681f28ea7080c772473784563bc42868010888f081433d8353031a111c5e5471581fa00a233bc1ff1dd1181639786d516b5144e81a83b0886b049421a427d8dd6159c13e450f8e6e42c2233c50f0a25115e22b875d08cd007600e90ec87cf00741f345fd803a18120c8c01d032117c600e91028af300747c64577803a397a2b6c01d1e8105ee00e817a89af007485a44d5803a15da265c01d171d011e00e80468987))) (q (ReplayFast.packedGroup 6 0x6cc2344475870e3f621f7c117082d09f62c88e9916f904ee4028d6c815702ac1cf813b01560f1c1f780ab07762f441e390d7052a0c341b382b3027607ac149827d0232013c42888a70c3d09f614a835721ae22e41498b5521660ccc42f8255224208ac522847504fa28044fd89f91fc627fa13ec36d108e1c5c4f1827d142d0fbe86b8295061a0d9c16481eb0526080c4bb8111019a06cc42888a703d904ee1e480ab85920b1c15983ef121e14b429583c10b1e16340f5829505260c341b3813b023204440558545003e05ac85382f510f621fa2a2c11106ce2f442c7858d03d60a541498f5d13d2194c2a282fd105d04ee14a830d06ce2f442c7858d03d601545aa90b30276429c30582f510fd04ee14a858d0a3607ac1498f5d082e42cc186885f0b9e04ec89083f9112f24644fc904b142504ee859830d10be194c5aa889710ea080c09d811c941b28546b68a0f0912255a4f4c11903d60a541b2897d06ad243e1f781eb052a0a4c45c90d7079e413c186885f03ca42cc0b588a70e96029c2628fa107710fbe1e683ee877b28044fe8a05077a245a482c9191416058c50643ef811a023c08b83c3082e0a5418683670226045c08d807703d60a4c4f48f6105e613140f6882b121e0fbc482802893d322e442f815b03ba0a5450683f917a20b1c16584f5059207ac4f481ad1d5e3552506c9190d6a27e24f4c8b903d60a5414985910a32198c32489e9048e21d489083f9108620124f4c9e914023ddc48b49e98f9a1ad4490499589b61e4a4c4c243003e204a4c0c19108e102166ae8dd71a3a021461c497f804a1d6c0df497d818e03344bd4327864e04d4158497b86ce00b401481ed026a0c221f7c19107dd0f16068820303b242cc5aa811d0c160f124bbcb55048d25ce0b086b489af135c859496184860054037893da07a2d52494cd6f1b85243e2bc818f06ad2416059857903260d5a480c57100cd18de33c85910caa18da45ec6510cba164231dc4fd0c762a6227fcc5709fd22e63258af4915f315c18348ad802a007c73482288df708b437d48a9898a0ee2281c3851baa35ec6f08cc31bca3b0c2818d98914f077443a80c7019a2282452c2f30619228e22483ce914300b4186489f9d2238a23c9c24d0f25226e7c390068a0714dc281486f857621bc1ab4899815e06441f84897861a151442f408589d60924042482f912e0d5a17ec0a9105e0bf244bc0a9019a03440d98eb108d21334016888c905f07740c78197214e00a40678ec085fb11a419982fd105d22561ab82b310dd21b627186211e5904ee07784c307d610e409d45a986ce008c2f085a9210921ae2cd8d36815702ac1b38325064621b2055c36704ca02ac2a0886a9127112c1724891939a05344e2488f802a3d72446c5090bc907364b9897112f611ec0e648898fbe243a443c5a10b520b8a442d09706ad00461b180110b421142441c5cf201122062f0830890971684425487f86ca0d5a43ac87506ad21f6056826890f7080c0d980cd0c16207a2f7c66d0bdd21e63378665152121de27384eb214234fa3fcc7f909392146053905320050f1607783c486cb0d9424e849f10a115163298544905720ac055487585660cca00cccbb1b8231f46df80191b8521ce244909482f3297c52281790d621dec7408976826704cc21d43258a820c922a2c5450bc121c609c845090df18348284839836e20e230fc61f01b921b60f6886b85ee1272192c32504c90f861f08e5090d30e7c1e7486580de08fa123c2030379075e81081d71e6a131412343218ca60c841824863a0f20d5a42fc30705660c2242dc4891ef121664a6870d1381215e268824490ab3e6c7ed485384120c3417981ec90a3181c011484f809a405a426c1fb1159128624284a09097168c228484788c63bfa20dcfb50835178e19181b306ad17862f185e10045210e2fe883f832211d241dc04f167920e62c5883781b205b430f48358a7e1272419c4bd166520c60998450905f127419985a90bc920ae19181ec904f1d2c25e8ea0904b00f440b4823927a052a410c55307f11cd6053873504c5029605280d48a07166c281481f848a15e401681ec903b077c0eb81be9037029c2a186971fd60fc240cc4df1f2a3a3a40bc4dd16bd1e4e02d84fd0f25205630f80d8825b04b40144469823204440f641cd8bee3df43bd87770ebe1d9422c81cd08d1204e2fe87fe88df17f4237426b898a09aa408c6270c4a38b2406c4e90b91202e2cc8ffe90133abc1f847ff8a7e0fc23fdcd351a62189c68c4329865209aa3fcc5fd0925006609281a500720064353814a8feb166455547ef9a62069463643ef815e0fba09dc16902750e06154834707011fb677d84108fa703ec14647ab84fe4482037c06f00d607b22b9c1df1d7e38d42b984268e6f3f940b4843a8daf139c78d46938e463b6c2674689836207b2330c0ff1d51197e1f683eb0a7e11ca008c0110f5501b6008806c8cb700447d1465780221f4a233c01108cd03de00880f681570044055464f8022446a30fc0112139168e00885a28b4300442d042478022091a305c01116d518260088b9c8bff004476f45a9802216a22ecc0111ca504ce00881328b7300447594505802217fa268c0111de1127e008860a82530044094449d802219820f6c01103d9124e00885a30d251196022865a88c7) (q (ReplayFast.packedGroup 6 0xc864b38320878b0f144cd833d066e270a1e2c9531292252a1dec09d110d0e9643882e2866720c40144321947225bc19d8a52862b0cec18a413b82762802181c0af07d50bf60378242857b14b401142959012008a149c62318a9033606380cd0051091e50789f9142a1acc4ab423193d608b44f14019803226bc14a8169829a2692059d04f079d01fe19b89f68033006419a8295016601fc4e48a0680ff0a540598a0102d2163c2c6801903d601fc4aa8489067627bc48b851b0a5a14ac502888306c901fe14a80b31402125403f41f98b6618e20ecc6010939067e0a68a2a82d70534490407f852a245c50081fb140a19bc14989dd06c2210441e801903d615fc08089fd100e175403b807b00fe0f144fc8485058609dc1de877b0eee1dfc2db85b50c2a265428f875f0dd61e2c792905f0ac6144a0b4c2950166280414a80b3122e28140b4895513fa0a540b5816303f61254149829513ba0d8400c826f10b61dec3c1819f0ebe1b0c82f80ed07562f444fd4169852a02cc48b89fd02d205ae3608a0682d30a5450285d502c6080c0fd866f092a0a4c4ee8019066a201c03b815712fe00ac0878f9913de05f44fd85f9046104ee8358a2c816705341498a2b13c6248450d80b30ce207e42ea83750e361c5c3af87bf0dd6417c88983ab1e4a2f4450b40b39456248423b8a1a811342ac2c84019803226cc4d78295003226fc4d2408597fe2d3461a4019810a00646d5408582d205ac04281eb05262f44296852b04562c9477582f50bfe26242fe856d1eba0054724851b00320a541e3808902ae2d4c206813a8113433c21f8b53081a284c4fc908d141d02160b481d9010a3a8c8598ea300a6146c14a824709fd02160b581d9052a0c348518169078e0064044852b0a5a07ac059808505a205440ac81570c6200a406480a916a6210c09d40858222046405a8295061a0f1c295852d0b1e163428d801903d602142ff897d0ff215b42fe8a4508a20bf42d98ac51402281c43983bc810b02d408085cf05ee0bc42f0846905c61d6c2d985cb148a0af41f9840d07c6021417e904914020c064398a0685fb2814512895f22ba28ca15eca45112e0af48248a01122e190450342bd8cba28ac7e08a3281670a54186851b03d642cc7c9802301660adc15e40b396aa42cc14a830d0a36015405982bd8612091e2e784170f96225a059c1eb05e20aac2ff84c3005214fc2a080b282d70f040b4c1d9003205a41e7805318760a541e78053061a112c22490ce82d30a4c00c81d9209e30ec14a830d02d2091c0b590b3077212ec75042478526413c1234169852a0c34149904f03d615bc7cc8247216605a40268f230051091e45c84fe83b30f341e1801905260f240ec8b3b16560b3415a8de321ae12f444d823f8a06376a0ecc08f011a0a54186836707862f44089811b003207ac1498d3b1ec2229426281ed0322431c1498f61098a0f245e8811700ee0a54207890507d20fe2044cb25154e092458240198112006428d89b3052a2694338836f0e361efc87589aa81570fe420889a6811300641e38019015602240ec82bd07e614ac0f5858d0526163c29685a90a62091c7ae801501e239240f88293052a07ac26b83f30b521334298836705ce15fc1e2835705520c8411f811908d220ac0cb849305fa0c042718f130aa10c066828d751b2a36d42728ab31ce50bf66dd8b4d1a1d091e2bf8247186201c427185510f3e1cb41cc8e8917f90af600c852b03d6163405582930b1e14b40ec85a906ce022428d8295057a14142e788971fe2046475089611a890af614a81d906ce022400c852b01560a4c15e885f12c10af66a282479d460aec859830083b300642c781eb03b207c62b68bae83b3076400c8089015607c211fcb550fda0cca0f8c2931dd614ac296858f0b1a0f040f88ea3082d07c60f88bd103d60a5414983c506ae0d94329840d082e448417e41d98526006477580890a5a02ac14a81d883e32c9455282491601076637d8ff11d423512038cd4d1851006614a807100320e7c428401980e20e7c04480ab00e2014c676801900a60d9c14a844908960e94170893d05520be4234824710c61c641ab40718112006405581eb052a0a4c1e7904f03b233b442889af218a1b0426b89b5060211ec24482bd135a01c44a241d9857622e418140898112063e08b8f4881130f2408b807701560a54423401980320e7c0c74019831e0eec5e8829510a202ac0c783c900a60a4c0448ced023208fc120801f098a0fb421e844b003102266768089047e219400a893c831f02ac149882f079e413c14a81eb03b21b040f88ced05a60b541e2835721ae17647508827097e2214437818f08763f8232eca051dfe28aa2ecc29505262d542089121110907c64d790c5136a122423d8945135a080c0f841d9852620bc1e7904f01560a544288ced0bb2194432e900503b11766149829510a21bec36080ab0526413c417829510a233b416a81eb21ae217c7f881110bb1217e08c82031fe228322ecc2d3023a0134413893d110a031c2ec845090a326bc4d390c5090a121c4da83551289211e7f88904905f0fbc14a811701560a4c7f889a70df7277c4fc8a1313ce1bec48c480584560904268cb2509a118c633c860a815702ac83c82cb0cf2164430fc1eb0c1715b4318449f898a13342f2849e8a8b) (ReplayFast.packedGroup 6 0x231e7a2890312e2057c4bc48c398ba09246b848b3849e092c60c471584962fb22d6c5ad0cd219cc54a40f981f21c522d8c441056e16c243dcb9505c50da643d88b2853b0da414e48c18ac2157c4dc429d86c60a72453cd231ac6092462148a58b322bc244dc2491aad225e27e8774805b00b4184488b834632721c6cf3b071922261278c36804f178401348838a4a1612193c18d08e10666815824110ca0c9c2684137826e066243fcc091a7a093467a476786c21d9a43dc8c90676230243cc713068921ce78b80c3013233e2438c03d18d921be7da8e3b04c921ae185804683e7292c472892d14a602040f948638a7e3ac23b5cb790aa61daa3efc05b09fa1f7a045c08b0c65217e81f84aa90b3222c36740838c42020a41cc0db01b2007c41c48519b9a37443128dca908f3a1c4f0810c908314ec206439d9242249447f8b3f123d020e041839c902f230c4638a3d11910fbe1f780da84ab27144e78fc704a9135e26b88171fe1135e26b88170afe33f46e28db31a9e448c63e45198ca6146221cc439173120be4178b32902f205c33e80191082135c67e4841934a26cc4d788bf107b3f7c74e481789ae205c089883d036606dc2c883cf00da42aa41ec4d7102e00640468820902f006406d80eb011221a2321ce750c86205a041ce6d0105158e2418a8a89af135c28d8ea30ac520ee29b8d768ac73fc400c84170ac520d66d990b91a0d135e6a284d6900736e4614824f1a091f7e77685268f4313947468e768eb71e8411047458fbe22244998337125516a64b685a88d4b26c44da854b134d12b650884ad14110bf626882fc82d305a44d745e58476091a2ecc53721fd17365ef8c7f049e31aa2e1c42701fa3d722bdcd771da231f2281c1b901b509962bd80ff0519098e13f85c3048e0e04132850304c5171e1f78fac8b8709fc84c4467893a119c2f245bd968e09fc7ee456d9f6a0a6a098c1310561147e05380dc895b02040fb86a487430e84067805487df02a420643eb8b8612b42de43218bb23c22181c4ef17dd0a66148904e852f3714615824f1a0d0a26053823f8506426a0bccbe91a21046e24188f282270d8c14b408d8cfa2c0a023c3ef0532046c08b80470786091c7da8369056a2cac25f80491c92014c16682cf058e084c0468289060618e408d8117011a0a24089801900ee04cc7d5819103da056c11f81790a3e0fac6f04303848e0da425f86390236044c08b801902663eac1908303221904ce099845087df011c02983ef0533011c15082990ad90f16029841686070f144b583030a4a16a641a8a3f0676299a11fc23f1bc50a661e688b8808f011c14bc369048f210414b40f78d2e1092047cad70519011e07b8047061a0ae400c83cd079222e48238091008a103a023c0f7011e0a641e182a10596045c02383c90eb6172c20b824686070f144b5852512d9023e150811301ee045c08d808d05960094186808f07860a647da83c906060a342e385cd06990c0e17981ed0322105c18183f90b511c5e3a28d6a83e719a436340fb85520d9432985e104c242442ba40f781ee03ec14b41bd8b223a6484f40fb861a03dc0de8ef50fc607ac2b88717008a2c844018fc501f60a340f986971076103238bc3c9081f105c3e585a884ab0ce44e041bd854203de18680f705920954047808d0236044c08b801907860a641368fb50bba063c2a9840f03da0bcc146865520f206f443a417982f21c5c49f440f83220c0a12ac0f7066a045c12a83c907f201dc48243eb87d6224212ac1170792104207bc0f7004a023c046811b0226045c41e8029015a3f2c12a43e990d6340a12ac11b022603dc047808d004a20f401480ad03da0f0c0588255022e0c341798f671082097c1e483cd0eb618e4190840e81ef0094047808d022e03dc2bc8fee81ef18e4047808d004a044c08d883d0052006408b829907860f241e684f5061a105c7da867f108e02bc07b82f705e60fa41468eaf1aa5211e1fc8246908732ac66d824b1949208641082a0881f34ec207484180320a6241ec12902620b8a418c831190e069c632483592da25e2418c1a903463332417c425115120867af8296901307dc8324807884a3c22401c0450fc603623fcc1b7036607b209ac0411e3104c609881348fdb103421390c687d314ec1f4467b9a46442c63641d98cf6076229dc53b1069135626a90f48eff377c64a81a319b11d6e7da851e8ea73eac56b4717921a250c498416b82d6245a112c4c704490c564a289af136a0c544d143eb8a4a0faa35ac9850a4a261a0bcc6b502f2299232eca11134e149450945f1880a1972144c0250be1075e14481d68d27010434946fb890e200a1c7c671071d16962d287528c0f19c45ba44778c0e11da2d6c66d10f10c9e2d6832689a308ac26845158a2a12720b9c1f702e51b0601b8fa88cbb14dc8a84183841e060a320c66d1e511856126904c808f009402343e5a0ee0f920bdc02502f51766212904e8b53283c0a689f88aef2eac293456d861a1f8c0f580491dee228445745639426283c4688a0b03fe031228fc3f31041103e20789cc860b0c1483b802c8a0b1a048194503898a007c12144ff94de293c7b5893689af341c8118db2898741dc2bb44939b8e36cc2008dc2826b04d40f64321864225a223bc2af0659103e42c89ce87d729dc5208f4514a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c19a802f01f504ee21b83e681f703ec4e64137924226bc46c8a1b074a28aa099c917134a233c502890d13f903ee47684ff126d03e6008834f215d00be48c8a1311a2282c48689a6802300442c7802e80db0f7c23683e3052901564e38a6114ae23a466b892e805f015406d85c700aa036c05a80110cfa011c1e783ab0412291433c86510c9a1924325802f066a0acc07d85e321e601b4228840d0856448414081ed02b604cc1ef8909069a03e409d4133948a04cc09b835b06da1c6c3af845914f624e44e888ef131a02040b9413382660db438d871f0ebe1a8c22c81510912253c45b905b120d054653e8f9111e104ce4968489118d01b602a80fb002219f402383cf21e61934036813301b504ee522830d0612056c09b836d0e361ac43af8933027645740a8413b927623cc31489d2826f271c5308a5711d22414497413387e630544a440fb805e0acc19a8055016a004433e8047079e0eac52286790c92192c3318875112a05f40ee80fb06120c841e88451085604dc484834d01f2054486a836d0e361d7c0998932826f291409b813b0d7a05464a886fb117504ee5308a5b14ae298c2fb8456826f1f340ca81cc8267417c2418a8481f30c041b6871b0ebe417c07c898f08f6262a07cc489167e2a1a017c0110c9a19f402383cf00aa01b4171802f05520c32017c05501d6004433e8047079e00bc34b882f200500be008864d0cfa011c1e7805500da433406d83f3168219e42bf82470fa600bc377897480db3a848789089048e12ec791893e80ab004433e8047079e19e4324864b0afe015416682c9056e105c3e585651f560cb4197833321e6077460a83091262081c09d4055882e004433e8047079e082433c86510c92192c0f580f9058e0acc1ab805501f6091c09983230502098c12f806d12f504ce1ab887520fe077c0c9807303a503e6008867d008e0f3c10486510c9a192407c84bb097a12fc1d18227056a091c76281331f5604dc34b8fb304d104de0f5893f051a3e640c8885281f3004433e8047079e19e4328864d0c9203e402a90cd05c603ec15582a9048e1f4c34b83f90c7903ee008867d061903e615a8229061a091c00a801701f23eac196832f11ca098c0ee8f9281f302241dc8ec5084a1a5c1328853026e1142044c4c5047a3f9413487f0802307ac008844105920adc0a8815901120f0429684cb01f203ec2e380da81f714b429589c9082e1f2c0f9857f03d60a441858565093e0d94329908281130b3445c90d70b2213d42d881ac802307ac044852b0a5a00440bd8ea301d60abc18682ad056607c41ab80fb0cb219542b89075218641fa156c0b5013a07ac17182ad05e2210401142af9d460c2c1bb80b5013a2d040f582e30b1a193c1de849f004505ee20b8011811214b429581eb00220c340bd860b03d60d5c2c680fb848e0d9417a80fa82f70224295852d00220f040f5808b02f6091c33081f282f7036c3e5401183d60d8c185858d06ee05ec2fe85ff002222320bdc87b08a2212c162408982f6105c75380eb01120f3a0bdcf5f048e16442b58f5f1d3222f486b837706fa05ec3b590831e1a0abc099417b8b220ddc0bd80db0afe1ff43f186328ecf07dc3b347fd8b220ddc0bd80db0afe0f3c855801f0c6706f41fc8565942a255c4688845109227c42b28a0e83e722440f988ed14ee293c49b8a6b010228ec3fe45198c66146404548378866162c185837d106d25864ad8a2d067627ca44dc89b1a25255665a8caf0f12337a4a9cc9919ba068c6f1494b9b06025c64546ef980e1bbc29b83590f42300227fc08109fd07ce0a681f2928309346b243f788020fdc66a4463925a298a139c273090a118a499ca931512417c4a0492d94ce29640af8932840f1f34529892d14a219a40fd8206909b07fc42642078f9a3d2c51b8207125918f65098a1513e227e44688a0f1fbe18f2485ccd91b4237ec3498e2690db30dc0d18be481db039407688d2903f235c46c847b11bd20261b382f3209e3b143fc46fb932e242c4c683a581022022015c15700560e921dac52b076911fe1dd842288c709cc23c8a5c86670ccc2318983133211fc4c8410783fa3f9c08345158482144430785148a7b0f3c82784d68917088c26f8f7e86671bec24540fd81fa3e7a0ecc36303b1075e0ef81d6851714f4145412d843204b20e9c1d30665085610a881e8a270e142894819840625fa008c67d0021178612788188ac71004436455b8ab615743c243e1945a2884241895a876f0edc1f0434d8ac6265c4ce847b13250c1e15685e1060e0d343f843b7876e03e24a4cdfb217234c24a1cbe5049e325a11dc23b05351dfe71d83ce82ab375485c8d18829f05540a780288ac7158c244847d151d06a60d4877e830f06fc0c3818d087524f66838b4d1b651206240895a923f24f41e7428b85163cd2245c48b123d24fe7628f090519035e40e80d6927b38ec628445d8baa058c5ab845c8c33186401c803f18d91866652803b18cd06a60d486189263375c85c8d1c81f303e421343e1805203e41f0492b8b36404c10f41478d5a051a48fca7909022a320d4c1a70352319a487c30d05563f92486c0811d150ed61da83ce8ac7158c54949058102419212bc1fb04ad17ae33785ea92073e9c5d44807900e0f3a39bc4c7170a1cda440c881061923960ef81d30265) (q (ReplayFast.packedGroup 6 0x1e7c39687c9087a32ca103ce4b0de2166c5654005840e0014279840c840f0b1c1678005059a11dc279863919be188c1ab8a1481bb02a402682c7059a3a8406c80dd097a38d4087400581520b3c1668cdf08ee188c27082b509020fcc2058cb50b361e242e087b10f661e6c1038555096232bc66c8ccb0eba00145914481856a0b1c1f08477059e0b344aa43e18a861d4c59943738fc6013416382cd008e3bdc048837d1d463a84032806303da43c425e818b07c20dca229c38508a511de16382cd1985119e2e08f110f8d0dce4358117103a0dcc210818d06fe0fc413e80f7053511065fc8c2718be1a4c624426585e6219208ec26506ee0b3c31c826500a6063c08e8ea3079e0eac00c828f1d4215f425f830b06fe0d8c23385f3133e26a44d989a1136a159c3e8849b0e92110208ec18f06020ddc23b40ef904e04745aa82b501de44a2132c48106ee26bc339830b04c9120600c89b088ff10ec6528033180511de11881a888cf119c1e7446d8cda16220f8ce1507f6388a0f0c1df03c107a626e8e8e839307a40f8406b80d607221a4c3490c05118e02580d508b306d40898688860f077c3f6421984320c1a22bc4d90c851146274892a81071004041408b804a022a220c35f0cca175c323443b806a00fc5f9402f805e4422113c04521dd04ce27e848a81bf057c099822701bd046e244811a87df055c7d6844b07dd10de59584d6884b12ec1214423890a42e2046c4211606023432687d30535108615082470ae20a3220ac8511b6236b43108dae87ef048c1f6c1a707cf01040a58edb1ce90f86599887d03750a2e210828b084507860ee81e110550f7e27385c084a726144a689870d6a258c4b2866d04a5063e1e48117031e1f2c03b8019142219745098a0f123219cc0fd8e59141508b620883f913ce277c11689a6835306a40af43bd83de2b0a120c6530c96134412043b986a627221dac1a302bd0e9e1778eeb051e0c321d2c6ff144d0e5626f824f072a1ce21d1c4df072a17221b9d12f008d030e04b86e70d321e6c77380c3067643ea1b6c4d90a4e3dcc7394367a0e6411205ec31101790d96272875a86af169c1fb8ccd07f633220a7c1c10312053a0edc03b203a3db20e6c1df03160732097c389025d004600c801082bf0d5c47f412582c60d9433481fb09521dec3af905f0f7e057c7fe80c503b62b3403e84db1d1e04948564365810241ba1adc66f208a3ddc3be81cf1e710d5e4af894512b619bc0fd84a90ef61efc1ab895d0a4a17bc32290be86af256c4af866f03f612a43be86a1128a006445a80811f6e3dda1a6c59b0246208a197cfc9039e3cc2194c6670a96161a191c6731e5e1902190c3210ce6276a190c9d50cda275a184c1fb06e605d2180c13d0616006448889b1134226bc0b084c884bf097c24e42f186ee011a162c53704b90abe6db8b4d1a150ab66ff8df507f637ea155c40122810a56720810884830bd412042578cde095a133c697082909964d089b31222095c4d742518cde09420a7c025029d097e2a0826684a319cc517423d814e3e8211cc0d10463080c5aa81ba833f067c5024227890e04ca078c0f101ea22a48924209a02a281a103c4b7095e15520f9c4fd047107c629d912483a72d4428c41cd90fa0a320e2cbe10bdd02b6056866b0a820ca20d9c0991d9d06b629b817281ef03dc43741959c46313c7068e911a61064e43b8d288323383c629889f1a69061e5cf847e815f02bc1f6417b9c6205ec70384e11c0905ee26c84db1c1103fe72680fe82e713842aa8e6d1cc905662738f6e82a3044c0f6413b86ee091a09bc1130ff104ce5108481141d03fe23b802281e70474079824681f7069424840e192b20f8204ec58120b1023e358875f1eb640c482f40898bae2382036c9b5091226ba02ac1c505e23eaa017c58f0a7500ae11889ae802300440ab808f08a210ac2068ccf005e032c1d4802b016a066c0f5830d11420d9c12385710112146c1e0852b0a5a3a8c330809d10260cd415987f90bfe01b407085cf121603ec07f80550b56213449740ff81f607dc02ac10b0d421df438e836d08c61fac02a8a3b14c103ee07d85ab209223d447c847b11f903ee47388e908f623aa044c02b048e15c41868367005e004404780cb03d60ea445080471172435c434907d01f60acc3fc80891d8903ee206830d20fa1a5c06581eb075222840ab80fb074e0274867890f0fa503ee186804710d20eac06581eb075222840ab8ccf0336086c15a88af04563c241ef890b103e04dc07c81331d3a1c6c36f825101022f2207cc9ad135e11ec4da409d82ae1144171887b1f7a16ba047c02b005e02d40088157033607ac2c58ccf08a2023c1e683c10a5614b4751830d013a163c2c682470b46198421d85fd0bfe0bc417a81f3121605a460b8401114d023e01784330056011c1e790ab21ae22e4008815708a207ac186824701f20b1c27a808f1e120ee426287371d623d62047c1b3076a109407f813b1012023a07cd07d02ae114489c80f9219e21ec7c98f59030e1a5c89b40f9809a22bc06c80a9064100ae017801102ae19f4185834f040a03e4065802b037e1034751818d04f903e60088205069e0c2c1b1802f106e0134015402f80223d2407c802f0782091c3308ccf0f9607ca017c0f9008e0f3c1d580111e92091c7af8663215e) (ReplayFast.packedGroup 6 0x8440be81af00b607243788fed1ff20b9c18881d1061e0d5a0e8cd871c76351a0e4c7250dad06be1c1812304221a0434386a70f621bd407e417d870601742824135800a028404d80bd02fa3fe4378819d026a00220bec19d01360c3c18883571b0504d601981230d4e052c0d38e02817b02f4002809b001206740508053059e05ec6ff8135034612ba09ac59b0066048c6518c8b08ee04d41cd827503421c9430e86bf035d02f60ce80a10c460b3c029817b0136001405e817d0c46166c13a8c88835b188c0be40ef87fe06b206ec7970dc102f60ce80a1059e014c0bd809b000a002416686230b3600cc1a68467106102861678e2d00a6028400280090136048c03c82cf017a443c70084e311a2269c0408efc817b014c050819d0012001404d812300f20b1c15a82cf1d46213c0bd80db0336455405781351b0902be18888cd122a02044d140a180a60b3c70082cf015e05ec002809b024602840cd81348143001404d8123033a0b3c057817b03a202f40048079039603746c980a11c3502f6167819d000a02f40d18c9a817b0b3c0028079013600240ce8101015e048c05e817b026902f60198e07191a068c05e8d8504c6443c4a089a6815f00640ce8009013601e40578005058e0ad416782cd0436084c277852f22122fbc2848ea3053a2d54859910f09a208c47f2837f06fa0a3c12980ef03da068c63b81c9191a028464841d188020fb2050d0410dc602820cec2c7059e379402982c7000a026c00481d1033a37520e8c2c71bc506762cd80330eba2dec02cc4e10b3600cc24e86d71d36186c309872500b21c9a04ac0410706166c0918405093e1f2410083e70c36184c392872b03de067437887a51fda3fe47fd81611ef6175c384870b0e0e1bf40e887a305da02542998232863b1ec42e04009858e02bc0048c3d059e001415a82cd18b2069c02984408013014c004415987fe39f2004c009015e0b1c04d82cf187e166c0028c3500821d7461c4009813602bc00281590012188c270817d17c900260028159013601e405780090336069c0e58789184109d6020849c8013056404d80050d2613cc31184e1013601e40578005058e0ad43c48c1d1d460f8400441cb809a147a0bec03903460d3204dc2cf056a0b1c0028da71b4a026c0298d9c813736642708da1080205f489340598d26072c0f786f11ff205fc7f6859b02460844020838304ea0c7429b878500b20d8c27c83ca80b3016404d868084eb175c1af81610246084402083830e121c2c38386fd0f7e07443d18ae5018203a427c85810a6609d42b4434386863fe20d7c6f11ff106b629a80991da63c148804159859e02bc62a4079859e06b40ac8079058e0b3470084f30386057a0d6c053058e05646ea8005078a00cc0d781ad09b6056403c82b50c460d346ce43c582b202bc0298c42835f014c0ac8dfe835b05641e281ad00a638120d6c159078a02bc0d68053188d06b6002803309c2056403c83c5058e0ad40d6834d0c46014c6ec41ad806613846cf8d9b0c46403c21e8da882b30ad4002815900f20fcc732872f0d5a1c8c6d281ad000a05641f98e6502fb1ca43cd872b0f4a05f20d6c00502b201e41f98e650e5e1ab439182c7056a36620acc3c5059e38c40028079056a12bc6d340a1862202841624079878a001416382cf02b201e46f681a71c5d01e60ac82cf056a0b1c00280af078a014c28c8079016a05ec1f98da31cca1cac3d2872f0d5a1c9437881230b363fb47fc80fd1ff608041ef8deb0cca07bc31080c1159e44720acc2cf056a0b1c00280af00a614641f981ad186e31546128c530c4639942cd8158835b0b3c15a82c7000a02bc1e280530a3201e40bd83f309fe00145d4872b0f4a1c94378872f016a01041c1819b058e0ad40d68b731bc636645b8812303963fe42cd8ffb03de05bc187817f0eba3a840d784bd0d761adc59986fd0d1e35ec55b8ae4835b00145d4872b0f4a1cbc35687250de20ad407e8da5035a35cc8448263104e04042088d4a89ff0b3c16380051bca069c713441184da1a4205fc24d21ed01e61f9841109fe21b4020838317521c9439786f10d3a14b46408d991bca084409181cb1ff201e41878697017e35ea296c72b0f4a1cbc35687250de2068c64d80fd18f11466002852d0a311506002852d834e37ea28cc2c71ba901e605b80790025002610890e1069a166c00480330b8231246208c470f4a1e2429a8c1d097213f41318c1089ff13fc0d381a5190513fe4458de886e7068c1b941ad8c461e240d68d9c878b13bc75083c489a342cc4404373993e188c6504363a2321f140604229990a068c6ea417d8c4613843f44173893e12d40b940fd89ce048c2cd8ade815f063c1b9804706c6133c1bf837d0786012411484bd00a621ac5e9807701221f8c32d817d01fa02bc0de856c81fb03f41fc89e714122464468835f0936039c0b081f71f5d133e73d84cb822e1f8a264c18f012112de2cd8e6686e70f1408b83c5008e0d8c1b99086895f048c09a449d82b2133a23bc4db0c4a119a1abc8331d4100161668cdd059e0b3466f84770c460d5c24e8005093f13842e08f110f91001600282cd18cd127602982cd1995106e34b91211f56106a245c4b11645120656b8fab0d2d0d5e00282cf059a337c23b862309c20ad425a859b0b32318c88f8cb70aaa))) (q (ReplayFast.packedGroup 6 0xe863108dde853b10f47104215842a063414e41db81ca04347938ff281e313940ed40919ce61ebc12d4049809222b404840738816013c05480730a2e2e7c06c811901e2084a16fc01907de0b0416f438f9c4a188c7134379878e135a0a7c015003e179426140cd84063e2401280cd029e070a1b1c1fd15cd0a5614a8f1e86af1394406862110b105d646e88cb02ea23621a6c4011a610d1601a8bf0867300fc19c434398aa1884629411b88aa046c47b847d11f50ce640686d30d561b2c3a78ad51cba120c73142ad82e20ab2197c3e308dd0c960538fc482f719bc040832e807300e40bd431f8072407a02cc03900b1025601c8094863b00e43b3409d80720272189c0390f4d0bfe01c86c485fb00e434742f780721b0a171c0390c8d07b601c878a835b00e43c34175915607ec0ba81ad0ef63d2c0f688df0772057c23e88d7059b180431a41ed9e96374c23d815f11ae06340f141ad8bae058433786b10dfa1efc7e782ed222622fa0bac16103f6233c0f688df059a0b8c35881ad02ea057c0d3903885c7233c38d8e9c835b058435886fd0f7e05d409e835503590b360b08eff1e0e0c2419a877b027a0b320f6c6b302be055c0f688d708f63bfc78383350ef60b3637e87bf035907b6359815f031a0b3423981ed0856235442a8f06859b18344668339207107b6359815f031a11cc21588d50c0e3f6c3128a490ec5069627681ed004500e601c83c105f900e616681a500722eec1718ae905fe0bda0d2cab1034a0f0c5cd42cd859a2e1a17fc76d0f8d0bf65cd81a580720bdc0d282cd889200e20d2cb87034a10c41718ae8834b1d4439981a5075a0bf416682e3153d06963a88733059a2ac40d282fd879a2eea17bc43f17610ba672d901885c7113401c41a585c63d4a058c06500c6116201ccbc5177e138401c8ac7176e02c45c38401091a1dc43958e751cca00dc5748ab101f7045c1f740b1978a0f1c1e48bbb092e1264558843d07762ec44528b9a80732f145df82ff17622edc31082f7170e0ba417e8ba50c42101c24a80fb0ee21e743ea8b390162150c3b987b7034a00e427087d9069a12d45a78ed3063e2dca17fcbb7080e10ba17ec0990936125c1fe83d9092e12541fe848e85ef125c24a8bcf08061dba174c44515d10b8e74283ac859b126c24c805d075d0b1e17f82f709ad0b16310859281bb0f041e380dd079a135a15ac18f074109962728e61044108260ef90b68403077410441df831e0f241e187e3008e0c2c1bf83cd03be105c100829b1f6a1f2c116c919142612b446842019ebe16440de855907f208b448c8a1313ce23444ef83a50f81077e3f1804706fe0df41e680451642080406c8ea703be06340c5908704fa1a5c14d886f16fa0a32089c11304c9002608980088263044c098402f822600ba155c11310710a7608985148517044c40a4267822614ea12fc113110d094e08985448467044c42b421582262192037c11300dd084e08982148423044c23442098226196a100c1130cad07b608985a083c3044c30441d1822617fa0e5c1130b7104a6089812880cf0a1c03341c9854616cc09e8134835f2ccc133407f82be01fc10441ad85d60e3c15185b30269067626f889682e71014311817282fb00fc38841718556385c1fa8e24826b0b8c00282de81df3ed4890828a81bb15bc7da85c2817b102c87740a182262d1c13f801f0482097a04dc11304fe0c94123837906f6078417e40798a6609e2019c5d70bd50026023837d0cb5001605e83c7033a00140508540800b028406e80bd000a014c1e08df2800b014c05e8ea3001201741c280a101ba0014019809b0246084403c82c7056a2a6c645894b013212046fb40a18142067400280090066026c2738b4481bb026c050859b033a0014311805304ea026c0ce8005014205f43d886f11ff20c4c7f6835f0f6e1aac39880bd09de03742bf80090066048c10882c7026a0f042978bef09ee3a8c64282291ace37bc6b180ef02860ec41c282e902e203a42df413582fa1ec4002809b033a028405e80dd0012138401981c90b3608442ad83c1026905f604d819d0142138425b417b86be175c80f4135870a37c206ec0a1033a026c09a8537040e037209ac005013602840ce86230b36014c13a800501360024050819d0066072405e8135078205ec0d18df1000a02840ce8623013613842cd80090066048c108838500ba05f437886811fda024c173830d06d60d14389879d0916153a0bec00900ba0e1400280a1033a188c04d8343061e1384019812304221c3c3cb83450a9e0dac298830d05ce0a9437b868b012609a20bdc0bd000a026c0ce80a100123a8c01981c9190d04d6002809b033a02842708135035a31d209acea3017b026c050859b033a0014004803300f202f409a84e10c4605ec0be8275035e0d340cd81cb1afd06be31184e10b360c4429b8ff9040e1bcc3cb87b10dce153c2dd82c50a3a003c37c417d835e05f20e4c62309c2069c1a641af833a028409a86230136166c13a800482fb067405081350c46138404d859b000a05f47fc86f1063905f60bd80bd033a026c187831106ae36020bdc4f3017904d605e84f3017a0134050809b00f20014167817b026a05f404981af1ff21bdc3558a9c835f026c050859b033a001413a833b0d2505f60508005033a0024019809b0246) (q (ReplayFast.packedGroup 6 0x3de696824f1c2903a67118e8f1c19034e2c781ca81970d0c62740c5803a421a05cc4e51a19023e49180c5011e284450e886110ba28a40658a31145e07bc6e9877b0d623d6c3bc87410eee1d943df875f10b604fc0a08669090e175413b85b50b6e3f6c82f90eb00ba13ec06984350eb21d54009872b097202e41cd83d70811034e7a8862f07aa144a065ca29018a023c5088487057a287449181ef02c6218442e8611059a288c0c08a2f04a2175407b8f4b06120ac48048777028204fc358875f09b61d0c7ad905f085a170402e83710f620f4c88a80e908390316517815f145228740478a11124607ec33780c51462032c501844706a6288c23c81f901ed032e0628a31011e28444918a1d1d3a1f3438d84790ebe288c0a78fda818b19bc49181fb143a023c5088163058612143c187211d3a280c1a780c513da0aac18481c901ed0316491808f14220b0c3c187211d3a280c50e877b0ebe417c1d587770eca12140fd816307021f844fa864d06ba031451184a10bf6061450c83d107220bf2062ca1d1246023c50882c30ef61e0c3908e9d14061f84324875f1fb610ac5cc408f8582280c0478a31143a28bc2ea8a291246058c062830b136227b4065815f04de12243bd90090d621bf41268a46819703141608a03061627b4002808f146228a4517866f124607ec0f1834f031a1d5c511877b08f63d2a062ca2f143a248c514839f0582280c0478a310cde07ec06589ed01a6122442d80c5225a03dc09e89f5054616cc1a3813481a728bc51482c11406023c518815f02ae0d3c83d812511b5032e1cf82c1140607ac1c089f5018a057c0ab81e321ca0d3c069907b0312192c261823b0af103160478a31145205fc19d8f550c7d023e1608a03059a288c5178923145228740f580c50a360e7c33781fb011e1dec400815f040a0d4c7c4839f082e1cec1d48ef3081a032c1db87fe818b28a45178a1d124607ec06242c1945228bc337892303f6287474e871b073e1efc047851b21d50af63e68a0285631c6c3bd8e9d094a280c1668a22824b248c0928a1c85573da43818f4a849b093417642a99a6a31b467d8d311a6e096c39f87d484d334c47c78dfa84cf230c43f425380a6135c29e888f1c91071e0e3821306aa094a0b6c16d02a1094e4e48213842626d20dfc205031a06fa109c485135d06fe0ab81be838f26bc243815e836f0dfc0234177873e3d8a0b2c5cb136628ec00c85b3102e05940bb87830e42291455d89a482ef2914254416592a2271c4ec89d1067a17541b1415380ea0f3a0a7c42b1795042e3b086a308b6073c0e3810a804f44240134107874a379207bcfcd17c23d2a044c4cd111a099a03fc449089604d2037c019009a01bc06c80a30152405c751800500fe0594279824708421f8c403406f811201bc7518636811303dc75084bf097600641f7806f058204d4029807f019600140b28ea3009a22e441090d70cc6022426b826302a6041c57682b0820f053c1f24089800a01dc02982c1009a02d426483c31f6a053c20a810711f623ac47e88b10112238c478876902ee1c7a083c1b714c62a040738106836f1b1c52a883d150503de03f800502ca091a037c4f300fe0aec1a581b7009a006482180cb000a05947518ea1048e12ec25e857104d201bc3e982471172435c206830501ee10e41f8406f850a01bc109407f800a0064075807f05223a84029842504a6135a03fcea300fe013400c80a50aae0aa4442864910410aa600c8ea30cf2208203fcea30c6e013400c80d5014603ac2ab800505be3a8421084bb048a0aa403f8daa8403158c25a875c81e30ffc07841d583aa0802145c4e51ce502fe01b80be822707740894273841a114a129c1171d4d0876021834483a700940e9409d8b0602720cec24b033903fe01280fe81bf037c67f4131826204d20e1c3c7052d06a60e181a8825313a42728e2c816301141928abd016204a210ac52b0579072e2c681a4822b0454021803b190904564388d22802b007c00a8115022e410c0e5410f821e1e120daca030032233a0d8c6710cda280a096d04f0a22109a094c0251df2029c0d881b5025a00a439a82810251078627d8f808373202c406419585fe1bb413c410f8ba217d42da8665035a1ef206fc6c91a11035e020803f2075033630781e0810f00fc10e8086818f11cc2388655015243d432f407581be031c1e48075089644e203ac04f019a405c063802501be0eec087844b01ae01d42bc81bf040a1082087c0cd018e065402980df009e112422590cd040a0a2a066c0c7032a014c06f84490776006408b81190c72112c066810f22720f140c590a7219a0a3c1858214818f065406f804f04a60ddc0dc80c7048e09b42ee88a08373013c06f825303ca405c0ca837705560bcc210419587920eb402980df078e0eec19381b9020200640c88195066a0d3c1aa82728373013c80b8449075a014c06f81b904a60be415543ad88920eb217cc1e5069e0b8417c842084e73b2c7a2827281bf014c06d8117064e0f1c1dd810101be065206bc1110146035a1e2c37f0cfd0c9e1dd83cb087a2e641938655078a218a1e5c04f113a424c5cf843d13010f1687a80bc8773377c70e8d311c4e16641dc425384a606dc14543b98fae1ee436a8ed50f022fd21d7c03f16d90eb60298892817b013c05e43a59bc6) (ReplayFast.packedGroup 6 0x310c0078d7f0a5e12f42de8d631bfe006c700802f04da36cc02d80391a4600d427482210eea1b4425987a50fae05a41bb8dd4805f003c6bf91210e9602aa007cdff1b6600bc6ea800f056e0b446ce87891c0100be01780391a4601ac0548db30072348c01a800f0a6e13941648dd5056e0b4473b8d9d1c02081c365402d8032023a007cdb3199600b46fe800f188600e4691824f0e7200bc29b86cb1c9609740058259013e3b9c27280871d2605bc18e402d805e14dc01c8d2309ca146c00d8e010f021b2c36886cf1c961c4c3cd825904da04ec6ea86230dc205f41a085610342134a007c0391a46332c01f802f0a6e13946d982f11baa39dc36586d30da21b3c72586ab0e261e6c12e8259001a09b4007851b00363d947008d630c461b840a4814b04e20d040f784d2801f00bc01c8d23007e139473b86cb1c963b9c64280450a6e096412e800f00163b8472287311bfa077c5908d6304e213f40f98617005a01a4264402d8bb637f401c8d23007e2e0c6f7802d0f1e3a5c1d1866d1fe61d1c3a486fd05c616747b4406b990a2cdc773402f9b6601ac15b80891c0201ac18780391a46332c3c080c3018e1b2c3788039005e33c41e688a6818f00e469187810da21e9409c8df9155e0e2c6ea40c399960224700806b061e031c6fc813913660b9c01c8d23011238043c086cf0f3614dc035830f018e37e41598dd50dc219b418b86cb0de204e40178d6310d6310c7228b8301863f0c28085d30625031e01c8d230f021b443d28aaf05663752061c0391a46022470087810d961bc4722802f1ac62a644358c42811301ac15c8db2810b10fc6fc406b9b3a0c446ea806b059636ca035c0391a4636740358ccb007e1394042406b80d632141888dd50072348c04480350153008c62140898622375401c8d2309ca0b5c042ce771c021b443d280391a460b146fd4071823e1aa2035cdb300d638040388dd506220ae46ce407185963802035c0391a4600ec2728e770d9e1e6c3ea8dfa8097025c7d2825a807300146d9402f85ce0bbc7f68d9c805b37bc0f08dfc804f30dc5f983b517c9009610e8e76803f150c2ba4017803e005c2644023802a119200dc43f07821124011801b081a105c077881a804707ac01184c7099a034c1124023887e113422483cd004a07ac00d84ed0b96009c15f82d5059600b401182150a1a0fcc150834706f6033422f8071106900b627685cb004e0b2c16a83350036112420b80b5081a10fc1e6802503d60fcc26291090a7e0cbc26b858f03a201ac04482c7026e03ac1218291185605941ce808102360aba013c01b089210341e68027057200b488484d70a7e163c0e882fb011100b600d8449082e009c27682b907821034054844d004a07ac01182150a1a141c14d8fb504320a341f8881d16821692013c01b0892105c22680271d460b6a013c5cb09da0f0400d8449081a07ac0138eb7004600b4186803905ea00ba01cc02509da03fc75b8005087e113422483cd00360fcc2d9851b0072059402589690e8a0d9c2d44039903a1082016c67d06160222013c0050782006c224843f089a0f341f9850d004e012c0aa4027803600941e684490a561434283843f0782131401382a10b66146c1e280cd037e00b44d9808f06d217a44d7402d800a1134224801b07e6049c0d288a6804f3fac183832a804b009400c83c1079a006c27685b30a360f1c8828eb710ce08945f79109004e135420685091d42034406780c909860fc421f881b1fd600b40ad81dd03ca11cc14685f31a8a00e2038ccbb00e2035c1cb87250e9e2d3406f4039803226cc0478321118217b401c87c3137a26ec48989b7077a251a016d0a711320842013c01b078e105a012c01907820f3400d83f309da146c15c82cb000a0b4401283c7056a3adc4338bef2212105c206850921ea032420d83f1005a3eac18681d9087e0474013804b9986348406b808511362d341cb84e319ee34046758d1b1a2a1c9429b859f04e5009e11c815f000a00644b085ad04d207d40d384891466249c8168a1e8037009c00d83c7087e1f2c06183c700361f2c01383c1055a036c054857301b2012c89740c387820f1c12380db1f6a0ab405485730cbd017671b8c52804f017400c801b079a0f041e384ed17de219c884910521ea1f2c758817109261134165830d21460ae440c85cb004e10fc0ee80c7066637ea02ec01900360f341e083c709da2fbc433910921ea1f2c7588eb902e201747508d4d038e37ea02ec7cb1d6205c475188a70239006e1e0805d1f6a13b400d81270186219c87a829a8187062406e405d879a0f041e38127030a30ac6de805d018636fc0c68dab05aa24f20c6cdb3006e138c73a872f0d3a24f475182d918fa32ec04c9100830b0f1c00d844d0312061416581a91d4606340d2c4e305722d346528d311a320fdc681418d9996348c6fa8dfb075e37520c4c44d079a0f1c2bf858d0b1e14ac0d28531059e11fc0c487a11a45062622683cd08fe0d62093c3c71b8e37fc0028b4d1a69030e1e38db3006e0e0c2a98d7709c60e643928729087e37040618c7d1d46181468340c3a1f2030c0938dab057e365a0c2d109089a0b2c75881a883030fcc71a83f882630c2c09841639a3230dc6ad8de1006a016c0ce4157887a34ba0a7cdfd1ac61cf4621413d85de0662092c3391925)))) (q (q (ReplayFast.packedGroup 6 0x14e4030878d03060bf201dc4df0111005601d8929002900ee02480c301be031c01d8b4d1a0d00ee2bf8009005e00ec6998e2921fe14d48908e14807703fc26f803b04461b3c366879b0d0a43f429384b109ee15447b08d6a81ff34d426c80ff0f321a1474783bf1a5503fe69a8e7d224234b2063c049018615fc06f80ff007600f46998cfb005e031a07fc0ff005e044c67d8d8f1b1a137c111902921fd044e0638d330bb238a2063c0c71a6a0db427b84fd1ec233ba063c4df1eda1b3c366879b0d0a39cc74790fd018d03fe8648e750e521e6c6bb8e731b8d012606180190afe037c00280ff0226014c004803d080a0124029800910760d62089c0050186094a07fc0051b8d030e079800501e6014c7f880f300a6002406180df007a09b473a87251c96044c13180fe8227371c0798053086e13c400480c301be00f473a87290f361c94725826d0afe096c5ae8dc91ce236ac15d82d31b2e025465d40f382260f1c079411381e6006c7648115001209b406f811707361c947258112822f03cc08b801b04fe00441bc4117879a03ca089c01101ff371c12d8d7681e715c438c8291081e0e4c01789a5136a26bc3f3839f134d03be5a68c0281bf03bc6368f8f01bd03c60ef89b281df001463e40df990a112464280df00a631b206fcc9b190a112c633802f190a10f40928c9481bb0e4c01740ad822602b40a840d986c2065206bccd91c4e34c470e84e9037102e627480b881a7337470f83391c49033e6368d35080e34c2066c3c11acd03261f486230939031e707904f1ad5030e1c98ec909c6137400d8e28816300f449a40039206000a055c67503622812054c0a107423792050c811071d027e3108dc2812f184c189408989b234d2017c02f010f112c004407b9a6e38ac1278c5480e7314c1498c36805f00240298009079200bc136800908fe01cc6a2807104fe371c683807b1aee13841368e770d96392c3dd8dbf081601d203dc57b1b8d01ce0178009010e0f1c628827f19f6083c6018d35194a11fc1368073011231b412d80970dd2027c03d81231a060ae4154407b8d5601ec345409f870a022e1dd8d2a80f701ec3f78142811333ec69a8d3309b201d41f9840b1a6234b43dd8e4b0f2e395c73e86af0ff501ce1478c5104fe33ec69a8d3309b209b404480731a5a1eec3748e4b0d1a1e5c03a83f301a243ec80d8d310906057a044c0f304061fbc0af408788fe00bc13680090072314413f806b010a13940438e771da21b2c4a18e4b0f7601cc07b408784fe09b473b8b690d96392c3dd8c4b00e7102c0398152810b3d3c714402f80120f2401740699b1a092c6a1402f801201a40174071852e006c6e4406b9b1a093c60f406980a604ec0e1402f802a002401780690036014c14b406980a6371c6d58dc908fe01a421e8ca509c211fc6978af3077101a62708e770da21e94557843d1b8100be00a8009078e00ba01cc3c7001100be0028c51005e00e4123405f80720bbc288813d0b22046414f403985de0df41bf8198805f0014628904f114604d2014c24706fe0c2c402401587920022007c247001719f411f8590801300e4691802f1bfa00241278c4303be36ca004c015015600246ff80391a46005464290d30d9639140078d7f224200a41788db2801337fc01c8d23002a321486986d30d361b2c7228009011e00bc6928dfd001e35fc6ea805f199608a40788df522421eac34b826d1ac60c3c11b817d0016152c880405f9b6637546ff80391a46005464290d30d963914004808f022a00bc6fe800f1afe0adc1688d9d1c02188c2cd84510a3a11d46fa912108360f0c014c02f001e01a46bf4015801e35fc00a80391a4600bc6fe8c430e721b2c72280290a86017c36887a51bfe37ec0358e010fb236cc2cd82b31b3901ae0078d7f002a00e4691802f1bfa310c39c86cb1c8a00a42a1805f1bf637d401c8d23005e37f462187390d961d3c15f8d9d204e021202fc0391a4637fc6ea8015188600d46fa8b6d1bf500a6017800f1afe1d2c095805e802b003c6bf80a7022e0c9480580b10336332c00a8dd5081a00e46918dff005e34940078d7f0d2e37ec187862702f900560078d7f022e02c466583250336029c0228039005e349410b8d23002a01c4014405f84da053a004c05f0072348c0178dfd0012310c127857f001e35fc12391210cfa01ac144859080bf00e4691802f1bfa0024621824f006a34940078d7f04da09fc6b184fd00b61dd2004c0190afe003c6bf80090d2e017c03580a7081a402a02fc02f001e35fc01c8cf104fe3d843f1826a801301dc0178019001e35fc01c808704da09fc14182610522358c67889b300be011419281cd001236ca02fc02f1bfa00e46918115134a22fc0ce805f0fc9021e2bf802f001e35fc01c9121048e19f42c88289120233c4035cdff1bea14d401c8d23190a0fe487f406984da09fc0a7402f879a00e4691801b1c0213a4621803500d2131427b850b0a1a359c6b188a7005e09b43ba40698072348c62180351bfe006c70080690afe16342c7806b010e358c26b805b011209b4148808b1baa0b24665880d0d96391411a82e70619022e27486230eea12c41b240899bfe006c700802f027612f46ea808b0c4626d2043c00f04c635fa035c00f1afe00e445380a11b6501a60078d7f007214bc25e85bd114e) (q (ReplayFast.packedGroup 6 0xbc00580b50032237c08486a10e3a281c74e8a2c8027008c0248029005e002c05a801100320cd41bb801311be281c08481fd0981004e009800280470124014802f0016004400c80390046036c01d8355142900ee1c98019055a089c02e403980060124014802f0016006c17280fb1855003e4f28a2d124e003c519400b801600f4601402380060124014802f07e60f3407740118006006c0188023005200bc1c98049002201c404f8dc68047008c00540318142041a014c0030072006445f81690522267c4d989af1222003e0fb80e5072601242bf90450eee1df437586a1021a452c01b80b5007a19ec69a83590be201e2003cfb51351000e00780290ae21c6402480f3052209b40018d3321ae00c401d80071b1a09fc02089af136a01b407c89a70846057c7ac840b00110106024804718a1001e00180491a6638a42bf828b0f3e001c3968e89005d00ee0018dc48053000c0148dc48063000c71481f1000638a400c84070802325c05e80088053000c0248d331c52435c2bf813b1bc2003c3138f970051004e00d86790c3d003e7118003803215fc28d80490006003c148857101e63d7c38c80b50cc6004c0188a01135e23642d58375049e3d1a018c7cd00b5004e009851b001e15c438c800300de15fc3138029936a00bc021840110bd004e009851b001e3d7c331804901e602d42b88719052209b400180190afe010402f803b00ee093c39c81630062084c367827f00121e6c014403b8a36000c0078291009203cc05a80191ebe198c01d8041935e093c020405f9dfe016e4d281b5140e093c08481ff1c823df2009c51b001e3d7c331804901e602d42b887190522000c86b8019066a004c0048031049e00ec020ca0111b23d1c1b7403b8afe3d145028295036900c64d289af136a108c77f4013866a0e4c02780bd005e01044d289af01f23bfa007c01301be01bc0078407000600f4017851b009200ec7b686cd0d0a0184004400f8006004c06f803d005e012401d800f1eda1b3c3cd800900de15fc73984ab1b1618842248d908053146c31b800300de012401d90d7003215fc018828b0826102c12a8d7a8027146c02490d700b6004c6288029052d004e00980092046000a02dc51b016a01dc009805b001215fc001900d0d9a1a140f48019048e22fc4cf867d02123a6434f8d271351016e02482470cfa1644033820880271124009404183d620fc7ac80ea806339f41458d888027003c001806f003215fc01880bd008214dc1c9802f00263b32020c393005e000c037857f010e0102018c0310012016c0048003003242e41f982270559016e00180430062003c037851b0afe091c33e859100ce01a429b84cf07e60d62018c00f000600c40049023049e01745a64031809200c423f800300de00642bf8393017a00bc020853706ca032c0099152808332bc6c88d8b1b1214d41fd83568063021c001806f0a3601242bf80430062093c035807b189e14dc04140318006010c03780190afe00c429b90b906ca0fcc28180a8806336446c584010c42115a009c3f300e9003e28d8013014e003a009d121000600f42bf8049007601bc06f802f1eda1b3c3cd81590012002c62583950776382a001c0490082033c024800300be021c652802f0082037c0058c030062030c037803b0afe022c3c687950f22393c3cd8e7319f6026c8908cef1a5a083402d87930c7618543ef8387013214d41ed8013020a040c0b085670242036202fc003009201040058c0301be01bc2bf910b017e17c4677809b19f5000e02080df0092002c601803100de00ec2bf8d1900be32940d180af2216449c00183590e5e12c44128081028d02be01780490082030c01d857f01161e443cd87fb00920104037857f019e12aa02fc0490082033c02f808681173a3c87e8d2b209e33ba02fc0490082002c601806f007615fc1cc87290f361fec255404180920104652801907dd01060248d070a36012404580c70012010401d839b0e521e6c037834d21ae006402f8c030996133c753840d173206dc13e405f80de146c024803b0afe02fc677805f0b2219f4123827f1ce633ea02fc51b0092435c00c864d0ae241d402f813b19f6340c19680af1a31022e0248d31087e022a063c0491a621124045c06f009200ec00c857f1a6e031c00480bd011634b2063cd3700820802045c6210a6a0fec2b1854d001200bc3cc86851d1e022a044c7970e9e1fd40ab406f8092022469a404980de0122044c08900120f24629821b018e021c66e4089843603b469a803d0a3603a428d87171ad6010c04440ed9a6a010c01d851b0afe383c07687170e9a15da076c03d0afe2c842f08c5281d30a6469a8b21010a05a2063c03b1a6a031c2248e2c818f01dc28d80850afe203481186cd00121a1474783bb1c1d02262bf813280c315fc1dd80e8807b2d341c987ca802b3e3c004400b879a005402480c301be04ec0058d331c5206a40ef8021010d002e00a80c3048e19f42c8855900323a6403b80490afe037c01d800b03be018401e80868017012401d80150186091c33e859100ce15ac2ac80190fc6002c74c837d027601dc2bf80df0c3201840178d3b10860e4c0d1815f0736105c0dd872f037a060434e86d51cfe21ca030c99f105a22fc48889a906c203b40fb884703b61a7c37587430f8209e420f90fd0a1e) (ReplayFast.packedGroup 6 0x1461a4800d01c209a2027c43f1fd5012e5bc819705120a0402a816c808b28cc4da817b145900fe1a7800a806700cc09f8318806f0d8487191110ef61ddc04e87bf1c8d008e01187008067129c3bc86b903fe012c0a081aa8047175c1af84a70ef21ed43bd87bf0dfa1ac43bb867305d6291c25180330182166c091807d0a421cf436e86db0d561e9437a814b0b820a9c04e862c803f000c615401d87561a0a00bc06b134d00262b080ba8007014400b83c90006008c8438417003a0114590806500c601ec033800b007601cc235801f035e017a001c00503be008c1f983c9000642e400440038006105a011c4cf07920f0c01d8fb50f9601dc03580a1139a00dc36389ca8033023c49289210a4a07fc0454003800610fc001801b001a349400483c3089a33cc0118e750e561dc439287311a66329400c804500d234ac27d85b31a5e1194698805700c60ecc03d8d190ff6069c248880f0289008e0068d35069a002200cc0f11a0d000e00c80030011006601f8061194a34dc36b872b0f4a1c94398839307060f3469984db011e2c3c05a8d070cda149428e85e7164234d427a8cef0b02083401182f104ea357c23281b70786165c02b81d31a5607b41d9810b003100fe0308ca51a6e1b5c39587a51a6a0fac3108d30801b1124001c44b0006337c71680531a6e00fc1c9802f009e430436586d31c9e1aac00680031c5a01d42058e190a6a389c1f983dd08c20a72001c4f3089601d420580031a6a32946988d2d09c218840448e56800710f41c9802f01a601d40948393005e102c1f9808f0006188404b853504ca0f2421d409799a60ce470840038416035c70e8bb51c26336410f866d0712166429a803f0d96156c3c282650a3a174c04b400180060002047c003011d01ae001806a8143000c190409f80061a9204ccc070c4621fc4598266812b097c0984093879230aa048c3ff0365023604d85de81171eb482e86450389020e2ea8ce3039e0212025c489094e1de43da86b90eee1c143c1866906ba18b418d817f223a17e438680b70c56166c0ae808305fa038c0254073882e017402c80728077000c01d4087834e0dca005c0030015021689d914a81070d8407282f680f704dc02c400f91123782000c001001d01e60008174801b0004006407383d60312038c0010a0501be000809080d70004116406980020752033c00108c5018600083ee80bf0004046405d80022d0202dc0010865016600080ea80a3000477a4049800243c2023c0012111010e00080a4803b07ac00e40418002419a01ec00101b500ee000829a8073000445f40378002231201ac00111bd00c600088d8805b0004455402b80022372013c00111a5008600088d480330004464401399da006c0bc8c3280230e0c3ee400f84fe090414f830b06fa0dfc0eb85110159002e150800180320014007802f0726063c0008c510022004a000c019000234d4007802f031e006c0108027066a002a013c0010032006c69b800f005e008465286d70e561e9439786ad0e4a1bc4398851b1a6a2c3c0c78c03005a346431180fd18b609d4681866d096616542cb83a707820c7c0668d2b0abe0ec2010c019001e000400d8d37005e063c60180371a6a0b2415b80c91a31002e159800a801f003c00c800100260ddc1808021038e34c2010c001031e329468c89a70472057c0d38d30801f001400c400180020a3c00940018042044401384e50052086c00c802d031e040401583ab209e314400780350b8a08846b486cb0da6160c34a8001048e0c2c08e89b3047a14744d58d431342117409781668057008408880290032063c1e78153072603440178187023a091a013c0291c52063c629821b020206441dd81e700110086010802f004e00641bb8168804300a40c78021010a408a010c4eb004e037c0c780290436040420280210162314404d806a804f037c01580310436063c118815f12a6101401384eb005204043ed86c1004202c401c809901ee1eac035403180560e4c20b87cb089a18e40188a148073356c1da8caa8057021c0d44029878e005200cc0191a0e371c0158dc509b2063c61581010fb600a200cc0391b8e00ac6e284d9031e30ac0808053003200247c18d4e807300ac0c78297003233f2015c3c700560f1c004801b1d92371c6e48b5d02023a8c02880df1fe232ec0588173012a36ac15d8d968057124c49e4019845600641818dc50053353c0c78c2b0a360404009828f209e0f3c6de80531d22341a011c547021d004e00c808f02d2004c2928a05029a008a009c019011e004c4d989a5071a2442009c019011e02ac0cf816b071a004c50040238032023c0b485251455004e50289170a4a41140fd90bf0ef6191479b400f831e30ac007805300260a3c1bb811d01ea244418589a1025a26cc12b802b1825004e00783930026021c5f94013802630dc01182cb18a9008e00780531806203436586f1002630dc4d289110566309409189730549004e0078335134a004c03986391369004e0298c0318a600fc27282b9184a110c626822f066e41b2007c18f001230ac002800e80230a3c059400fa046300a006c00d012639e406a400b9a6e300c65280591a05000e001801b03d618c400580110052006446f8081124d002e0088029005e000c00d8019002618e446f800b0522003a005c0490052))) (q (ReplayFast.packedGroup 5 0x114005834706a20d3c04f8314801b086c000800f05c20b740048071007609b402280068003001c0058377007600240078001078e006c1e081351f6a01843e580168003002c1bb800f000201fc009400180160c2c1bb837f007609b4004800f0006086c13f807f1a4a000401281350d96392c01b803d00b6010c2e58233048a06fc3074001807609b4030800d0001004e7c78c72801b000c0264009801e000c10d803b04da002400682db05ba01842d9801b000e004c13f8014801b00241f9800f04360034019806105c2006c0038b4d004500ce0068003001200ec13683f3043628d40038045003600ca022c003011a0052006c009001a013c003400980160fcc007800306ee3d24030800d000e0c2c09a801b169a1dfc6394001800628d410d8d251cee2d343658c731c9600040044033832639dc36586cf1c961e6c5a68032802b000c0288c2a801f00540068059002a0f1c001821b0076002c1b5804b056e0ae41be837f17d602e4003800f1cee1b443898045050e0a1404a830f067e017c1a040458172000c10d8beb0089012e10d804a809f00ec13683c70006086c676826300b9011673b800f009e01143fb86d1034621e202fc953010e188c66f4059802a0f1c159803b04da003402c809b000e0176028809280b3000c2ef800680a3000c10d85cd049e373c7688d78801f000c007404f8006086c02740379f1e00260018037049e0022027c059049e1c52020cf8f004500fe01f803c806f2f8c624825b183900ce10d801f1a9a31ec6dd809b00de35d2011c0030436200a004ce05009e3222003c9af011e00e4011800708f6071c33380091222010402480f9134e05dc4d480e7136641141ad80850efa01f43d48050800f00e4004800b02be0d3c00489110016008c0af803b136600cc4d185f906ba023c25387770ef61d7c33389ab20be17541d581ad0abe001a019c2050316010c0e04023809226d2004c049136a00e400580491222023c4d7806d105220b40198009134626cc047802307022682004cdd30efa1ea435087770dd612243338561001219dc8a680e51dae3fdc13d84d909fa3b9c37286d90d0a2a6429485d7006d0126024800a80670cec0194059995232b41248bf680af07fc0fd802c80ab023c49089250646246a022c099187500d649380450069014e29185490b0901460ff855f1f7e1f3c19482e90121013e7688d80809b44341278eac806705fc33384890065012e22488928093172c20c40479f6a00ea021c06100963a8402684bb068e0e042358059008e012402182450662028c32a828d0075012e235803b00b201741a38051009e0b941be837f0095) (q (ReplayFast.packedGroup 2 0xc04790e30efa1ea40ff8007006a014c00789250fe60154292888308da011c2f48547123a15741d5802f0b6a0044041400f8852001a006c921006226bc040801e8003000460140098006002c003830b000a247c06e8006800300a4003800d00120004227804080130004004800f04360b6c01d826d007e) (ReplayFast.packedGroup 1 0x2c00180090616001c00283cd00f2006404080008007012400680030072023c01585250ce600b402b8323004e011c00e80208007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22728 : (runProg 6 (evenMask 217) (s22728,get4 s22728 0) p22728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h84 h86 h88 h90 h100 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4100 u76 76) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1941,Z6754,Z1941,Z1941⟩,⟨(R u127 Z3153 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z158,Z4542,Z158,Z158⟩,⟨(R u88 Z1158 88),(R Z5834 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2357,(R (R Z6985 u40 40) u104 104),Z2357,Z2357⟩,Z3317⟩,⟨⟨Z353,(R Z4909 u76 76),Z353,Z353⟩,⟨Z1388,(R Z6186 u28 28),Z1388,Z1388⟩,⟨(R u49 Z2607 49),Z7216,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3578⟩,⟨⟨(R u15 Z622 15),Z5160,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,Z6540,Z1655,Z1655⟩,⟨Z2860,Z7450,Z2860,Z2860⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R (R (R Z5408 u22 22) u86 86) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2024 u104 104),(R Z6789 u110 110),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3194,(R (R Z7822 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z213 1),Z4708,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5960,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7033 u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3395⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1480,Z6256,Z1480,Z1480⟩,⟨Z2658,(R Z7246 u118 118),Z2658,Z2658⟩,Z3619⟩,⟨⟨Z683,(R (R (R Z5195 u22 22) u84 84) u86 86),Z683,Z683⟩,⟨(R u100 Z1751 100),(R Z6596 u118 118),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2940 113),(R (R (R Z7614 u40 40) u104 104) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4271 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z965 u84 84),(R Z5678 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6840,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z271 u22 22),(R Z4772 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1322 90),(R Z6056 u28 28),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2528 113),Z7120,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨Z470,(R (R Z5053 u76 76) u112 112),Z470,Z470⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6336 u110 110),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2744 113),Z7296,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩,⟨⟨(R Z721 u110 110),(R Z5249 u84 84),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R (R Z7667 u28 28) u40 40) u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4303 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z5748 u112 112) u124 124),Z1064,Z1064⟩,⟨Z2300,Z6884,Z2300,Z2300⟩,(R u127 Z3263 127)⟩,⟨⟨Z300,(R Z4832 u107 107),Z300,Z300⟩,⟨(R u90 Z1338 90),Z6132,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2546 49),(R Z7159 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3515⟩,⟨⟨(R u15 Z518 15),(R (R Z5087 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6468 u28 28) u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7351 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3722⟩,⟨⟨(R u79 Z749 79),(R (R Z5319 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1901,Z6720,Z1901,Z1901⟩,⟨(R u127 Z3057 127),(R (R Z7715 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4120 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5382 u22 22) u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1946 u40 40),Z6763,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z3164 127),(R Z7768 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z166 u36 36),Z4610,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1167,(R (R Z5859 u107 107) u112 112),Z1167,Z1167⟩,⟨Z2364,Z6998,Z2364,Z2364⟩,Z3324⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4916 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1393,Z6196,Z1393,Z1393⟩,⟨(R u113 Z2622 113),(R Z7232 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3593⟩,⟨⟨(R u79 Z646 79),Z5164,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6544 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7461 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5412 u22 22) u86 86) u112 112),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2029,(R Z6819 u28 28),Z2029,Z2029⟩,⟨Z3198,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z227 65),(R Z4732 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1262 90),Z5988,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7050,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3417⟩,⟨⟨(R u65 Z434 65),(R Z4991 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,Z6272,Z1493,Z1493⟩,⟨(R Z2671 u36 36),Z7256,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3635⟩,⟨⟨Z691,(R (R (R Z5200 u22 22) u84 84) u86 86),Z691,Z691⟩,⟨(R u106 Z1756 106),Z6608,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2953 113),Z7620,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4279 u22 22) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R Z5707 u124 124),Z973,Z973⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6846 u118 118),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3248 127)⟩,⟨⟨Z277,(R Z4783 u84 84),Z277,Z277⟩,⟨(R u90 Z1326 90),(R (R Z6076 u40 40) u104 104),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u113 Z2532 113),Z7129,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3467⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5061 u84 84),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1530,Z6412,Z1530,Z1530⟩,⟨Z2764,Z7321,Z2764,Z2764⟩,Z3684⟩,⟨⟨(R u15 Z728 15),(R Z5267 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6658 u110 110),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u90 Z3009 90),(R (R (R Z7672 u28 28) u40 40) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4310 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),Z5791,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2318,Z6901,Z2318,Z2318⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z315 15),(R Z4855 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1355,(R (R Z6143 u40 40) u104 104),Z1355,Z1355⟩,⟨(R u49 Z2550 49),(R Z7176 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3524⟩,⟨⟨(R u79 Z550 79),(R Z5134 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6482 u28 28),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2829,(R (R Z7380 u40 40) u104 104),Z2829,Z2829⟩,Z3739⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5346 u22 22) u86 86) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1918,Z6728,Z1918,Z1918⟩,⟨(R Z3092 u44 44),(R Z7727 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4144,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5387 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6769,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3177,(R (R Z7797 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4648,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1217 88),(R Z5870 u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2374 u42 42),Z7015,(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3351⟩,⟨⟨(R u88 Z382 88),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1452,(R (R Z6206 u40 40) u104 104),Z1452,Z1452⟩,⟨(R u113 Z2633 113),(R Z7237 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3601⟩,⟨⟨(R u79 Z657 79),(R Z5183 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6562 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7473 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4218 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R (R Z5416 u22 22) u86 86),Z935,Z935⟩,⟨(R Z2105 u42 42),(R (R Z6827 u28 28) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7852 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4750 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R (R Z6003 u40 40) u104 104),Z1287,Z1287⟩,⟨(R u49 Z2514 49),(R Z7078 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3434⟩,⟨⟨(R u65 Z446 65),(R Z5009 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,Z6292,Z1497,Z1497⟩,⟨Z2700,(R (R (R Z7274 u40 40) u104 104) u110 110),Z2700,Z2700⟩,Z3642⟩,⟨⟨Z702,(R (R (R Z5205 u22 22) u84 84) u86 86),Z702,Z702⟩,⟨(R Z1788 u36 36),(R (R Z6631 u40 40) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2961,(R Z7642 u28 28),Z2961,Z2961⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4290 u22 22) u86 86) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z991 u24 24) u28 28),(R Z5723 u124 124),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6866 u40 40) u104 104),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u127 Z3252 127)⟩,⟨⟨Z288,(R (R Z4790 u22 22) u86 86),Z288,Z288⟩,⟨(R u90 Z1330 90),Z6104,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2536 113),(R Z7141 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3493⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z5069 u84 84) u112 112),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1539 90),Z6426,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2776 u22 22),(R Z7340 u28 28),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3699⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5299 u84 84) u107 107) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,⟨(R u63 Z3019 63),(R (R Z7687 u28 28) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4448 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R Z5807 u112 112),Z1142,Z1142⟩,⟨(R Z2343 u110 110),Z6921,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z331 79),(R Z4893 u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R Z6154 u110 110),Z1371,Z1371⟩,⟨(R u113 Z2576 113),(R Z7184 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3553⟩,⟨⟨Z576,(R Z5142 u107 107),Z576,Z576⟩,⟨(R Z1629 u28 28),(R (R Z6505 u40 40) u104 104),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u127 Z2841 127),Z7396,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩,⟨⟨(R u15 Z760 15),(R (R Z5354 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z6738,Z1923,Z1923⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7737 u110 110),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4168 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5394 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,Z6778,Z1989,Z1989⟩,⟨Z3186,(R (R Z7802 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z201 1),(R Z4694 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5879,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3375⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1465,(R Z6228 u118 118),Z1465,Z1465⟩,⟨Z2645,(R (R Z7241 u40 40) u104 104),Z2645,Z2645⟩,Z3615⟩,⟨⟨Z669,(R Z5189 u112 112),Z669,Z669⟩,⟨(R Z1735 u36 36),Z6572,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z7581 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4266 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z5654,Z941,Z941⟩,⟨(R u106 Z2116 106),(R Z6835 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R (R Z3228 u110 110) u118 118)⟩,⟨⟨Z256,Z4763,Z256,Z256⟩,⟨(R u90 Z1318 90),Z6028,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2524 49),(R Z7103 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,(R (R Z6323 u40 40) u104 104),Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R Z7287 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩,⟨⟨Z714,(R Z5214 u84 84),Z714,Z714⟩,⟨(R Z1817 u107 107),(R (R (R Z6640 u40 40) u104 104) u110 110),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2986 u42 42),(R Z7649 u28 28),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1045 u22 22),(R Z5742 u107 107),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2211 u44 44),(R (R Z6879 u110 110) u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4795 u22 22) u86 86) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u90 Z1334 90),Z6120,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2542 49),(R (R (R Z7154 u40 40) u104 104) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3500⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R Z5083 u22 22) u86 86),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1553,(R Z6452 u28 28),Z1553,Z1553⟩,⟨Z2806,Z7345,Z2806,Z2806⟩,Z3706⟩,⟨⟨(R u79 Z745 79),(R (R Z5309 u84 84) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1893,Z6713,Z1893,Z1893⟩,⟨(R u63 Z3030 63),Z7694,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3883⟩⟩,⟨⟨⟨Z146,Z4512,Z146,Z146⟩,⟨(R Z1153 u24 24),(R Z5813 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2350,(R (R Z6964 u40 40) u104 104),Z2350,Z2350⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z4899 u112 112) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,Z6168,Z1381,Z1381⟩,⟨(R u49 Z2595 49),Z7194,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3561⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5146 u124 124),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u88 Z1646 88),(R Z6518 u110 110),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z2850 127),(R Z7431 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩,⟨⟨(R u15 Z764 15),(R (R Z5364 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1931,(R Z6746 u118 118),Z1931,Z1931⟩,⟨(R u63 Z3128 63),(R (R Z7748 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4104 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R Z5370 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1942,(R (R Z6757 u40 40) u104 104),Z1942,Z1942⟩,⟨(R u127 Z3154 127),(R (R Z7764 u110 110) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z162,Z4590,Z162,Z162⟩,⟨(R u88 Z1159 88),(R Z5837 u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2358,Z6989,Z2358,Z2358⟩,Z3318⟩,⟨⟨Z354,(R Z4910 u76 76),Z354,Z354⟩,⟨Z1389,(R Z6188 u28 28),Z1389,Z1389⟩,⟨(R u49 Z2608 49),(R (R Z7220 u40 40) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3579⟩,⟨⟨(R u15 Z630 15),(R Z5161 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6541 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2870,(R Z7451 u118 118),Z2870,Z2870⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4180,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z888 u26 26),(R (R Z5409 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2025 u104 104),Z6790,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3195,(R (R (R Z7827 u40 40) u104 104) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z221 65),(R Z4710 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5980,Z1235,Z1235⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7034 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3397⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,Z6264,Z1481,Z1481⟩,⟨Z2660,(R (R Z7250 u40 40) u104 104),Z2660,Z2660⟩,Z3620⟩,⟨⟨Z688,(R (R (R Z5196 u22 22) u84 84) u86 86),Z688,Z688⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6600,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u113 Z2943 113),(R (R Z7615 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4272 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z5679,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2170 106),(R (R Z6841 u40 40) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z272 u22 22),(R Z4773 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1323 90),Z6062,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2529 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3463⟩,⟨⟨(R Z480 u26 26),(R Z5055 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6348,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2745 113),(R (R Z7300 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3680⟩,⟨⟨(R Z722 u110 110),(R Z5257 u84 84),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6650 u40 40) u104 104),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R (R (R Z7669 u28 28) u40 40) u104 104) u110 110),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4304 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R Z5749 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2301,Z6888,Z2301,Z2301⟩,Z3264⟩,⟨⟨(R u15 Z305 15),Z4837,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1339 90),Z6136,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2547 49),(R (R Z7168 u110 110) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3517⟩,⟨⟨(R u15 Z519 15),Z5093,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6470 u28 28),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2821 63),(R (R Z7355 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3724⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1905,Z6721,Z1905,Z1905⟩,⟨(R u127 Z3062 127),(R (R (R Z7716 u40 40) u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4126 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5384 u22 22) u86 86) u107 107),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1957,Z6764,Z1957,Z1957⟩,⟨(R u127 Z3165 127),(R (R Z7769 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z167 u36 36),Z4617,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1171,(R (R Z5864 u112 112) u124 124),Z1171,Z1171⟩,⟨Z2368,(R Z6999 u118 118),Z2368,Z2368⟩,Z3325⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4917 u76 76) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1421 90),Z6200,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2623 113),(R (R Z7234 u28 28) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3595⟩,⟨⟨(R u79 Z647 79),(R Z5178 u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7470 u40 40) u104 104) u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),Z917,Z917⟩,⟨Z2083,(R (R (R Z6822 u28 28) u40 40) u104 104),Z2083,Z2083⟩,⟨Z3200,(R (R Z7831 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1264 90),Z5990,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2510 49),(R (R Z7061 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3418⟩,⟨⟨(R u65 Z437 65),(R Z5001 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R Z6280 u110 110),Z1494,Z1494⟩,⟨(R u100 Z2679 100),(R (R Z7258 u40 40) u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3637⟩,⟨⟨Z693,(R (R (R (R Z5202 u22 22) u84 84) u86 86) u107 107),Z693,Z693⟩,⟨Z1765,(R Z6624 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2955 113),(R (R (R Z7636 u28 28) u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4280 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z5717,Z974,Z974⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6856 u40 40) u104 104),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z282,(R (R Z4786 u22 22) u86 86),Z282,Z282⟩,⟨(R u90 Z1327 90),Z6078,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u113 Z2533 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3488⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5062 u84 84),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1532 90),Z6416,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2767,(R (R Z7325 u40 40) u104 104),Z2767,Z2767⟩,Z3686⟩,⟨⟨(R u15 Z729 15),(R Z5277 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u100 Z1860 100),(R Z6660 u110 110),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R (R Z7683 u28 28) u110 110) u118 118),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4312 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R Z5792 u112 112),Z1075,Z1075⟩,⟨Z2319,(R Z6905 u28 28),Z2319,Z2319⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z318 15),Z4858,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1364 u28 28),(R (R Z6144 u40 40) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2551 49),Z7177,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536⟩,⟨⟨(R u79 Z555 79),Z5135,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R (R Z6488 u28 28) u118 118),Z1606,Z1606⟩,⟨(R u127 Z2834 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3741⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1919,Z6731,Z1919,Z1919⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7730 u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4146,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5388 u22 22) u86 86) u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z6772 u40 40) u104 104),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3182,(R (R (R Z7799 u40 40) u104 104) u110 110),Z3182,Z3182⟩⟩,⟨⟨Z194,(R Z4676 u107 107),Z194,Z194⟩,⟨(R u88 Z1218 88),(R (R Z5871 u112 112) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2401,(R (R Z7016 u40 40) u104 104),Z2401,Z2401⟩,Z3352⟩,⟨⟨(R u88 Z385 88),(R (R Z4924 u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1453,(R (R Z6208 u40 40) u104 104),Z1453,Z1453⟩,⟨(R u113 Z2634 113),Z7238,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3602⟩,⟨⟨(R u79 Z658 79),(R Z5185 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z6564 u118 118),Z1712,Z1712⟩,⟨Z2912,(R Z7485 u110 110),Z2912,Z2912⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4254 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z937,(R (R (R Z5417 u22 22) u86 86) u124 124),Z937,Z937⟩,⟨(R Z2107 u42 42),(R Z6828 u28 28),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3225 u118 118)⟩,⟨⟨Z244,(R Z4751 u84 84),Z244,Z244⟩,⟨(R u90 Z1315 90),Z6006,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u49 Z2515 49),Z7097,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3437⟩,⟨⟨(R u65 Z447 65),(R Z5011 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z6304 u28 28),Z1499,Z1499⟩,⟨(R u49 Z2701 49),(R (R Z7275 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3644⟩,⟨⟨Z705,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z705,Z705⟩,⟨(R Z1789 u36 36),(R (R Z6632 u40 40) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2965,(R (R (R Z7645 u28 28) u40 40) u104 104),Z2965,Z2965⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4292 u22 22) u86 86) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z5724,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2203,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2203,Z2203⟩,(R u127 Z3253 127)⟩,⟨⟨Z291,(R (R Z4791 u22 22) u86 86),Z291,Z291⟩,⟨(R u90 Z1331 90),Z6108,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2537 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩,⟨⟨(R u90 Z502 90),(R Z5072 u84 84),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1542,Z6428,Z1542,Z1542⟩,⟨(R Z2777 u22 22),(R (R Z7341 u28 28) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3701⟩,⟨⟨(R u79 Z742 79),(R (R Z5303 u84 84) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,(R Z6700 u110 110),Z1873,Z1873⟩,⟨(R u63 Z3023 63),Z7689,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4492 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,(R Z5809 u124 124),Z1145,Z1145⟩,⟨(R Z2344 u110 110),Z6929,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z334 79),(R Z4894 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,(R Z6156 u110 110),Z1375,Z1375⟩,⟨(R u113 Z2577 113),(R Z7186 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3557⟩,⟨⟨(R Z586 u28 28),Z5143,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1630 u24 24),(R (R Z6507 u40 40) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2846 127),(R (R Z7416 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3747⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1924,(R (R Z6741 u40 40) u104 104),Z1924,Z1924⟩,⟨Z3124,(R Z7739 u118 118),Z3124,Z3124⟩,(R (R (R Z4057 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R (R (R Z5404 u22 22) u86 86) u107 107) u112 112),Z864,Z864⟩,⟨Z1990,Z6782,Z1990,Z1990⟩,⟨Z3188,(R Z7814 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z206 1),(R Z4696 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5915,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7021 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3378⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1470,Z6232,Z1470,Z1470⟩,⟨Z2647,Z7242,Z2647,Z2647⟩,Z3616⟩,⟨⟨Z671,Z5191,Z671,Z671⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6575 u40 40) u104 104),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2921 49),Z7585,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4268 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R Z5659 u112 112),Z960,Z960⟩,⟨(R Z2135 u107 107),Z6836,(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R (R Z3229 u110 110) u118 118)⟩,⟨⟨Z262,(R Z4764 u112 112),Z262,Z262⟩,⟨(R u90 Z1319 90),Z6030,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u113 Z2525 113),(R (R (R Z7111 u28 28) u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3454⟩,⟨⟨Z455,(R (R Z5047 u76 76) u112 112),Z455,Z455⟩,⟨Z1510,(R (R Z6324 u40 40) u104 104),Z1510,Z1510⟩,⟨(R u113 Z2738 113),(R Z7290 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨Z718,(R Z5235 u84 84),Z718,Z718⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z6643 u40 40) u104 104),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2987 u26 26),(R (R Z7650 u28 28) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R Z5743 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6881 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z297 u86 86),(R (R Z4796 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u90 Z1335 90),Z6125,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u49 Z2543 49),(R (R Z7155 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3503⟩,⟨⟨Z512,(R (R (R Z5084 u22 22) u86 86) u112 112),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6454 u28 28),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2808 63),(R (R Z7346 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3716⟩,⟨⟨(R u79 Z746 79),(R (R Z5310 u84 84) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1894,Z6714,Z1894,Z1894⟩,⟨(R u63 Z3031 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3884⟩⟩,⟨⟨⟨Z149,Z4518,Z149,Z149⟩,⟨(R Z1154 u24 24),(R (R Z5824 u107 107) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2351,(R Z6972 u28 28),Z2351,Z2351⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z343 79),(R Z4900 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z6172,Z1382,Z1382⟩,⟨(R u49 Z2597 49),(R (R Z7195 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3572⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5147,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u88 Z1647 88),(R Z6519 u110 110),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z2852 127),(R (R Z7437 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩,⟨⟨(R u15 Z765 15),(R (R Z5365 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1932,Z6749,Z1932,Z1932⟩,⟨(R u63 Z3140 63),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4112 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R (R (R Z5371 u22 22) u86 86) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1943,(R Z6760 u110 110),Z1943,Z1943⟩,⟨(R u127 Z3162 127),(R Z7766 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4600 u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1161 88),(R (R Z5853 u107 107) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2362,(R (R Z6994 u40 40) u104 104),Z2362,Z2362⟩,Z3320⟩,⟨⟨Z364,(R Z4912 u76 76),Z364,Z364⟩,⟨Z1390,Z6190,Z1390,Z1390⟩,⟨(R u49 Z2610 49),(R Z7228 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u15 Z634 15),Z5162,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6542 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7452,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4184 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5410 u22 22) u86 86) u124 124),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2027 u104 104),(R (R Z6811 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3196,(R (R (R (R Z7828 u40 40) u104 104) u110 110) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z225 65),(R Z4718 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R Z5982 u28 28),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2477 u44 44),(R (R Z7046 u40 40) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3399⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R (R Z6266 u40 40) u104 104),Z1482,Z1482⟩,⟨Z2665,Z7254,Z2665,Z2665⟩,Z3632⟩,⟨⟨Z689,(R (R (R Z5197 u22 22) u84 84) u86 86),Z689,Z689⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z6603 u40 40) u104 104),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u113 Z2947 113),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4277 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5704 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2171 106),(R Z6844 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z273 u22 22),(R Z4775 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1324 90),(R (R Z6074 u40 40) u104 104),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2530 113),Z7122,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3464⟩,⟨⟨(R Z481 u42 42),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6402 u28 28),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2750 u118 118),Z7304,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3682⟩,⟨⟨(R Z723 u110 110),(R Z5259 u84 84),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u100 Z1854 100),(R (R Z6651 u40 40) u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u90 Z2998 90),(R (R (R Z7670 u28 28) u40 40) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),Z5751,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2314,Z6891,Z2314,Z2314⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z308 15),Z4850,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1340 90),Z6140,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u49 Z2548 49),Z7173,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3519⟩,⟨⟨(R u15 Z525 15),Z5118,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6472 u28 28),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2824 63),Z7361,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3733⟩,⟨⟨(R u79 Z751 79),(R (R Z5326 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1906,(R (R Z6724 u40 40) u104 104),Z1906,Z1906⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7717 u40 40) u104 104),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R (R Z3988 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4128 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5385 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z6767 u28 28),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u127 Z3166 127),(R (R (R Z7778 u40 40) u104 104) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u100 Z174 100),Z4620,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1181,(R Z5865 u112 112),Z1181,Z1181⟩,⟨(R Z2369 u42 42),Z7000,(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3326⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4918 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6204,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2624 113),(R Z7235 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3596⟩,⟨⟨(R u79 Z648 79),(R (R Z5179 u107 107) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6548,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u88 Z2892 88),(R (R Z7471 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (R (R Z5414 u22 22) u86 86) u112 112),Z922,Z922⟩,⟨Z2095,(R (R Z6825 u28 28) u110 110),Z2095,Z2095⟩,⟨Z3201,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z237 65),(R Z4740 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1265 90),Z5992,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2511 49),Z7065,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3420⟩,⟨⟨(R u65 Z440 65),(R Z5003 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,Z6283,Z1495,Z1495⟩,⟨(R u100 Z2685 100),(R (R Z7265 u40 40) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3639⟩,⟨⟨Z694,(R (R (R Z5203 u22 22) u84 84) u86 86),Z694,Z694⟩,⟨(R Z1786 u36 36),Z6628,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2956 113),(R (R Z7639 u28 28) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4282 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5720,Z980,Z980⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6863 u40 40) u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3250 127)⟩,⟨⟨Z284,(R (R Z4787 u22 22) u86 86),Z284,Z284⟩,⟨(R u90 Z1328 90),Z6080,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2534 113),(R Z7133 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3489⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5064 u84 84),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1533 90),(R (R Z6422 u40 40) u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2774,(R Z7333 u28 28),Z2774,Z2774⟩,Z3688⟩,⟨⟨(R u15 Z731 15),(R (R Z5281 u84 84) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6668 u118 118),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7684 u28 28) u110 110),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4320,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z5802 u107 107),Z1129,Z1129⟩,⟨Z2339,(R (R Z6910 u40 40) u104 104),Z2339,Z2339⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z320 15),(R Z4872 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1366 u28 28),Z6148,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2569 113),Z7178,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3540⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5136 u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6490 u28 28),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u127 Z2837 127),(R Z7392 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3742⟩,⟨⟨(R u79 Z757 79),(R (R Z5349 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1920,Z6732,Z1920,Z1920⟩,⟨(R (R Z3095 u28 28) u44 44),Z7731,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5389 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6775 u110 110),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3184,(R (R Z7800 u40 40) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u1 Z195 1),(R Z4684 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1228 88),(R Z5872 u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3357⟩,⟨⟨Z390,(R (R (R Z4940 u22 22) u76 76) u86 86),Z390,Z390⟩,⟨Z1455,Z6212,Z1455,Z1455⟩,⟨(R u113 Z2635 113),Z7239,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨(R u79 Z659 79),Z5186,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1733 u36 36) u42 42),Z6566,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2914 49),(R Z7568 u28 28),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4256 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,Z5463,Z938,Z938⟩,⟨(R Z2108 u42 42),Z6829,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3226 u110 110)⟩,⟨⟨Z247,(R (R Z4752 u22 22) u86 86),Z247,Z247⟩,⟨(R u90 Z1316 90),(R Z6024 u118 118),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u49 Z2518 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3439⟩,⟨⟨(R u65 Z449 65),(R Z5024 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z6312,Z1500,Z1500⟩,⟨(R u49 Z2706 49),(R (R (R Z7276 u40 40) u104 104) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨Z708,(R (R (R Z5207 u22 22) u84 84) u86 86),Z708,Z708⟩,⟨(R u100 Z1797 100),(R (R (R Z6637 u40 40) u104 104) u110 110),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2966,(R Z7646 u28 28),Z2966,Z2966⟩,Z3847⟩⟩,⟨⟨⟨Z87,(R (R Z4294 u22 22) u86 86),Z87,Z87⟩,⟨Z1023,Z5731,Z1023,Z1023⟩,⟨Z2204,(R (R Z6868 u40 40) u104 104),Z2204,Z2204⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4793 u22 22) u86 86) u107 107),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1332 90),Z6112,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2538 113),(R Z7148 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩,⟨⟨(R u106 Z503 106),(R (R Z5077 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u90 Z1545 90),(R Z6434 u110 110),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2778 u22 22),(R Z7342 u28 28),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3703⟩,⟨⟨(R u79 Z743 79),(R (R Z5307 u84 84) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1879,(R Z6710 u118 118),Z1879,Z1879⟩,⟨(R u63 Z3024 63),(R (R Z7690 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3881⟩⟩,⟨⟨⟨Z139,Z4496,Z139,Z139⟩,⟨Z1148,Z5810,Z1148,Z1148⟩,⟨(R Z2345 u110 110),Z6936,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z335 79),(R Z4896 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,(R Z6162 u118 118),Z1376,Z1376⟩,⟨(R Z2593 u118 118),Z7187,(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3559⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5144 u112 112),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z6508 u40 40) u104 104),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u127 Z2847 127),(R Z7424 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩,⟨⟨(R u15 Z762 15),(R (R Z5360 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1929,(R Z6744 u110 110),Z1929,Z1929⟩,⟨(R u63 Z3125 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4174 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5405 u22 22) u86 86) u107 107),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2001 u40 40),Z6783,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3190,(R (R (R Z7819 u40 40) u104 104) u110 110),Z3190,Z3190⟩⟩,⟨⟨(R u1 Z207 1),Z4698,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5958,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7031 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3380⟩,⟨⟨(R Z401 u104 104),(R (R (R (R Z4946 u22 22) u76 76) u86 86) u107 107),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1471,Z6244,Z1471,Z1471⟩,⟨Z2652,(R Z7244 u110 110),Z2652,Z2652⟩,Z3617⟩,⟨⟨Z676,(R Z5192 u124 124),Z676,Z676⟩,⟨(R Z1737 u42 42),(R (R Z6576 u40 40) u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2930 49),(R (R Z7590 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4269 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5660,Z961,Z961⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6837 u118 118),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z268 u22 22),Z4767,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1320 90),Z6036,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2526 113),(R (R Z7114 u28 28) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨Z459,(R Z5050 u76 76),Z459,Z459⟩,⟨Z1516,Z6328,Z1516,Z1516⟩,⟨(R u113 Z2739 113),Z7291,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3666⟩,⟨⟨(R Z719 u110 110),(R Z5239 u84 84),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u100 Z1847 100),(R (R Z6644 u40 40) u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R (R Z7653 u28 28) u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4301 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),Z5746,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),Z6882,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4797 u22 22) u86 86) u124 124),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u90 Z1336 90),Z6126,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u49 Z2544 49),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩,⟨⟨(R u15 Z513 15),(R (R Z5085 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6465 u28 28) u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2811 63),(R Z7349 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3718⟩,⟨⟨(R u79 Z747 79),(R (R Z5316 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,Z6715,Z1896,Z1896⟩,⟨(R u63 Z3036 63),(R Z7708 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3885⟩⟩,⟨⟨⟨Z152,Z4534,Z152,Z152⟩,⟨Z1155,(R Z5827 u107 107),Z1155,Z1155⟩,⟨Z2352,(R (R (R Z6975 u28 28) u40 40) u104 104),Z2352,Z2352⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z344 79),(R Z4903 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,Z6176,Z1383,Z1383⟩,⟨(R u49 Z2598 49),Z7199,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩,⟨⟨Z618,Z5157,Z618,Z618⟩,⟨(R u88 Z1649 88),Z6532,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2855,Z7441,Z2855,Z2855⟩,Z3761⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5367 u22 22) u86 86) u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1933,(R Z6752 u28 28),Z1933,Z1933⟩,⟨(R u127 Z3151 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4116 u76 76) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z792 79),(R (R Z5372 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1944,(R Z6762 u118 118),Z1944,Z1944⟩,⟨(R u127 Z3163 127),Z7767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z165 u36 36),Z4604,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1162 88),(R Z5856 u107 107),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2363,(R Z6997 u110 110),Z2363,Z2363⟩,Z3323⟩,⟨⟨(R Z374 u24 24),(R (R Z4915 u76 76) u107 107),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,Z6192,Z1392,Z1392⟩,⟨(R u113 Z2621 113),(R (R (R Z7231 u28 28) u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3591⟩,⟨⟨(R u79 Z645 79),(R Z5163 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6543 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7459 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4188,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z910 90),(R (R Z5411 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2028 u104 104),(R Z6816 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3197,(R (R (R Z7829 u40 40) u104 104) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z226 65),(R Z4720 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),Z5986,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2478 u40 40),(R Z7049 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3412⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,(R (R Z6268 u40 40) u104 104),Z1492,Z1492⟩,⟨(R Z2670 u36 36),(R Z7255 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3633⟩,⟨⟨Z690,(R (R (R Z5199 u22 22) u84 84) u86 86),Z690,Z690⟩,⟨(R u106 Z1755 106),(R (R Z6604 u40 40) u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2952 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4278 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5706,Z969,Z969⟩,⟨(R u106 Z2172 106),Z6845,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3247 63)⟩,⟨⟨Z275,(R (R Z4780 u84 84) u112 112),Z275,Z275⟩,⟨(R u90 Z1325 90),(R (R Z6075 u40 40) u104 104),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u113 Z2531 113),(R Z7124 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5060 u84 84),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1527 90),Z6406,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2755,(R Z7305 u118 118),Z2755,Z2755⟩,Z3683⟩,⟨⟨(R u15 Z727 15),(R (R Z5264 u84 84) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6652 u40 40) u104 104),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R (R (R Z7671 u28 28) u40 40) u104 104) u118 118),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R Z5752 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2316,(R (R Z6894 u40 40) u104 104),Z2316,Z2316⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z309 15),Z4854,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z6142 u40 40) u104 104),Z1341,Z1341⟩,⟨(R u49 Z2549 49),Z7175,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3521⟩,⟨⟨(R u15 Z531 15),Z5129,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6478 u28 28) u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2826 63),(R (R Z7363 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩,⟨⟨(R u79 Z753 79),(R (R Z5343 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R Z6727 u110 110),Z1911,Z1911⟩,⟨Z3073,(R Z7719 u110 110),Z3073,Z3073⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4132,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5386 u22 22) u86 86) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6768,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3175,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u100 Z180 100),(R Z4628 u107 107),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u88 Z1216 88),(R Z5868 u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2370 u42 42),(R (R Z7009 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3327⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4920 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1447,(R (R Z6205 u40 40) u104 104),Z1447,Z1447⟩,⟨(R u113 Z2632 113),(R (R Z7236 u28 28) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3598⟩,⟨⟨(R u79 Z656 79),(R Z5182 u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6556 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u88 Z2903 88),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3794⟩⟩,⟨⟨⟨Z35,(R Z4196 u84 84),Z35,Z35⟩,⟨Z934,(R (R (R Z5415 u22 22) u86 86) u124 124),Z934,Z934⟩,⟨(R Z2104 u42 42),(R Z6826 u28 28),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3203,(R Z7850 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4747 u76 76) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),(R (R Z6002 u40 40) u104 104),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2512 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3432⟩,⟨⟨(R u65 Z441 65),(R (R Z5008 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z6288 u118 118),Z1496,Z1496⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z7272 u40 40) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3641⟩,⟨⟨Z695,(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),Z695,Z695⟩,⟨(R Z1787 u36 36),(R (R Z6630 u40 40) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2958 113),(R (R Z7641 u28 28) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4284 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,(R Z5721 u112 112),Z986,Z986⟩,⟨(R u106 Z2182 106),(R (R (R Z6865 u40 40) u104 104) u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3251 127)⟩,⟨⟨Z286,(R (R Z4788 u22 22) u86 86),Z286,Z286⟩,⟨(R u90 Z1329 90),Z6098,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2535 113),(R Z7135 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3491⟩,⟨⟨(R u106 Z492 106),(R (R Z5067 u84 84) u107 107),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u90 Z1538 90),(R (R Z6423 u40 40) u104 104),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2775 u22 22),(R (R (R Z7336 u28 28) u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3697⟩,⟨⟨(R u15 Z735 15),(R Z5284 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6670,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z3018,(R (R Z7685 u28 28) u118 118),Z3018,Z3018⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4368,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R (R Z5803 u107 107) u112 112),Z1141,Z1141⟩,⟨(R Z2342 u110 110),Z6914,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z4890 u107 107) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,(R Z6153 u110 110),Z1369,Z1369⟩,⟨(R u113 Z2571 113),(R (R Z7181 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3542⟩,⟨⟨Z567,Z5139,Z567,Z567⟩,⟨(R (R Z1628 u24 24) u28 28),Z6496,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u127 Z2840 127),(R Z7395 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩,⟨⟨(R u15 Z759 15),(R (R Z5352 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,Z6737,Z1922,Z1922⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7734 u40 40) u104 104),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4160,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z6777 u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3185,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u1 Z200 1),(R Z4692 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5875,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7019 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3372⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1456,(R Z6220 u110 110),Z1456,Z1456⟩,⟨(R u113 Z2636 113),Z7240,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩,⟨⟨(R u79 Z660 79),(R (R Z5188 u112 112) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6568,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2917 49),(R (R (R Z7571 u28 28) u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4262 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z5599,Z940,Z940⟩,⟨(R u106 Z2115 106),(R (R Z6832 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R (R Z3227 u110 110) u118 118)⟩,⟨⟨Z249,(R Z4762 u107 107),Z249,Z249⟩,⟨(R u90 Z1317 90),Z6026,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2519 49),Z7101,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3451⟩,⟨⟨(R u65 Z450 65),(R (R Z5025 u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R (R Z6322 u40 40) u104 104),Z1503,Z1503⟩,⟨(R u49 Z2707 49),(R (R Z7277 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨Z711,(R Z5209 u84 84),Z711,Z711⟩,⟨(R u100 Z1798 100),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2976,(R (R Z7648 u28 28) u110 110),Z2976,Z2976⟩,Z3848⟩⟩,⟨⟨⟨Z88,(R (R Z4296 u22 22) u86 86),Z88,Z88⟩,⟨Z1038,(R (R Z5739 u107 107) u112 112),Z1038,Z1038⟩,⟨(R Z2210 u44 44),(R Z6878 u110 110),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3255 127)⟩,⟨⟨Z295,(R (R Z4794 u22 22) u86 86),Z295,Z295⟩,⟨(R u90 Z1333 90),Z6118,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2540 113),(R Z7150 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z5079 u22 22) u86 86),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R Z1550 u86 86),Z6448,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2779 u22 22),Z7343,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3704⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1881,(R Z6712 u118 118),Z1881,Z1881⟩,⟨(R u63 Z3025 63),(R Z7693 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3882⟩⟩,⟨⟨⟨Z141,(R Z4508 u124 124),Z141,Z141⟩,⟨(R Z1151 u24 24),(R (R Z5812 u112 112) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2347,Z6945,Z2347,Z2347⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z340 79),Z4897,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1377,(R Z6164 u118 118),Z1377,Z1377⟩,⟨Z2594,Z7191,Z2594,Z2594⟩,Z3560⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5145,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u88 Z1643 88),Z6510,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 Z2849 127),(R (R (R Z7427 u28 28) u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩,⟨⟨(R u15 Z763 15),(R (R Z5362 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,Z6745,Z1930,Z1930⟩,⟨(R u63 Z3127 63),(R Z7746 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4176 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5407 u22 22) u86 86) u107 107),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2002 u40 40),(R (R Z6786 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3191,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u1 Z211 1),(R Z4704 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5959,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7032 u110 110) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3392⟩,⟨⟨Z406,(R (R (R Z4947 u22 22) u76 76) u86 86),Z406,Z406⟩,⟨Z1478,Z6252,Z1478,Z1478⟩,⟨Z2656,Z7245,Z2656,Z2656⟩,Z3618⟩,⟨⟨Z677,(R (R (R Z5193 u22 22) u84 84) u86 86),Z677,Z677⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z6588 u110 110),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u49 Z2932 49),Z7594,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4270 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z5661 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6838,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1321 90),(R Z6054 u28 28),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2527 113),Z7119,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨Z460,(R (R Z5051 u76 76) u112 112),Z460,Z460⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6334 u110 110),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2743 113),(R Z7292 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩,⟨⟨(R Z720 u110 110),(R Z5247 u84 84),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u100 Z1848 100),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z7660 u28 28) u40 40) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4302 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1063,(R Z5747 u112 112),Z1063,Z1063⟩,⟨Z2295,(R Z6883 u118 118),Z2295,Z2295⟩,(R u127 Z3262 127)⟩,⟨⟨(R Z299 u86 86),(R (R Z4798 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u90 Z1337 90),Z6130,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2545 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3510⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6466 u28 28) u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2814 63),Z7350,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩,⟨⟨(R u79 Z748 79),(R (R Z5318 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,(R Z6719 u28 28),Z1899,Z1899⟩,⟨(R u63 Z3037 63),(R (R (R Z7714 u40 40) u104 104) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3886⟩⟩,⟨⟨⟨Z155,(R Z4538 u112 112),Z155,Z155⟩,⟨(R u88 Z1156 88),(R Z5828 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2356,(R Z6979 u28 28),Z2356,Z2356⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1387,Z6184,Z1387,Z1387⟩,⟨(R u49 Z2606 49),(R Z7215 u28 28),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3577⟩,⟨⟨(R u15 Z621 15),(R Z5159 u107 107),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),Z6536,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2859,(R (R Z7446 u40 40) u104 104),Z2859,Z2859⟩,Z3762⟩,⟨⟨(R u15 Z767 15),(R (R Z5368 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1934,Z6753,Z1934,Z1934⟩,⟨(R u127 Z3152 127),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22728 ok22728)
