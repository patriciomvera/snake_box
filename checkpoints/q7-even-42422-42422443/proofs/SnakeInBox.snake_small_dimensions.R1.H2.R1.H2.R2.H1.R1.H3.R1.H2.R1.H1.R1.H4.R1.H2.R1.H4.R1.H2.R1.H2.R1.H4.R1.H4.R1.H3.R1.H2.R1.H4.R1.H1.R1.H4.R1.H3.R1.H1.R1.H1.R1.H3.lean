import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s30047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 8117459186528457113620) (lf 57349)) (node (lf 2214830097) (lf 16913031292) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 16912908412) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 891820491177246788) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3260771) (lf 8560235099588448108586) (lf 11476885643)) (node (lf 1053944578863022218) (lf 8043744265628499492880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668770955282) (lf 123159932829786) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641205941) (lf 765688905285599240) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1243008891927830532) (lf 734172511369134104) (lf 8560235117180634153034) (lf 1243008891927830532)) (node (lf 134702591025301) (lf 9150593950447406153752) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 127556167467016) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1062952873400696840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 131954482479148) (lf 14698111115) (lf 14698111115)) (node (lf 138001260044443) (lf 12214255660) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 105015977410596) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 8117396131735627300876) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3473723) (lf 891806189405683748) (lf 1335435)) (node (lf 12953329809) (lf 1135030262339436640) (lf 12953329809) (lf 12953329809)) (node (lf 7047012421) (lf 8265069186607118663734) (lf 7047012421) (lf 7047012421)) (node (lf 16040911055) (lf 1098986074036666436) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771571798154) (lf 3309941) (lf 8560136028093227171896) (lf 85771571798154)) (node (lf 61026049810471) (lf 98966247407640) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810581) (lf 9298239990318203011150) (lf 1810581) (lf 1810581)) (node (lf 16712130743) (lf 891794094777597960) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1134996726496591896) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 837768497206870044) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 860290892316508172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 1062960569982205960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280084) (lf 119858848358490) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 1116998268757737516) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040927463) (lf 129757338239012) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 8560280119092047478796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 1062957271447273508) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 837748699420786704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173398212802) (lf 138550948364346) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3506557) (lf 7748515319844572790844) (lf 13892706439)) (node (lf 16174817455) (lf 1116991673835913240) (lf 16174817455) (lf 16174817455)) (node (lf 14430134423) (lf 107764958093380) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259417144) (lf 127550328438792) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642887) (lf 981870486713819164) (lf 14429642887) (lf 14429642887)) (node (lf 12416639157) (lf 8265006121918684200988) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 105013292859412) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 7748299120674179547148) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 864793393975787578) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135011022429913244) (lf 1117024657037197356) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 136905372803301) (lf 1062972118746890278) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 8117315071340380995604) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677795335) (lf 3539287) (lf 8707755006783841157158) (lf 1677795335)) (node (lf 1908921) (lf 9297978747454954586128) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 9150593972437638709312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1098993765584724050) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 107212047745040) (lf 8560181070686570725444) (lf 5570256915)) (node (lf 133603213615283) (lf 9298023787849274884120) (lf 133603213615283) (lf 133603213615283)) (node (lf 1794139) (lf 105015306240008) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 990889780730806280) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458905) (lf 100060054863916) (lf 12416458905) (lf 12416458905)) (node (lf 9150449853405433594008) (lf 9298239962830412316700) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1990891) (lf 945837291984273428) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 6936723446222775697420) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 927848738507571264) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705601568) (lf 1080963978207559734) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 1044940128856637490) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 8560117993903508357140) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 9002920916466635718676) (lf 155659)) (node (lf 4362346521) (lf 1135020368882270286) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 1080987067951743072) (lf 1630279) (lf 1630279)) (node (lf 138554573168868) (lf 1004413780731969604) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 24740152582155) (lf 3178861) (lf 9003074050948594499626) (lf 24740152582155)) (node (lf 59926403964965) (lf 8855446040869469945872) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698569875) (lf 131956428636256) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 891789696731021320) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312403) (lf 107212584615960) (lf 8560280157574954451026) (lf 10537312403)) (node (lf 1098979476296319124) (lf 9298275989428408090648) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 129749620613128) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 990899676335603720) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944730714125) (lf 138549404860460) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 1135007169977434156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 108864469516324) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 8560136003903971360780) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1098971775351734308) (lf 1089541)) (node (lf 1335331) (lf 5756068777307456864272) (lf 1335331) (lf 1335331)) (node (lf 7047012361) (lf 8855446061760190873654) (lf 7047012361) (lf 7047012361)) (node (lf 1974385) (lf 1004413780866187334) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3408249) (lf 7453367412465659838520) (lf 3154255887)) (node (lf 11745452175) (lf 10200907800) (lf 11745452175) (lf 11745452175)) (node (lf 16443482309) (lf 9150566962934502342742) (lf 16443482309) (lf 16443482309)) (node (lf 16577781943) (lf 1044916484389896200) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 98966986522652) (lf 5838675991) (lf 5838675991)) (node (lf 135801968320663) (lf 1135006072613863452) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 909832137485139980) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 1062964968028782600) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230805) (lf 837769597188259894) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472891) (lf 14630469676) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 860285396503117862) (lf 16040911047) (lf 16040911047)) (node (lf 3457287) (lf 9003056020057410568204) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1044950569250865188) (lf 1006706695)) (node (lf 56628003266567) (lf 1008885487811002384) (lf 56628003266567) (lf 56628003266567)) (node (lf 8634058124478159274122) (lf 113262583201856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 1044946177043005514) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957193) (lf 3408255) (lf 8560181066288524214332) (lf 1140957193)) (node (lf 16174817425) (lf 8264961083723387158552) (lf 16174817425) (lf 16174817425)) (node (lf 135804116066455) (lf 76972189384712) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130793) (lf 828755793682972680) (lf 16712130793) (lf 16712130793))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 113260167282716) (lf 106115288719513) (lf 106115288719513)) (node (lf 942183) (lf 1004400583371014164) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 963872585778118714) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516155) (lf 8043600166933097791534) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 882810541734133802) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490073) (lf 7305676346494193844244) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006739467) (lf 3277149) (lf 7231952432688632627242) (lf 1006739467)) (node (lf 58827026571307) (lf 7896071233846752313360) (lf 58827026571307) (lf 58827026571307)) (node (lf 7584096335) (lf 9298276011418640646208) (lf 7584096335) (lf 7584096335)) (node (lf 1675405039932162148) (lf 1062970471157170268) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 8560235113882099269700) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 123155503644696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 107758515421192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 846777889042399240) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 107214866432044) (lf 6107144219) (lf 6107144219)) (node (lf 67623924949035) (lf 837765192095219756) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 1004423673115541524) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 6789167508031340363788) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 1135012670153392192) (lf 1269911) (lf 1269911)) (node (lf 17248559293) (lf 1135009372759359546) (lf 17248559293) (lf 17248559293)) (node (lf 15772246187) (lf 1004410481391730744) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 7453331363877431509012) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 8560280123490093989908) (lf 1204357)) (node (lf 6510092321) (lf 1080983768276009050) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 7600923349557583544374) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960495) (lf 990899682979577924) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652997286160605194) (lf 3408241) (lf 8560172053591711318066) (lf 9887652997286160605194)) (node (lf 33538124849165) (lf 6715317487938654404632) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728709) (lf 138554572243056) (lf 1728709) (lf 1728709)) (node (lf 8121147495) (lf 1062926485121237000) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190661) (lf 837759151089598488) (lf 9003074072938827055186) (lf 99516071190661)) (node (lf 31339772796967) (lf 10469343260) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 134155384815624) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 909835981346619400) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477269) (lf 11678277678) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 1080966172666970156) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 115455096930340) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 8117450174931155845132) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 909828284765110308) (lf 4630585349)) (node (lf 417827) (lf 83572547584016) (lf 417827) (lf 417827)) (node (lf 860169) (lf 105565599039546) (lf 860169) (lf 860169)) (node (lf 132507192107241) (lf 990900782491205702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 3506553) (lf 8117459206319666413624) (lf 5301985295)) (node (lf 16040452239) (lf 1134990677302935576) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269451923604) (lf 9150593986731289870426) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528440393833) (lf 97859890610184) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 878304192388087836) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 9150404801462079504412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 990868890009985036) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 1098999263142838280) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638229) (lf 927848737836482614) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557138589) (lf 16912449580) (lf 106115557138589) (lf 106115557138589)) (node (lf 15503777959) (lf 1004410480183771174) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 846758097832935444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 1062977062656868388) (lf 4765048839)) (node (lf 12282355879) (lf 819754097892048912) (lf 12282355879) (lf 12282355879)) (node (lf 43435743043599) (lf 131954281152576) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 1099000918181838922) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170764) (lf 3539327) (lf 8707809062073997606972) (lf 87970662170764)) (node (lf 63225878470707) (lf 102264782405656) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761433) (lf 122605478772744) (lf 1761433) (lf 1761433)) (node (lf 16712114409) (lf 909820588183601160) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345598996) (lf 1116999920441557020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526453) (lf 131951865233436) (lf 12953526453) (lf 12953526453)) (node (lf 1925349) (lf 1004406080929234964) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 882782497342259212) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 1008913531397734458) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 117659421818926) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 1044940128319766570) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 6789203541226405904404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033287691) (lf 3408225) (lf 8117414162626811232298) (lf 5033287691)) (node (lf 90067113590792198824411146) (lf 117657408552976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 794641) (lf 131955220676686) (lf 794641) (lf 794641)) (node (lf 136905641320629) (lf 1062977062656868447) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161240211) (lf 13087408144) (lf 9003056050843736145988) (lf 14161240211)) (node (lf 103916265447603) (lf 8265069170114444247064) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510733373595) (lf 111063492804616) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 990893079265738760) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 1597484) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 102266661453868) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 1062972117538930708) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 8117333081340843999244) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 14362894422) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 1116998272784728128) (lf 565315) (lf 565315)) (node (lf 110016824881924623630630956) (lf 1044957721445335096) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326247) (lf 8707709960891962720276) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 9003074038853966594068) (lf 1204359)) (node (lf 15100813469) (lf 1135026965952036954) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 117659958689846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 1044942872669577284) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 3539313) (lf 7231970454783723536440) (lf 86321394720901)) (node (lf 11068532865973856059404) (lf 8264843990133075312664) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443400389) (lf 8265123242996786741326) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 801722100888010760) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 13087473688) (lf 9003074085033454960744) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 1080949679992438812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 860278797688422412) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180221) (lf 1062958370958917640) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 100067639058486) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 927847081589604396) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 122610311200804) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 8707754992490189996044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 1044938474622779428) (lf 2483200005)) (node (lf 1315075282931302404) (lf 7084252365015470014480) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12175328513094792527882) (lf 9298023806540972556346) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177961) (lf 1062958376529264710) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 3375485) (lf 8707854095871248138296) (lf 13892722831)) (node (lf 1581231) (lf 864790094702706712) (lf 1581231) (lf 1581231)) (node (lf 12618104422856248672278) (lf 9298276037806919712880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 108856349065224) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429659287) (lf 10469531676) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023607) (lf 8855274910680699322396) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 1062954524816015372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872510601273245884) (lf 666609713080860684) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 1080963977066709046) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044787683484) (lf 1135026961187029036) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 13282196226605860044900) (lf 990896932522786854) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 1062930883167944724) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 6936804525309719674918) (lf 11208417415)) (node (lf 15503646887) (lf 1008905282241953808) (lf 15503646887) (lf 15503646887)) (node (lf 1071978770998051014) (lf 9298086860234290741312) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 878285499884830736) (lf 8707908141265799938108) (lf 5570207763)) (node (lf 102816619602099) (lf 7600923333064909127704) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843353) (lf 14965571592) (lf 1843353) (lf 1843353)) (node (lf 9445854497302812360888) (lf 1062942977795899400) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893333) (lf 107214061027372) (lf 10268893333) (lf 10268893333)) (node (lf 16711622837) (lf 8855364982673246896156) (lf 16711622837) (lf 16711622837)) (node (lf 1925351) (lf 891817739512496148) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 1044912086343516172) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 1116999922454822970) (lf 188431) (lf 188431)) (node (lf 70922862534689) (lf 837769598329110582) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040960235) (lf 882810542271004722) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 7305739396888977145876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11476770955) (lf 3539297) (lf 8560172049193664806954) (lf 11476770955)) (node (lf 129205167022219) (lf 136349106503696) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 1099005867393450088) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496403) (lf 1008913528579162128) (lf 8707908146763358076998) (lf 15944596496403)) (node (lf 134702859460787) (lf 8265123213309972791320) (lf 134702859460787) (lf 134702859460787)) (node (lf 8191345281055680184474) (lf 120952453586952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 891816085010481160) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 119857706909740) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393243) (lf 131953475846188) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693637) (lf 122606955348004) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 6936777489418304241676) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 16107462768) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 14631207002) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314358828) (lf 1004423675799896124) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375405) (lf 8560172037099036901396) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 8560181044298291658772) (lf 90117)) (node (lf 4362346525) (lf 963883583041880142) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 1008919578309034062) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957302051044) (lf 891820484734795844) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624369291) (lf 3309923) (lf 8560280135584721895466) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 9150548910053085855760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 131956025983066) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 828739301008310280) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 8560280153176907939914) (lf 99516071190675)) (node (lf 134702859460757) (lf 9298167903037351002136) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057755) (lf 127550328922120) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 1098981670956531720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 136350381572140) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 963870381587218476) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906709733) (lf 107764957872164) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 8707691942095406694412) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3506491) (lf 990885382684229668) (lf 1597579)) (node (lf 15100813457) (lf 1135030264486920288) (lf 15100813457) (lf 15100813457)) (node (lf 4765294601) (lf 8855364996966898057270) (lf 4765294601) (lf 4765294601)) (node (lf 16040911023) (lf 1098986069003329604) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 3342709) (lf 8707709980683172020280) (lf 85771370446980)) (node (lf 61026049777679) (lf 819738698689380376) (lf 61026049777679) (lf 61026049777679)) (node (lf 2007237) (lf 9298276019115222040654) (lf 2007237) (lf 2007237)) (node (lf 16577880279) (lf 909808493555515400) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 89620667007004) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669463) (lf 864790094971142172) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1004406080392364044) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 1098989367538040840) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280076) (lf 123157383241824) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900736126696767532) (lf 1135012667535654956) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16577798375) (lf 134153237332004) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 8707854071681992327180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 1098986069003108388) (lf 13221666949)) (node (lf 1368103) (lf 864770297587662864) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 8265123232001670463546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 1004418179181199434) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 3539325) (lf 8117450201319434911804) (lf 13892968591)) (node (lf 1581201) (lf 100065759117336) (lf 1581201) (lf 1581201)) (node (lf 16577650887) (lf 115461539487826) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710125199416) (lf 129749620129800) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429905047) (lf 981874339434151964) (lf 14429905047) (lf 14429905047)) (node (lf 101717107974297) (lf 8855301932278463594524) (lf 101717107974297) (lf 101717107974297)) (node (lf 942181) (lf 122605478903828) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 8117234002149041668108) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 12483584058) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671898681500) (lf 1135039055815114796) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16175145189) (lf 1098983323579875366) (lf 16175145189) (lf 16175145189)) (node (lf 3326229) (lf 8560036929110215540756) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677860873) (lf 3359067) (lf 8707854085975643488294) (lf 1677860873)) (node (lf 15570763942) (lf 7896044212248988041232) (lf 15570763942) (lf 15570763942)) (node (lf 794703) (lf 9298167925027583557696) (lf 794703) (lf 794703)) (node (lf 2007157) (lf 1044956072647655516) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 98966986424336) (lf 8707755023276515573828) (lf 5570453523)) (node (lf 102816619585683) (lf 113259898847256) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 122607894986760) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 1044932977064558600) (lf 8255332411) (lf 8255332411))) (node (node (lf 828750302635278484) (lf 107214597963820) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1004418175557320724) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 7231871351402665394188) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 981890282822516800) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705568800) (lf 1116992775226589238) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 1044957721042681906) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 8707691946493453205524) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 8117513229723985657876) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 981902379597906006) (lf 6509830169) (lf 6509830169)) (node (lf 5839118407) (lf 7084387493895012302902) (lf 5839118407) (lf 5839118407)) (node (lf 1957999) (lf 945863686705791044) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 3244397) (lf 6936804531906789441586) (lf 24740957921293)) (node (lf 33538124898317) (lf 9298239956233342550032) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953375891) (lf 136354475212896) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443547829) (lf 945832893064773640) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 878297595049787416) (lf 8707854110164899299410) (lf 12147925139)) (node (lf 1098981675319574676) (lf 98966515843100) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1567320846489067610) (lf 134148203733000) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658419772) (lf 1044942872669356040) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537051025429) (lf 878301994572759086) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227823600260169882) (lf 864793387331960876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 111063492804644) (lf 15906676933) (lf 15906676933)) (node (lf 17249018049) (lf 8707709956493916209164) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3408193) (lf 846777889042399268) (lf 872488965)) (node (lf 303139) (lf 684626311150501904) (lf 303139) (lf 303139)) (node (lf 860229) (lf 9150593966940080570422) (lf 860229) (lf 860229)) (node (lf 7584194665) (lf 945864786217418822) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301739535) (lf 3424633) (lf 8117450199120411656248) (lf 5301739535)) (node (lf 16040452267) (lf 1008889885857513496) (lf 16040452267) (lf 16040452267)) (node (lf 14832672917) (lf 8855446079352376918102) (lf 14832672917) (lf 14832672917)) (node (lf 16577650871) (lf 1062930883167813640) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 819744752848519196) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 1004413776973873164) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 1098993765584617480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 864791194952532022) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665309) (lf 15033172012) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911015) (lf 860288695038050342) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 9003074034455920082956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 1062964968028782628) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 1116971880478507024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 117660629778496) (lf 5302214727) (lf 5302214727)) (node (lf 8255332435) (lf 1044946171204460618) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035172900632860393480) (lf 3441023) (lf 8117477222917199183932) (lf 10035172900632860393480)) (node (lf 131954281660560) (lf 8855256894083166552088) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 81368088477704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 846770192460890120) (lf 16712130745) (lf 16712130745))) (node (node (lf 31337759301653) (lf 1080953531236483100) (lf 31337759301653) (lf 31337759301653)) (node (lf 136902151184567) (lf 117658213859356) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 828743699524943892) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 765688905285795852) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 963877535123947578) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516151) (lf 8264961095818015064110) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 891817740988891178) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 8117333085738890510356) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1812045835) (lf 3293533) (lf 7305739408983605051434) (lf 1812045835)) (node (lf 32438613270539) (lf 9150449830861283524624) (lf 32438613270539) (lf 32438613270539)) (node (lf 6510206993) (lf 117661569302606) (lf 6510206993) (lf 6510206993)) (node (lf 1675407238955417700) (lf 1062972122370768988) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12013723795) (lf 864780748316999696) (lf 8707809066472044118084) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 131951596797976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 122608700391432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 882806686598234120) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644179) (lf 105564055535660) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 864786790262095916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 1044940126843371540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 6936741460621285212172) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 1135012667535679552) (lf 1269903) (lf 1269903)) (node (lf 17248559289) (lf 12886376512) (lf 17248559289) (lf 17248559289)) (node (lf 9224444023324234301610) (lf 891817741928415288) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 7748479269057321205780) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 8707854076080038838292) (lf 1335429)) (node (lf 10805813401) (lf 1080983770423492698) (lf 10805813401) (lf 10805813401)) (node (lf 118211393151111) (lf 8265006136212335362102) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 990899676537126980) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 3441009) (lf 8707746006181656166450) (lf 9887652997285959254020)) (node (lf 59927477723173) (lf 7084252369413516525592) (lf 59927477723173) (lf 59927477723173)) (node (lf 2007251) (lf 138555109113976) (lf 2007251) (lf 2007251)) (node (lf 8121147479) (lf 1098955282677071880) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876933) (lf 878304192119652376) (lf 8707908158857985982556) (lf 10268876933)) (node (lf 65424767508531) (lf 963856087935975452) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980353243) (lf 860268902083624972) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 945864778902454280) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129505521685) (lf 13087653934) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 1116994970222805036) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 122609640030244) (lf 7449944167) (lf 7449944167)) (node (lf 9482761497348356702400) (lf 8560172032700990390284) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1062950674377408548) (lf 1409392645)) (node (lf 1368227) (lf 7895891089861657165840) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8265006138411358617658) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 1004423676470984774) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 3539321) (lf 8560181064089500958776) (lf 9731956875)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 101158828146696) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893331) (lf 864780749122306076) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 7084387479601361141788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1004423672578670604) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345000124) (lf 1062977062656868360) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 981884785264377910) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472885) (lf 1008919572671741996) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076870068535266164902) (lf 909832139229970470) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 882786895388770324) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79187223900077411688054791) (lf 3277139) (lf 1099005860212703268) (lf 79187223900077411688054791)) (node (lf 11745419399) (lf 864790094165835792) (lf 11745419399) (lf 11745419399)) (node (lf 131405532717255) (lf 136352327729216) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 990907379560972370) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 107212852977692) (lf 8560280145480326545468) (lf 1204243)) (node (lf 11289920815357227327522) (lf 8264979098121896673304) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16711950551) (lf 4228153352) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 945849385739436040) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428896601853558792) (lf 1134996726765027356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 136349911810076) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990885) (lf 882810540257738772) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 891789696731217932) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 1080966176089964602) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 123156980039726) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 1044957720505810986) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 8117369114535909539860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 8560136020396645777450) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 119856431841296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 925713) (lf 136353267253326) (lf 925713) (lf 925713)) (node (lf 16980549875) (lf 1062977070374420584) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 9003074065242245660740) (lf 14161436819)) (node (lf 101716973740181) (lf 9150512885654113337368) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 115461539381256) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 1044936275599491080) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 113262784528428) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 105565196386348) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 1098959680724262932) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 8560054939110678544396) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 14631329882) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 1135012671294242880) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 882810542942093372) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162411) (lf 7305793440084505690132) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 828755793682972708) (lf 1335431)) (node (lf 10805780625) (lf 1080987066810892384) (lf 10805780625) (lf 10805780625)) (node (lf 1035945575395639430) (lf 123157516910646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194319) (lf 1044957722250641476) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 3178869) (lf 7305757431078695960632) (lf 702640716170477700)) (node (lf 11068532865973856010252) (lf 8855139800492854706200) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16443400341) (lf 8855446074954330406990) (lf 16443400341) (lf 16443400341)) (node (lf 16712130803) (lf 828743699054886920) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990677) (lf 981891931351760920) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 1116978477548273692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 860280996711710732) (lf 15101304989) (lf 15101304989)) (node (lf 139105067049149) (lf 1098987168514752520) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 102266662314042) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 963875879145439276) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449927719) (lf 127556167467044) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 8117477196528920117260) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 1062952873400696868) (lf 4630683653)) (node (lf 1315106069726666786) (lf 85771570872336) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12175328519691862294538) (lf 117660227125306) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952557) (lf 1062972120894373958) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 3391869) (lf 9003002001051137835064) (lf 11745222795)) (node (lf 1433745) (lf 12080840728) (lf 1433745) (lf 1433745)) (node (lf 12618104422856248573974) (lf 122604942254092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955258445950943288) (lf 111055640756232) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159251) (lf 13087506460) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 9150422815860589019164) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821469) (lf 1062972117002059788) (lf 17248821469) (lf 17248821469)) (node (lf 1056887) (lf 6272559594774731063308) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 1080971125167358006) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730676) (lf 1080987063388209196) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 136905372803303) (lf 1004423674323501094) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178773) (lf 1098959680723779604) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 8117414160427787976742) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 1080962876280012816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 8043744292016778559552) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 1044957723190165586) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422740499) (lf 734172510832263184) (lf 9003056046445689634876) (lf 3422740499)) (node (lf 100617462112403) (lf 8043645190834743672856) (lf 100617462112403) (lf 100617462112403)) (node (lf 2039961) (lf 105014500835336) (lf 2039961) (lf 2039961)) (node (lf 2056315) (lf 1098971775351734280) (lf 2056315) (lf 2056315))) (node (node (lf 12416393367) (lf 12080930860) (lf 12416393367) (lf 12416393367)) (node (lf 12953526425) (lf 8265123215508996046876) (lf 12953526425) (lf 12953526425)) (node (lf 1990887) (lf 1004411578487455764) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 1062926485121433612) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 1135009371618508858) (lf 778263) (lf 778263)) (node (lf 11806208975238779568160) (lf 864791196093382710) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846266603) (lf 1004410480989077554) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 7453313349478921994260) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624254603) (lf 3162467) (lf 8707746001783609655338) (lf 13624254603)) (node (lf 837765199679471754) (lf 138548129792016) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12470512453668972421186) (lf 131955757547606) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980582645) (lf 1099008066416705644) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182728842672787832836) (lf 1080971122617221136) (lf 9003056051943247773766) (lf 10182728842672787832836)) (node (lf 134702322573461) (lf 9150566928849641881624) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 120959097602056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 945859281344233480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 119859854393388) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 138550545711148) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 105015306240036) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 6936804511016068513804) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 16107724912) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 15033860192) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 1044940129527726140) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391789) (lf 9002893894868871446548) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 9002902902068126203924) (lf 155653)) (node (lf 6509830173) (lf 1008919577168183374) (lf 6509830173) (lf 6509830173)) (node (lf 15369543813) (lf 1080977172347093070) (lf 15369543813) (lf 15369543813)) (node (lf 138554573168874) (lf 1004411581708681284) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624500363) (lf 3342691) (lf 8707854088174666743850) (lf 13624500363)) (node (lf 33538124898341) (lf 9298122862643030704144) (lf 33538124898341) (lf 33538124898341)) (node (lf 16309215443) (lf 136354072559706) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 846753699786227720) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 89620398571544) (lf 8707854105766852788298) (lf 10268876947)) (node (lf 846777897163571348) (lf 9150666008041444212760) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332555816989) (lf 127558314950664) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 891820483057057800) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 136347495456812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 1008906378532012076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 107758515421220) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 7231970430594467725324) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3277117) (lf 1044928579017981988) (lf 1597587)) (node (lf 15101075617) (lf 1135039058432458864) (lf 15101075617) (lf 15101075617)) (node (lf 860231) (lf 9150512902146787754038) (lf 860231) (lf 860231)) (node (lf 16040714415) (lf 1099000917779185732) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798148) (lf 3252619) (lf 9002857885863061717048) (lf 85771571798148)) (node (lf 11142328850567594852366) (lf 837753097467297816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1613973) (lf 8265123247394833252438) (lf 1613973) (lf 1613973)) (node (lf 16577880247) (lf 945837291111350280) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 107212853051420) (lf 1677910023) (lf 1677910023)) (node (lf 100617327796375) (lf 12080873500) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 882810539720867852) (lf 794719) (lf 794719)) (node (lf 141304224522429) (lf 990907372917112840) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663780156267462668) (lf 131953476264048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115557187765) (lf 13825065004) (lf 106115557187765) (lf 106115557187765)) (node (lf 15638257863) (lf 134155384815652) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 9003001976861882023948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 107762072780933) (lf 3260747) (lf 1044943972181000228) (lf 107762072780933)) (node (lf 30239724199943) (lf 9664036880) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 8855446063959214129210) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 990902981514461258) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 8560172059089269456956) (lf 7600842263877932630150)) (node (lf 1974465) (lf 7600878297068635340824) (lf 1974465) (lf 1974465)) (node (lf 14430036119) (lf 127556167467103) (lf 14430036119) (lf 14430036119)) (node (lf 136905775554793) (lf 134148203511816) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026202252887867526) (lf 981891931620196380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297269) (lf 9150449837458353291292) (lf 136901614297269) (lf 136901614297269)) (node (lf 827459) (lf 860278798225293332) (lf 827459) (lf 827459)) (node (lf 974943) (lf 8559955859918876213260) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939732) (lf 13087752250) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 1135043453861691436) (lf 1564735) (lf 1564735)) (node (lf 16712016101) (lf 860288695306485802) (lf 16712016101) (lf 16712016101)) (node (lf 3375385) (lf 6789167512429386874900) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 6936777505910978658346) (lf 9739988966106397196292)) (node (lf 1400875) (lf 9297996761853464100880) (lf 1400875) (lf 1400875)) (node (lf 925775) (lf 9150666030031676768320) (lf 925775) (lf 925775)) (node (lf 68727597867123) (lf 1044956066809110620) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 9002902928456405270596) (lf 10134659219)) (node (lf 133603213631667) (lf 117657945423896) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978131) (lf 105015977410568) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255266875) (lf 1062947375842476040) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269787) (lf 102265520603180) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 98967723819052) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 990873288056496148) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 8117315066942334484492) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 1080971125838446656) (lf 1564833) (lf 1564833)) (node (lf 12953559225) (lf 864793395116638266) (lf 12953559225) (lf 12953559225)) (node (lf 16846250187) (lf 1062972119552196658) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 7231970434992514236436) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 8560235087493820203028) (lf 1106053)) (node (lf 4362346513) (lf 1008926174237950042) (lf 4362346513) (lf 4362346513)) (node (lf 6912925767) (lf 9150422830154240180278) (lf 6912925767) (lf 6912925767)) (node (lf 7584211023) (lf 945863680263340100) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 8117414167024857743410) (lf 9887580933094851559428)) (node (lf 59927477723179) (lf 9298275985030361579536) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 138553498501216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 990868890009567240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516339658901) (lf 98966986489880) (lf 8707908153360427843666) (lf 99516339658901)) (node (lf 1098981675520925844) (lf 819740897712635932) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 15101305051) (lf 134153237331976) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 1062957271447273480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 878304193596047406) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 12482723884) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 122609103093796) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 9002857861673805905932) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 882806686598234148) (lf 1409359877)) (node (lf 319523) (lf 6715299469142098378768) (lf 319523) (lf 319523)) (node (lf 565257) (lf 9298167919530025418806) (lf 565257) (lf 565257)) (node (lf 8657969261) (lf 945864779774967878) (lf 8657969261) (lf 8657969261))) (node (node (lf 3154239499) (lf 3449251) (lf 8560172056890246201400) (lf 3154239499)) (node (lf 11745419407) (lf 1080947480969183256) (lf 11745419407) (lf 11745419407)) (node (lf 16443482261) (lf 9298239994716249522262) (lf 16443482261) (lf 16443482261)) (node (lf 9150697582724241866934) (lf 1098959680723648520) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175943) (lf 878301993364799516) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925158) (lf 100066027552796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 945860934504169484) (lf 1843423) (lf 1843423)) (node (lf 139104127525053) (lf 1044956066809085960) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230797) (lf 878307492667850806) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021045) (lf 16107044908) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781959) (lf 860290894061338662) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 765693303332306964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 1044956066809085988) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 1134986279256424464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 119859653066816) (lf 7449731143) (lf 7449731143)) (node (lf 8255332403) (lf 1044957722653294666) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956877) (lf 3473791) (lf 8117513251714218213436) (lf 9731956877)) (node (lf 1466419) (lf 9297978751853001097240) (lf 1466419) (lf 1466419)) (node (lf 1843415) (lf 105013292728328) (lf 1843415) (lf 1843415)) (node (lf 141303956283625) (lf 882798990016725000) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143619751945) (lf 1080971123422527516) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 119857237147676) (lf 12416639129) (lf 12416639129)) (node (lf 106994141370981130044981282) (lf 1004403881905946644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 828739301008506892) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 981891933633462330) (lf 270363) (lf 270363)) (node (lf 516143) (lf 9150449847353957941294) (lf 516143) (lf 516143)) (node (lf 7449976939) (lf 909832139498405930) (lf 7449976939) (lf 7449976939)) (node (lf 3391773) (lf 8707628896098669903892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885787659) (lf 3318163) (lf 8707691958588081111082) (lf 2885787659)) (node (lf 58827831877675) (lf 9298023783451228373008) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583948817) (lf 119860592590926) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028083) (lf 1099000919389798492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 878307490117713936) (lf 8560280149878373056580) (lf 14161207443)) (node (lf 8929061900174174208146) (lf 136349643374616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733439179) (lf 108864469516296) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 891813885987192840) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 105557613084716) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550600218) (lf 1008901980485435436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 1044916484390510612) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 7231889365801174908940) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 13825761358) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 1008911881727639616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941613) (lf 1004411580903374904) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 8117414150532183326740) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8707908119275567382548) (lf 1597573)) (node (lf 10805813393) (lf 1117012567442522202) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 8855301946572114755638) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449731119) (lf 1004423676336767044) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605188) (lf 3457393) (lf 8707755013380910923826) (lf 9887652997286160605188)) (node (lf 59926403915789) (lf 85772107743256) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728661) (lf 8265105228598277226574) (lf 1728661) (lf 1728661)) (node (lf 8121147447) (lf 81366276538376) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147957909) (lf 878307490654584856) (lf 9003056064037875679324) (lf 12147957909)) (node (lf 30239992635415) (lf 981870486713892892) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 1004384090159480844) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 990900775847247880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537319477261) (lf 981891932828155950) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 1135009369000722476) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 120959097602084) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 8707745985290935238668) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 882808885621522468) (lf 2483134469)) (node (lf 1400995) (lf 9150269686876188377104) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 8855301948771138011194) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194345) (lf 1044943978019749958) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 3187075) (lf 8707755016679445807160) (lf 9731956871)) (node (lf 131403384971407) (lf 95667712540696) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 9150666047623862812768) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122617) (lf 103358119837704) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10268893319) (lf 10469269532) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 102265050841116) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1044940126306500620) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 1099005860212703240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638221) (lf 981891933365026870) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472861) (lf 1135024762163740716) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908841) (lf 1004413778718703654) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 990873288056274964) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 1099008059235991588) (lf 11208351879)) (node (lf 15503581351) (lf 12080775184) (lf 15503581351) (lf 15503581351)) (node (lf 113813078204559) (lf 138551351017536) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1004423677276291154) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 89620667195420) (lf 8707854098070271393852) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 9297996766251510611992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101255833) (lf 12818087944) (lf 15101255833) (lf 15101255833)) (node (lf 17249018089) (lf 990885382684229640) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428900450345598984) (lf 1135014318951071772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136902151184565) (lf 138548935098396) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876163) (lf 882786897200971796) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 945832893064970252) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 131953073193006) (lf 1564847) (lf 1564847)) (node (lf 7449960491) (lf 1062954526829281322) (lf 7449960491) (lf 7449960491)) (node (lf 3408159) (lf 6936804515414115024916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597722763) (lf 3490145) (lf 8707709972986590625834) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 123154966773776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7584096273) (lf 138552290541646) (lf 7584096273) (lf 7584096273)) (node (lf 139104664576181) (lf 1099005865245966440) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 963877532305375248) (lf 8560235114981610897478) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 9298086838244058185752) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 115455096930312) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 1062950674377408520) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 117658683621420) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 1474604) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258149) (lf 105014500835364) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 8707628891700623392780) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 15033720928) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 13825900622) (lf 614467) (lf 614467)) (node (lf 13429788193594314407980) (lf 1004411581171810364) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244331) (lf 7748515297854340235284) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 846770192460890148) (lf 1597575)) (node (lf 12953329817) (lf 1080987068958376032) (lf 12953329817) (lf 12953329817)) (node (lf 8486466157489704943750) (lf 131953610063926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 1062957277017636932) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 3228021) (lf 7748479288848530505784) (lf 702640716170477700)) (node (lf 1433647) (lf 9150287705672744402968) (lf 1433647) (lf 1433647)) (node (lf 1810629) (lf 9150593980134220103758) (lf 1810629) (lf 1810629)) (node (lf 16712130791) (lf 846758097832804360) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 1080971123154092056) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 6715398554930970476572) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 765688908842614796) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 945866977925742600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569869) (lf 1474723) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 1008911876090232876) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986798631) (lf 127558314950692) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 8560235083095773691916) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 891820483057057828) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 9297861653864642740240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 123157785346106) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 1098987173548294214) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 3416479) (lf 9003074058645175894072) (lf 13892706443)) (node (lf 1974447) (lf 1008905282778824728) (lf 1974447) (lf 1974447)) (node (lf 14430134471) (lf 105013293342740) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 115454224138248) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023577) (lf 9297996768450533867548) (lf 66524816023577) (lf 66524816023577)) (node (lf 17248821409) (lf 1098983321835044876) (lf 17248821409) (lf 17248821409)) (node (lf 1056879) (lf 6789068428839538032652) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730837) (lf 1116999922186387510) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697948) (lf 1117015860944044076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16175145191) (lf 1044940128051331110) (lf 16175145191) (lf 16175145191)) (node (lf 3227925) (lf 6789149498030877360148) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 8560172046994641551398) (lf 13356032135)) (node (lf 1515687) (lf 7084369458605781860368) (lf 1515687) (lf 1515687)) (node (lf 1071978770998050958) (lf 8265123235300205346880) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 1062972121699680338) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570224147) (lf 878287698908119056) (lf 9003074060844199149628) (lf 5570224147)) (node (lf 133602945179827) (lf 8265006119719660945432) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711950489) (lf 122606686879752) (lf 16711950489) (lf 16711950489)) (node (lf 8389615731) (lf 882803388063301640) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805780629) (lf 12080144428) (lf 10805780629) (lf 10805780629)) (node (lf 16711688377) (lf 9298167905236374257692) (lf 16711688377) (lf 16711688377)) (node (lf 1892547) (lf 909832138022010900) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 1098955282677268492) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 12886237248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 12215287862) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726091) (lf 909832140035276850) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 7748461254658811691028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11476787339) (lf 3195235) (lf 8560181056392919564330) (lf 11476787339)) (node (lf 1053944579064422562) (lf 8265069165716397735952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470404365078690807826) (lf 136353804124246) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028021) (lf 666609712007053320) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1243006692703223812) (lf 1134996725959720976) (lf 9003074066341757288518) (lf 1243006692703223812)) (node (lf 103916265447573) (lf 9298140881439586730008) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029609626) (lf 120952655151112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 990895278289027080) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 123156241842220) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 837769590141796396) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 122607492284452) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 7231952416195958210572) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 16644595832) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 16107602032) (lf 1663171) (lf 1663171)) (node (lf 139104396091621) (lf 1044957721713770556) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457325) (lf 7453376399873705295892) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 8117477200926966628372) (lf 155655)) (node (lf 2214797329) (lf 1008919579315667022) (lf 2214797329) (lf 2214797329)) (node (lf 125357547602052) (lf 1008926175378800730) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554371817700) (lf 909834889686761540) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155085) (lf 3211625) (lf 8707908131370195288106) (lf 1155085)) (node (lf 24741897609229) (lf 8265123208911926280208) (lf 24741897609229) (lf 24741897609229)) (node (lf 16309248211) (lf 138553095848026) (lf 16309248211) (lf 16309248211)) (node (lf 139104664461493) (lf 882782497342062600) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626131) (lf 83567380365336) (lf 9003002010946742485066) (lf 99516339626131)) (node (lf 1098981675520925874) (lf 9298239960631389061144) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 129755190755336) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 909834881834975240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 136352529055788) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1116992771199516716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241477) (lf 122608700391460) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 8117414146134136815628) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1062942977795899428) (lf 7158066364012550996100)) (node (lf 8265006124671490523280) (lf 1135043456478969976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 581641) (lf 8265123229802647207990) (lf 581641) (lf 581641)) (node (lf 8855513644349823500462) (lf 909835989198389318) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3375481) (lf 7305793459875714990136) (lf 1171471)) (node (lf 11745452199) (lf 864774695634173976) (lf 11745452199) (lf 11745452199)) (node (lf 2007189) (lf 8855419057754612645974) (lf 2007189) (lf 2007189)) (node (lf 16577781975) (lf 990873288056143880) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 878297595318222876) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 1080962877085319196) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 891817738975625228) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 1044950569250865160) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 138550546030716) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 14362001452) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638257831) (lf 860280998456541222) (lf 15638257831) (lf 15638257831)) (node (lf 3408135) (lf 8707908114877520871436) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1105927) (lf 3342667) (lf 1062958370958917668) (lf 1105927)) (node (lf 56628540203047) (lf 927820693310373904) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 9298239979323086733370) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 1004423676739420234) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 3383707) (lf 8707746011679214305340) (lf 1187857)) (node (lf 1974417) (lf 8043600154838469885976) (lf 1974417) (lf 1974417)) (node (lf 16577650839) (lf 105012755791880) (lf 16577650839) (lf 16577650839)) (node (lf 16712130805) (lf 1098969576328445960) (lf 16712130805) (lf 16712130805))) (node (node (lf 1253401) (lf 1008895937198424092) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 9298023790048298139676) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 1004396185324437524) (lf 876647) (lf 876647)) (node (lf 909407) (lf 8707529812508821061644) (lf 909407) (lf 909407))) (node (node (lf 8117414157133615939724) (lf 927848738104918074) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 16712081641) (lf 860290894329774122) (lf 16712081641) (lf 16712081641)) (node (lf 3424537) (lf 6936741465019331723284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1138699) (lf 3244381) (lf 6936804527508742930474) (lf 1138699)) (node (lf 32438747504683) (lf 105562780467216) (lf 32438747504683) (lf 32438747504683)) (node (lf 647185) (lf 9298239982621621616704) (lf 647185) (lf 647185)) (node (lf 13724936103172250681444) (lf 1044957723861254236) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 878301992559493136) (lf 8560199085085080240196) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 119856968712216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626206978123) (lf 107764957872136) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 1098976173398310920) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 102259078152236) (lf 3959660571) (lf 3959660571)) (node (lf 32439015923739) (lf 819750793317302316) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 990873288258060308) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 6567806579146423091212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 1116999922857476160) (lf 1826977) (lf 1826977)) (node (lf 12953559201) (lf 1080966177230815290) (lf 12953559201) (lf 12953559201)) (node (lf 16846250155) (lf 882810542673657912) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 7305757411287486660628) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 8707809040083765051412) (lf 1138821)) (node (lf 6509830161) (lf 1008926176385433690) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883271) (lf 105565330604086) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584210991) (lf 1004418178778546244) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 8117450195821876772914) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 702645107706527768) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810643) (lf 136355548954736) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 1044912086343319560) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 878301993096364056) (lf 9003056058540317540434) (lf 10537345173)) (node (lf 1499191) (lf 864776894657429532) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 134148203995144) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 1098986069003108360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143888187405) (lf 864786790463569966) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026797) (lf 1008908577555300396) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008067021611204) (lf 115461539381284) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17248952513) (lf 7305793435686459179020) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 891813885987192868) (lf 2483101701)) (node (lf 352291) (lf 7084234350616960499728) (lf 352291) (lf 352291)) (node (lf 7046995977) (lf 9150666024534118629430) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323242088) (lf 1004418178912763974) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239495) (lf 3473785) (lf 8707746009480191049784) (lf 3154239495)) (node (lf 16040452263) (lf 1116976278525018136) (lf 16040452263) (lf 16040452263)) (node (lf 16443285653) (lf 8855446081551400173658) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 93461307228168) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 837759151358033948) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 8264961085922410414108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 1004418175020449804) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 1062970465587003400) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 13087719478) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 16643981356) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 882810541465698342) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 828743699055018004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 1062970465587003428) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 95667175669776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 123158187999296) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 1062972121162809418) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 3506559) (lf 8560235109484052758588) (lf 10805715085)) (node (lf 32439284424723) (lf 7084387477402337886232) (lf 32439284424723) (lf 32439284424723)) (node (lf 2040023) (lf 81370235961352) (lf 2040023) (lf 2040023)) (node (lf 17249018101) (lf 891806189405683720) (lf 17249018101) (lf 17249018101))) (node (node (lf 31337759285257) (lf 1116982328255512604) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622839) (lf 123155772080156) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 846758098034458644) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 846753699786424332) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 1008908582051905594) (lf 270359) (lf 270359)) (node (lf 1581247) (lf 9298023799943902789678) (lf 1581247) (lf 1581247)) (node (lf 8255283307) (lf 1004423674591936554) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 9002776801278559600660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033271307) (lf 3375457) (lf 7231970447087142141994) (lf 5033271307)) (node (lf 58827831894059) (lf 113259361976336) (lf 58827831894059) (lf 58827831894059)) (node (lf 925793) (lf 123159127523406) (lf 925793) (lf 925793)) (node (lf 16712114419) (lf 1062977068226936936) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 10939924496) (lf 8707908145663846449220) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 138548666662936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 122608834625544) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 909828284765110280) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127819) (lf 1335340) (lf 6107127819) (lf 6107127819)) (node (lf 103916399648939) (lf 100067638165548) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 1044957719029415956) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 7305676342096147333132) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 13826023502) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 1080969475765698624) (lf 1597507) (lf 1597507)) (node (lf 68727060930605) (lf 1044940129259290680) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309863) (lf 8560136008302017871892) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 9003056024455457079316) (lf 1138823)) (node (lf 12953329821) (lf 1135026963804553306) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 9298023804341949300790) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194347) (lf 1044942878508122180) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3482023) (lf 8707854092572713254962) (lf 86321394720907)) (node (lf 59927477723149) (lf 8043483061248158040088) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832787605) (lf 9298122896727891165262) (lf 14832787605) (lf 14832787605)) (node (lf 7986798679) (lf 765693303332175880) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626117) (lf 10939990040) (lf 9003074078436385194076) (lf 99516339626117)) (node (lf 65424633258023) (lf 1008892084880769052) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 105012755988492) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 1044943972181000200) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 1008913530592428078) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 12885426220) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 120952655151140) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 8560181039900245147660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 990895278289027108) (lf 4630618117)) (node (lf 1466531) (lf 702640709660016656) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 9150449853951027707962) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303419347177) (lf 1044957722384859206) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 3219847) (lf 8560280143281303289912) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 819754098428919832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 9298240000213807661152) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 107756703219720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 10940022812) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 8264979100320919928860) (lf 35737953558553) (lf 35737953558553)) (node (lf 8657838173) (lf 1044957718492545036) (lf 8657838173) (lf 8657838173)) (node (lf 9335178535360133824700) (lf 1099008059235991560) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506840682637) (lf 1008906383028650038) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905971869) (lf 1008926169741606956) (lf 139100905971869) (lf 139100905971869)) (node (lf 8121098345) (lf 945860936248999974) (lf 8121098345) (lf 8121098345)) (node (lf 3375377) (lf 1044916484390027284) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 6936741474914936373286) (lf 13355835527)) (node (lf 12282290311) (lf 927840488949137424) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717199) (lf 9150512907644345892928) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 1044950575089516626) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 107214597963811) (lf 9003002003250161090620) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 105563317338136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2040033) (lf 6375637000) (lf 2040033) (lf 2040033)) (node (lf 17249018041) (lf 1044928579017981960) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345582600) (lf 95662008287276) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416622745) (lf 8043708243428550230044) (lf 12416622745) (lf 12416622745)) (node (lf 1876131) (lf 1004410478975811604) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 990868890009763852) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 1116994973108994106) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 1062972119015325738) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 7231952420594004721684) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10403029131) (lf 3514795) (lf 7305793452179133595690) (lf 10403029131)) (node (lf 129205167055019) (lf 131951059927056) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890732048) (lf 119861129461846) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16443662517) (lf 1099005860212703327) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 981891930814890000) (lf 8560280150977884684358) (lf 1220629)) (node (lf 103915996995733) (lf 8043744270026546003992) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956933029675210) (lf 122609640030216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 882808885621522440) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 117660831105068) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 123157382692908) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852630117) (lf 105014769303588) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 9002776796880513089548) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 15033983072) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 14362771542) (lf 680003) (lf 680003)) (node (lf 13429788191944845590572) (lf 1004413780195098684) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309867) (lf 8117450179329202356244) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 882798990016725028) (lf 1204363)) (node (lf 15100813465) (lf 1117015863829921888) (lf 15100813465) (lf 15100813465)) (node (lf 581701) (lf 136351656640566) (lf 581701) (lf 581701)) (node (lf 16040943791) (lf 1062957271447494724) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 3277173) (lf 8117414170323392626744) (lf 79174300680324)) (node (lf 25841409253391) (lf 9297861658262689251352) (lf 25841409253391) (lf 25841409253391)) (node (lf 2007261) (lf 9298167932724164952142) (lf 2007261) (lf 2007261)) (node (lf 16712130775) (lf 882786895388639240) (lf 16712130775) (lf 16712130775))) (node (node (lf 6641530511650192507012) (lf 1116999920173121560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 95667980976156) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353181) (lf 860285394758287372) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719037) (lf 990902974870536200) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85835946946058649289785356) (lf 1597620) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 1080969471201902636) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 129755190755364) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 8707809035685718540300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1044942872669356068) (lf 10000375941)) (node (lf 1315106069256880132) (lf 819734300642869264) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410416439435) (lf 131953878499386) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011731837160) (lf 1098987168514957382) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 3441021) (lf 7305793462074738245692) (lf 11745222791)) (node (lf 12953444497) (lf 1080962876816883736) (lf 12953444497) (lf 12953444497)) (node (lf 16577650899) (lf 105014501302310) (lf 16577650899) (lf 16577650899)) (node (lf 13872496543863466164280) (lf 120952453365768) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719541) (lf 105563585773596) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564941984) (lf 1098955282677751820) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 7231790286609372577804) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 1135007172595253302) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 1135030259721961516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16712016103) (lf 1062954526560845862) (lf 16712016103) (lf 16712016103)) (node (lf 3277077) (lf 7231871355800711905300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 891803995751956615) (lf 3490135) (lf 8707745999584586399782) (lf 891803995751956615)) (node (lf 1908903) (lf 9150404794865009737744) (lf 1908903) (lf 1908903)) (node (lf 1071978770998018190) (lf 8855446067257749012544) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 89619861700624) (lf 7748524331441874059332) (lf 3422773267)) (node (lf 102816485367955) (lf 8855301930079440338968) (lf 102816485367955) (lf 102816485367955)) (node (lf 136354475983000) (lf 105014769303560) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615707) (lf 945853783786012680) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393365) (lf 100066497314860) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 9150666010240467468316) (lf 16711622809) (lf 16711622809)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 6272640659568023879692) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 13087801408) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 1008906384169500726) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 1004423675128807474) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 8117396136133673811988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624270987) (lf 3228003) (lf 8707755008982864412714) (lf 13624270987)) (node (lf 1053937981793255562) (lf 8855364976076177129488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512451469747699730) (lf 138552827412566) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114405) (lf 76968229961736) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891726479364) (lf 1135014318145765392) (lf 8117513259410799607882) (lf 1243008891726479364)) (node (lf 134702859493557) (lf 8855446045267516456984) (lf 134702859493557) (lf 134702859493557)) (node (lf 9224371956382669815962) (lf 122610311200776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084797) (lf 1044938474622779400) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550627467) (lf 123158389325868) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 864791188308672556) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564517) (lf 105015708942372) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 7305739392490930634764) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830105) (lf 16912769148) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 16644472952) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 1062954528037240892) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359023) (lf 7748524305053594992660) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p30047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15dc120436b87920daa1b6c3c906d913a629384e8897314a425c44bb8a5212ea21bc3f5086d10ee1fa843a886b0fd421a448187ee120229cc5250a7147de11a91f6a3df14bc8f751eb842247aa8f1c3d123c5451629791448c930f3c324505b846a416a3d6c3d10f59462e3be918aa393175c8e4519b87fa466a8cec3fd2339467e32f919ea3230ff48c8516187e245828b6c57b22d9461e1e49186a3270ff48c9518187f246028a9c3f922a5121e2978486a26b145c89a42b787aa0ada230c53308c109ee11a827a84ff08d413f427d846a09f2203c3f9080d13de29784f688930ff4224444387fa110a220c3fd088144c611b913088b714cc22d44598a66116222fc53308bd0cb61e9832c86630f4c198433387a60cca1c5c3d107150e161e8838487070f441c1425b8466096a140c235050144b603e912c85cf08dc17342eb846e0baa246c3ff0919106e1fd841a899714c4265432b87a60caa197c3d3065d0bbe11b82ee85d308dc17442ed846e0bb2141c235050510761fd841c88330fec20c441587f6105220bc3fb082d11161fe8444888f0ff422343ed879e0fb227fc52f09fd13ee29784fa89f314bc27c44fd8a5e13f2893c3fd224d14fe296853ea3db0fec8f64bdb846a2f6a0e5c2370395458e1e99162a3fb0b548d780fe8f8f22b43e347d58faa07728fdc55b0d19217e43b885e902b22b440a51f980aa07ea8fbc2a900fa09fa8fac7c1114147ce2d785a70db147c62fd85fd0ad547be0c09144a3db01742d8841c817f08dc37786e905dd02ee05f80bb004d47ae292877d0a7147a637685170e65479e101839102ce06823e8c8350fa1460e1089182a3cb086c0b151e38dde0e128f0c6190c2e15aa8efc3d3026e0caa8eec873115722b445551db9dfe3a3c0cb8ea8a3b347648ed819b033a39f28edcea7032e3a328ecce9d1d0a066477e51d7854e09f27e0c74d0eaa1cba59dcfc1168a2cec1c78b1aa30714943be8539231a44ca82dc3fd0bd215aa7e0d18317420e445c94f659f823d940cb905a870f0f441c351d583be07a40b151d3a39e084c0f481c4a3a316bc2d5876685ab08c416a51cf8426058a8c1c395073630da3d6c6ef070d1e963c091828c931e141f6459d90da1eb218bc59d0c920c5c2a6824f0f4a22121c4c3d107112fc61e886ef07112f8e0bb81c697b717a4042828084e308bc03682709583188c30f856a957308bc03682748f2f0a3c3cb4ab7956e2ae45ed833d17c52ae619b833b17e12ade5608ab706722ae28e6cc831922140c64451cb806e100a8e4c22f00e609d2201c57908051e5e2bc85d307e208bc03680370f2d20f6436883ca38f036401c915d238b455407e47c190da1f028e1c63d0c6a1d9a8e0c83f0f87209c3e151bf8ab2156c37d445d8a5a02e422e51bd879e1e4411283eca3771e4429f51b98c1e0f3405482a487c31dbc1e38211073a0f828dbc77107bd46d60369172a36715dc38185f6a36315ec2e9822f00da45b413988870fbd46be40487baa35b46543bf8766a3570fec2998531083946a615b807f01861112404c8b51011469e5d585ef1919469610d91a3817203428d0d1a10afe15ec87951a1a08215dc821519f81e6123218cc3cb0631462e1e3918aa33b01ec221519b82f205d422151998a6204f4013817303f51ffe46387fea32f07940fb80d08f9b22f43e651958dd61ba42b540a58bc2189a050c0a1001e02928c9c07b0889450629980c32281464603d8446890f1bc424384faa31f160c2ee8602a31b20c443ac87710e9462e10883e2a31300fc0728026a30f1b9c0b8836aa30b0f4437b91838c2e1d9a8c0c043080d072e32f80f305d507260e481df039545fe2ba823e8f571f8445b87aa84830a4c120517d8dde1d9a8bdc7810e5d45e62a0917791161f8a8bac7010bed45ce01591718192023a8b7c7010cd545b61158035052a09028b5c3f1080545a61ba81faa2cf20e4445c8a511154596381866a8f4720f43d187f38fce08f23cfc79f113e19aa3cbc2750fe61e5c41b8402a2c71aac0a1832e9083210445a8836a2c315f401d84028c6f18dc3188766a2bf036407f515d8afe09028adc20503ba14e43e988c710dd45661fb864301b212028abc0ff22ab1f943dfc88f0f7d1b36047846d0be51b1636286cd0ecd454e0208406a2a304a4349914f82aa4536360914b8f9221dc45851498796049c34a831b0d82451e40988c7114d451637684fa8bf301e404d45f58d921b543b340e787fa039a2a0c5f90a8217d28a1c5d10bed039e2f480850889039607380e503f54506312845ca27f14cc31284608e730a3481147378e6e1d2c39c513d80b6009a895c23705f644aa3f8c53308b91e963d287f0a27722d44204887916a1fca429c79f10a51e663cc8886901b1e7c406480b908222d444447ed916e1fb23f5c8b50fd51fd64058609914a1fd20a0c2150132070a09ec13d0282009a302c6090aa2181289cc13f0276009a89bc1350266009a89ac6ed02f213ea899c3c707c144c617980e905d544be04580caa25b08cc159827aa25703a432a82eaa25307840f481c6a24f05d40bc8446a24b1d443a783fb07fa118211ec22b0479448e3a9874b02ee0e1a890c46f08ca31ba88fc05500b207ea88ed11d223e00ac0178f38a23f447474a80351cf944760168033007239fa88dc21107bd) (ReplayFast.packedGroup 6 0x4c262528daea5f336ac6e183d3079e2adc97c8da90c8a15fc3579302a60f0f4c1e78ab725f236a4322857f0d5e00e4981d303047d4be61e883d3079e0ba417392970caa034c6a28dc3007215fc11f87e70fca1f0444780fd25f2051c3578361156e36aa982c23d260719a444787e4a60336fc14a8d18a5ff12a46dc52fd86ca369a97dc72907754be61e883d305d2190432a86691b854bde1e486e110fd497632e925ca5eb1b8438752f3807208e2978c78d24054bbe339868515814bb63498129097544f60fd80ed22794bae0c186f909f545fe3b7917ea5d302cc05a8026916b089445a52e78d520cca18dc69902620c6a972c3a104ce493a971c7e90fb54b86166866306150b6e89c802705b60cba8c4c079046a46225acc46f08c62d6296fc33b024e1a5418d51a7a34e322296ec5030a122c5296dc14309954b662818a9ea5af082c0aa52d58d261af2078c12702522e0a076c0f101da07ea918c16924614b4e0e38be302ea0a02968c12702523062967c17707560702966c3d102ee07ea965c17707114b26031926a96132c242818afa8ef31de42f786df0a061c3a963c21706a21922962c251056d49e613f861d24f14b0e2348c72a5831894061845ea51b04c494652bf871e48ce1339232a57b172413152bb86da4aec89952098422099c1c786e702e248241b692bb903a20aa95ccc8f08de322a95bc21523454ad603c92b38bbe09fa3fcc60f071e099c14c87f90ffa1ffc41782a503a2482a934c3af24d14ac61089208a55f099c1c782990ff21ff43ff882f054a1cf489952aba55629e2956c1770f594aae6458475191d4aa60f591f7071104160828113004d4a9e4298480a5374a6c0be82e6a54b012c12752a380c6055294dc1cb25360ba2950c5e705014a7e36f870ea53b1f2440b529b8cba13ea94cc13b06554a5e07482e6a2ff14e48bf870ca52b1234258529389061d5427d529187fe0ff427c528584ce46e4942836ca51f05dc0e2528d8d320c62945c019023d4a263a5874f09fa4a1e0f587f08fa31f440d15285903a2002941c7c70f514526025859922914a060f584fca4ff0864926525f87a2497a93ed17f0a7149ee3e3882d07c549e62f487f0a4ef16b420d52758406489c41888750a1247aa939c22323ff1e0c8ff523584fe09ec2f49234a4e30b1c302522184321e34910526fa266068c3e788308cb31964356519981324662936c17302ea009a935c12702a949a60bb8bf0a4cf05cc08481c4a4cb1d343aa8734a4c747a424d81c4a4c31a8c3b3525f8de60e1c92ec6590ecd496e30a82a4a4b31bdc1c452578dda143c39a52558f2a494e3ef823ca4a3059c1c881a2a44f0e7c913524f82ce1b841b6524d8f1a14fa925c5df04f949263b89247a2661c3c44f882aa48b099c1b6451d8f061472921c23f0fd220fa920c1f102c548fe1ef91c702a948f689c8330a4771be427f52398d3204c425d5237826e0cba04ec03f013948d60c184fc8fab1f343ea47d18fa2230a919c17124631b9c1b6522f8ce61cba916c137066148ae1448f2ea4531e3490051d7a3ae44ca913c7712265489600b841aa4470864910c51b0a7d487e0bc84fca43b16c420d521b83d6034290cc6df09d5485e14a9215a2da484e8bb85f6a423084c08781c2a41f060c37c84fca41b080c905c77b2265475e3dc88308a3b14748eb52098efa44ca903c07b0145481637684fc913320cc44c5203844614fa900c22323ff146429f51d7843214fa8e3c7c9106146ee0df853ea36f146c0e151b5899a106a8d8c853107546a636f84e8a2ff227c438516f87ca0f0a8aec89f0e1d456e03e80850fe1452600587d8a25f0774441511b8c3618fa468c0f30cbe0bb2467c52522b50c5e1168316919b0ff48d448cb86764522464c57722dd231e2bf9164917b15dc8ba48bb840244ba3d2c6eb0f4922de11991d6916b14b48dd48ad878e46da452c22b238d100e1f88402912f0a548d84877851e46d2436c03922b92196115917e847308ac11c43e3878e0f8a152c3cd054909d6117827484e708bc139431b87960c6a127c22d049d0936116824c849708b4125443987ea10e211fc22b047d08ee115823a85af08c416b42d384620b4a41ac3c722350f7e1e383de87bb0f1c1ee43db878e0f6a23fc3f708fd11ee1fb847a88fb0fdc23e44eb8a4e13aa3e9c8350fa520ce41a8832903320d440c41dd90ee07723e7c8770f9d209e43b88648f7321dc3dc47c990ee1f223f4c8270fd11ed641387b49023209c408400b90da002a435c86d10d51ece43687b290ab21b442a47a1912e1e8244ac8971129201644b88048ffb225c3fe485d915a217244fc8bd1175207645e881c8ff722f43fd487f918e21fa3d3c8c70f4d218e463886290b3231c42c481b918e206a409c8c71025223e447889e90d3223c4344825911e2092433c8a510cd212e452884a9087229442147af914a1eba424c8b710911f7645a87dc8f2b22d43ca484d916a21323a4c8cd0e9123164688748910b23243a44883919e1d22440c8cb0e9121fe46287488a9b22042a6487d90fe153243dc87d0a991f7643d854c8fb722142a647d9910615320eec7db03b91f5e3ec81dc8fa71f740ee47a98fae07723d3c7d303b9014e3d380528f431ea4029400b8f42002a3cec79d00151e6e3cd800a8f2b1e5400542418456)) (q (ReplayFast.packedGroup 6 0x3c00880290922127465f825b0ab2156c2d38283088e0bbc6a284611aba36cc0f281ed038638c47158d271b6f138c5a64db3881610a46368e5709c6398a60cc12d18ca07940f68c192302454c24e8cbf09a213640e18c7718f2097c5a58d270a0a10a47314d59866e0cec6294c19825a31940f983d30ec20f3c24884cb18963064572833704be09746d94d279a4e35640cc8e309b6737bc2148dea9b5f0364321847e8f571eac11e4dad86d647226d5c52b01620772516ca2d067228ba6d4c0d722a9369e2bf8e749aeb21543f34d5d9aba389c6e68cf11b1637741f9822f050e01b402680d71a324bca6a2cd351a26349c68f8d29198e345c68d83f30462035c026807310ca346600587e699b7127429f4cbf8eb607b4248849d09f531961e983d5186f16c402e825a979f156400b825a979b17748c8412d825a3514986930893d715ec11e91772285232e01e8581102f490c8b5479f8fd208fa366c7df0fce1f8c89d87b311161b3421c44a980de1f9c3d98092862701cc2eb843a825b36cc40b8db911961f7c40487e5111e35d401c87e70f8203fc07e84a9025a1e7c6e1412d825a080c97c83130cd619a41cf8771067a36b41ef8dab105a0bc440a8da925be0b52254cd75102e36e42c0857f1b5e12a46e148cb93d635d4115886d1196370a4f5cd7507a20f3c63289eb1b5a369c14482871b7e34645e3c72d156706fc1df48179aea00e43cf8dc30afe08fc3cf8dc3062635d42bf8db300721f9c3f287c1111e205a465cd750072232c9798d750af636fc2ba8dbd18ca36b4394898f8c721812465c23f1ae91e7e6ba8039094636bc2c0879f0fce08fa3cfcd750b0200e40d2c83d22d504b66ba88cb1b7a15d409681a5007208f43f3883d0f3e370c8b593068f3f1e7c6dc8d75119636f42ba812d034a00e411e87e5111e1f9c3e08db30626205e07f866b0dfa2f3a3cfc8cb1b7a127498c4595830e1e7a136c399171509ae40b87c902a105361e983d5079e2f1c19d8ab2825b232c6de92f907a21d4c3b083d5079e31944f58dad1b4e04b46a282fd060636ac6e186d90d6e30dc1338bcc825b36cc6ba803913d6369c6328dad119636f42ba822b25f232fc1e283d5079e336c11f87df101236dc17f82f11b8636a418982d705aa0d9c1b4826b04ce09b44c7835706b21f743ca8ab3179a164c2ca8049025a0534359912e9b6f098c465c1f303ca069407b88cb13d6369c1308cdb02c636ac0a7932693d735d499293212601232e0d28db31aea00e446580ff0f7e1f9497948cb9aea232c2bf8dc30b0236bc0d289eb25fe2f3e0c383d1079e066c1df8dac93d735d42bd8dbf0afe370c39387291b72066c6d648cb9aea069401c823d0fce232c6e18db70f824be46ba80391b6603fc07e81ff045632fc1e883c507a60f541e786830d1231a44f58c39182e2f3c96f8167024e205c0ee80af015a002a6dbc8cb1b8635d40d28039047a1f9c3e08db301fe48546db8dad0336127c6dc4db7a5f20be46d4864f092636da90ac8cb1b8635d40d28039047a1f9c41e87c10fbe21346d980ff093e06946d98d75007236e4283916b090236bc24c8db6919735d40d28039047a1f9444787e70f8236cc1e983cf062619ac4658b7e862719141898da89b67036406b8db7148636a2465cd75007216d433488cb01f92c3e3228039047a1f7c40480d705aa1f9444788a50cd619a4465c76b1195290e1e883d301e703cc32f82ee8f3f1bf41df46b58b0e454a189c3d107a6190432182ef01e636da0d2cd450f3e36fc6ba92f914860c0c6e1857f0626069468c829524290c4e97c83031b860f441e786fd0e020efc0de8db8834b35143cf8dbf1b664be452182f71b520c0c6e186451aea15fc17e8dab071a32fc3ad83d10ea60f141e983d5079e021c0dc9325077e369c37e872f051214045b5896d17162dfc587836906ce0c4c0d287cb0d6a199c45187e9094a08f401e8dae8d6b15fc11586b510fe08ec30992e28f3f4be452182f71b520c0c6e186451aea15fc1e883cf26564c8c9908da7050e34640dc83bf0dfa1e7c11f5323a656290c97c83031b8635d42bf823d0fca223c17b8da90c8a0f441e7866b0dfa046c1df4a439aea4be46d68c65148636a417d8dc30afe4cac11e87e5111e4ca4991532b9aea00bc66d53298e0a12846dc532387a20f4c07482ef0c8235d497c82fb1b8615fc335479f8f3e1f9290acdb3242a35d2521cdad18ca290a6d9c5d31b66369a98dc23925fb4c6c0474c659aea0a4c1429322948736b497e8cdb07a20f3c68c8b8b1aea00bc6d683651b4e290c0638c65264236fa632cd750af645b46d987e70fc61ecc4458095073217da60acc6506763052521c3cf0192290a97ec3d1079e2e2c99292fca64f0f441ea83cf159e2acc1338aa6a64b0f441ea9314970f2e8419b8b86a64736fc6d3932187a20f54925531f83720ee298ec65505d14be697c8d749b670f441ea85cb0ba20a0c0428db2a6371ebc3f153138da60d8297cd2f904c24c4a98ccdaf085e336a98bc1c307714c5603c827aa6274c4c66d515581fa45544325313886236f297cd2f9261a36bc0a38491094612946db8dc31a8a03642bf9311807203f4987d155047d4c362168cdaa617169420d52f99b560f4c1e78ab725f21b441315307894636ba97ccdab1b864c1c6a292f9007a) (ReplayFast.packedGroup 6 0x160401e87a322d535fe32784809af736ac4414d41825a08b41e883d5048e09143ed87950b96019c1414c0d8b12302e2ee860697d30e4c5b94817906622ca0a6c24b1b0605346bf82611b3610bc66a481185ae20443ed454584120f8a256c77707c506961cf8b94829b35ec09683111a2e1d6c0f681a50a8615e42be8d9f1b4615140a688171a82126c6c784ad01c6365427d82d5179a203c6c58855113b138c240481781ae00ec07e91af05a9053699a8d77025a0c441e883d3079e051c19e814d1816099c5bf4545a66a35dc1e883cf0a8a0d946c0872907760efc18181871a82035c01d91fc8a8b0f441e98bd90d0630320d2cd7b0a8a35040d280e3092a363a0d2cd41261206942538da2834b04b41888645034915166bd812d0622035c01d85451b1e377407e87bb10120b5432284931b45151601d80d7025a0c4432781a585aa0694407424b849615146c18d1717d222746d182fb05f2350470b8d411b0200ec8b5883f0f86205a44ec24b0a8a345c5f48d83113a38e46a083d107a60bbc00880d3003e373401d87bf01fe061c051489d9486363c32183f10ac2154c6e18d77113a367c8d9933b0cd6226c426848109c246446c585d71b654be63ca87baa36722746cf8a4325f235042b085531b1e190c1f891b30cd64cee37e933aa367226c01f8dc31aee1d6c0f68db30bae362c03d8bcd09f606ec0514db3825a08b43ee85991b362ace31c8602913b15846e18d770ba6290c6c786431566350417b8d810e060a34335889d111646ca559ca431b1e190c9a188a10cd61bf41e883cf0e061c046c08ab31b292fa652183d107a60b9c94b82e90022034c00f865517d20f441e783b9037e12c25f4cda31b1e360c6a0803b0c8236046d98be92676367a6d9c6fd0cd6228405187c1030e457a5f4c03b07a20f3c38185f117d22fcc45083911b654d0e41e9160a6831fac1264dcd907645822a2c24b0a8a15f46c145458496290c1e883d31b06368c32a82ef05d20bec0698d8f1a8200ec2bc85430a8a04b411683d107a6195417482f91b02345c6cf93351aee205c3dd884d090213845e68d8b00e61e540258cd4902f03fc0cd849f1b29092e166824b0b0215fc2bd8d251b9a388470e82f905f64cd46f98d531b9200e470b828525e61f9c3e080ff0336127c708424b902e092a8b2c011003e027a8a8c017013d397e8b591670be5205e01e88169c2f034c72f48b18022007c051424b84964cdc5218e17198234947058d53007245949a19341047e190c06c83f7025a08b41e287df0fce1f9442687c1111e11fc240915f01fa19a4335869302521b7c283816903fe1dac36091511162012c41381dd0f2a01c42755341818e00e49a0812ca687031c1668039025a373471082f51bce4d0611f87e70b3a339c025814f00c945966728e1d07aa0f3c99282cb1b9218a414485d3265533961ea83cf0c720b2a2f8c64322c9092e99b8a4307a20f4c8958e39252e19042b082f305ee339470b8d251c1638846f38df31b860fdc6e4828504761f7c3f387e50fc61674447888b19ce00bc1258df3050a38841ea83cf059618a431c85f11c39092e096804b0fd60f441e980c700ca092c9a08337067a2df41c98666a68304b411683d107a60f3c5bf8b8b267f091c13787dc849704b41ea83cf04960cdc5b545f18e06174c2f84ce5807a339499ec79f11454cee2a985610c0d370e1e883d51b8533961e98e390c8244ac6728669085a3432672c3d307a24a5c35782f71c72154c320855b225610b46808d0d19ca172446386391a0d4ce635b8668a66f10ac2188ce6a66b0f441ea85df1b854cce14a823ca663174c45e532f89c610ea996c7e9047535161448d44a65708ec994d1770be54c9e2f98dbd1119450e049850722854c8e1ea83cf05954c6669282871b914c362e985d11ba236247244d459a36362469443f380723514666412d825a097c1f95309807a00c466a53078372028a980c56105054bfe36885c89cbf03641e883d314860bbc32a8e5ea5f3035c06c8d7b1486363a921c6af0cd14856036806f1b92362470351c9891e13f28aac33b067a2dfa72bc5590c0d372e1e883d307aa2f3e13e8bcf04f5319663285750ae6360a632ce170b02366a1f9c3f3025a31946e58e168f5320543d44ced8ab217fa3ccc54f0ab2180a2dcc7990b71319609683f318ca33b271ec02f19cd38e61e883d31c6b03a41774e3182524b54715d14b02a137be2ee91929bd71a0c36c4ddd829e33526e6c3d107a6388498e8dd899db33b4700842919cd33b66328421085e33b26e5cd0118ca108c71a4dc380f20a0a6dfc06d011d36f63f4823c9b130f441ea8d758bd202141414c199aea11fa587c02f10c90fce0968c65183215b42c3858d0b160f541e9854f04b60f442a880170506154c00c82ef07e62c3c2148d891c7a38e46e5849d197e00bc1448e31088e1c044f58e26961f366c73a8e6f1ba2378424884a50512395c5878d6a87e734346838ced1a02335466f8ce10ba60fcc2cb822b051219143ee87df0475306609683d307aa30642d3825b1b7300342034c19983246048a984070052124424e8d01199a331c66a8cf319f6219406c819922ad36ce3e080fe9abb2bb46accd59183d3516017802d1a81349e3ef823e983330640968c6507a21d940fb83d307aa46048a98407001a))) (q (q (ReplayFast.packedGroup 6 0x9cc9a180530c8610140208043001e166c18d87c122be1e84140836f093a476218dc57f0fce228433586fd0c0e21549a98f00849300a405785430afe09cc0298643080a003c18d8295050e09242cdc2950afe190c0cc933501fe181c3e086fd114219aa207c3630501092620787a105020d8c16b8809113619ac37e860704910c6e014857f268608ac321886d114a1f7c3f387e50fd6202442687c1111e120423f915f0cd619a42938129031e06240cc86df0ed61a4c20782d705aa0f2419d81550f8a204c40d88590f4e21fc18d924f09760a7c2cd80510499103e24e8ee084e702bc2a1857f00a6190c20280430052003c1398295050e3aac74b8603081b0af413f4273847a1f7c426848109c2111c75184e3081902be02985430c8615fc014800f008603640718e99015e08f43f2888f080a15fc33586fd0c0e3aac380840c815f0a441438e9d26a63a5a029c543008600a42e58053015e036474a8ea304e61f7c89d836b081b127475342738afe09ca057c54300a6190c0218029001a02bc74a8ea3045615fc037840d0fbe09ca206c5590b960fdc42687dd0f2a11fc259840f26b109ce8b6823d1d560a1c2ef8e96815f02bc2a14249893a3cba057c5f104e615fc05782490b96190c1fb88570fb611fc206800d0ab212cc20d805300523c449b7849d1e2917c601482730afe1e7a139c0530b96190c75d827310a2210c3de836b80de4cba139c48109c61ef2124c22b045e3b0c2ef8eae815f014c01480af04560922057c5770b96190c1fb8273015e1f72139c02900a61f7c07082499d7604be9b787bc81c30a5443640af8052014c2ac8643001a0fdc426847f0966106c0578795081e3ae478882950aee1b3443640af80de103478840538b96190c0218029001a0fdc2ee85e90c960b340708e951d863abc06c8577051e08bc03685f10c122ae413980af00a61f72057c8890fed014e1fb884d0f2a120423f812f015e09242079187103a014a070c64b059a00a402185e90bba172c32183f7045615fc34b885501b203843ef87e5199e332c7558e97110e1f744478295118e225c55c866b0cd2184c370876b0d22221440e836a8c97010c325869701c6036474c46978afe003401486430bba17a442a87e5111e19a4335876b0fc6222c11585cb07ee1f7c3ee884d0ab2120423f852709661b7c20d8cd3052a22f434b87a1893a3b5234bc697045601b444b8795079a184c09780af0492103c3d0874899a73b6478c806d081e1e5242ad16d047a1fd61438ed88c97003401480430bd217742e5864319ae3a546698ec31d5e3ac406c8577051e08bc03687f506ce1824139864b11161fde45e87bd893a3afa325c0d90c860fdc42887bd10fa1e6c23f915f025e02bc124840f031e4d7a304c5590b960fdc3fb860910aa002c43e847f0966103c32547f585ae1fd48fe464b88363ae22a1c02900863ab406c8ec50a863cdc9b6935a8a874dac7918ec50456010c75680d91a16343c20280290026003c1fc83f708f2177422384e12676221c42684811afe11f42a585430c823b9c9a1856b1e064d449b28edb00da2ae41398795015e3b1c0978f35268a1f9c3e080ff031e06240ee88230c954cee76280431d5a036420280290fbe1eec07f81991e624cec11c536b80863ab4014936b26df01bc06c819909c603fc3dd913b109a10ec2a584808c97192c327836aa6db06649b5c49d1e614da614a857b26cf1b3414a857b04793b1e2d385a51d8e014478d47f38f661fca366c06f0ba21b329b2c295050e3cdc76d93638bbe4d4a9b0c5a508314d0e14893428f631efc3d8535f8f421f5a9aec36f17b54d6e8ab916ca6b3106c750480f9afe215440753578eba18fa9aac29104794d462ef935125d60a029a9c36f05014d46396934aa69f065c8af534d8dda13da9a5c5df0c0d4d262ef8602a6770a1c99d85df1db54d1e353856aa68b15d411e5343832e455c11e533b8522181c3968f02a66b08ac32180d90332457c3dd87bf109a1f94240886d09c2138c1438f211db24c262f48446811f01bc04752fb82c2056c0fd526f8c5617ca921c5990096093260cc64301c63064587443980de174421c45f18be2065c45087c122bd47f62e9828f157147163e180fca36747148b651af8d564b6a70bc035005e3a1a6eec0e305ae385c11e4bc79c2e08fa0a6c8cb02990ef60a688cb0779203640b86bc8b2b0f441e78bc6877b0534125812d07a20f4c1e78dd91a4a354c01c80d7101a0c446f391af264a37248fe8ddd1c3a0a2411e87e70f8203fc07e8187028e165471082ff077a19ec1b045958072092c6ec80d71a4a4c946e48289047a19142ca4ddd81ae46cc71086451bb946ce1e883cf236547f61e883cf0afe15ec7108e1d23670bfc97d51af9bb204b46a9880d0622379c01c8df3235e08fc2bd8e1d266a372414292f2a35f37cc6ec8d5301ae00e41e983cf0fce1f943e0888f01fe03f40cd81471c22127c1858e2106c215fc3229242901b00e406b918f1c42124c24f8e0b1c22193c16a880f101a1f0442a87e501fe35fc11f819b09c615ec6f98e071b1e38728c7c57f0c8a08fc16a8e1790121f7a6eec0390afe165411f4dc385fe4c4a6d9c20324dd16561e883cf0fce1f943e0888f01fe16543354dab8c72463a6c7c729181935fe0718d7e9b17160401e823c8f47) (ReplayFast.packedGroup 6 0x14cc8f68415082e36c42ad8047045a33ac01586971bb60d3c898469787ea2504071869695f714b429884df022a2ffa566c0fb094a38542178cfe952f36ec8f68e328fef177c300464d810e03ec0f381ef094e35a46af81c300de19346b88a97159a2bec24c8d570ae600dc8b58837107e1ed4049819d0fee354257dcd69010e079c0f781c31ac6138c296852f162a2edc0ce92dd1aa21ca45dc4adb8e5245ba566c06f15b621346a18575006a2b343f387b3107a024c8b5819d1aae354424c82f91ac625046a44adb8fbe350c566c575158f00d411e4a97894e35a46af864d1ae22a5c6a882911a852a5e2c487291a860a1c9a58d469283138c6bf47f78e52213489d83c10926358c271836b1afe175c6a4836f1a8d193603780fb0ade17443fb8d630932355c01b916b106e20fc41c913b0f6a222c21d864d108b0a546a147f78ba20fd41b5913b106e472c2518d568f87195407482fb05d91936037914281f7193407d81470a5a14c42538d6f09be1b4c6f8814f1a091ae635c87bd915622023cec6430fee457a326c64d1c361e7424e8e670922396c2978533233a3934271852f0a6631b4296846319011e763268e1b1a0a12747338d3703f2079c0f784a51ade070c0cc80d1019228ea34bc8530f39193634b864c8e23082c3ba853923ba1b02326ce790afa45ac41f87e9047e367225ac6af09bd10d62e8885110a6210c41d843b0006100a07dcd0501f610b470d412f80961e5207dc4a31cf2124472d8643096a393424e84a501f6399c6b7884509c6036495340fb8922396c2518e79096a393407d85ed0eb21d44296852f093a399c39784e30e0204bc2318cb2825f1744271843481f703ec09784a31c3504be07d84a71ade00ec097916b0b023672097c0fb0926396c2538d6f0076036438840fb81f6399c25080fb1cce123c6b78e5b01b204ba325c54f1cad04be07d8e67093a386c01d8e790e22458207dc0fb1a6e39cc0978e1b0817162c8a9412f8a0204bc296852f0802102c08a810f086f2fec592850517f1102e70d8e790a6214bc6b784b1007645841ff919f107e378c3e1810181ae03f207dc10101f6124c72d40fb893e128c2538e67096a3934271812f010e07bc9088e1b006e01bc1fa864b0a6214bc2998d6f033203644a08b5701f61eec20587951c6e011c20b41019ce6040473384a11ade1934296852f030e065c290872d1bf904060808033006e1ef46b741019cf204042528437092a396a21bce791c3615f48b58837109a44ec25a8e4d00de04bc325864309c610dc2408d7f01a6378c08a815f152e102c71b4a9783ea14c43af853323da1054198855b05d504066b781991b3a15fc9878100918f0f941df48c1851e4cc242ac5310a5e14cc2218441003e15842464711a38a20fa25ac52f0a6612d48ce8d36896b36743048e73096e374c25a87b30fce45b225bc52f0a6602142f48448896b00d43048e73052a36fc0648d0488a31954176444f896e12d4228844f225d04be38886fd025e14b42978521030e1936250849d091e127c6b78e1b1cb639e401d916101b21932388c7110ec61d44296863f10aa2ba445fc46915d521562998ae28e231c44250812e8e232bbc6b7812f0e4e39e4097849d091e386c72d803b0afa03643218854825f04bc38848bd86de0eea097c12f1575184e298852f0c2522e61b783b891130ccc1b047bd894a386a097c12f0eb21d443de888911431a2439948898dfa0bc439482fd1bc639e46b78d9d01ae19142bf803910ab03f43fbd1f50cd51ef63ac87510e6a0bfc397412f9cce1d4409787110eb22aec39983b70f7a14bc573850515291ef62968ae88f430cbc19882dd0f3f09642b547119cce14b43888ae90a062bba388c52f15cd04be733852d0a5e2aec3888689025e1e7c57c850915f91e7e282850716051c4655d8df11cce079c0f7871102360712388c1f50ebe14bc1db82f907620cbc3888ac715b60ce43418afa8e2314b4297871115ba2b2419c868316011c462818ae1159a0ce43418b088d9b02c492d4697807a3672326d1c101f5192e32682c70c951a460dd80a08c9b14c453885310a6619342358c6a8c9b14b42988c788c9714b42988c790c9614c4299846918d5192e2988c7a8c270ffc8cf46098a5e14cc2f8c5dd0881166e3b787108a871a4c0948777067a0f8c41687c710ba22ac0aa84eb897610a436044058df2060c1c4431b8ee21b7c92342738ba215e472f42498c9a1b8416b418f80ba48720c4c3ad0f5904be54b92d9153102be3c0917c80a7077c90d404f8a86014c02780431d2a00a405787c122be06643de40af815e3b0c32188a111921ef2057c0431d2a036432184050052003c0578ebb088e138424088570f86457c0cc8ebf0a26181a057c0431d2a00a4097404f80a6150c3218029045615fc057827326860924166818f009e0a1c43687df0fce1f94443884d0f82223c240915f0cd619a40c481990ed61b7c38788c11172209c40d8dad09d5063e2bf86430052003c8b6935b052a1f7c0cc884d09021384223849d0d9a3c7a027c029015e150c2bf8273268608ac32183f7063621b445287df0fce1f9442687c1111e120423f915f0cd619a42938129031e06240cc876b0dbe1a4c38788bf1182217441384bb09d601bc005804f03ba127467c431b849200a405785430afe)) (q (ReplayFast.packedGroup 6 0x487a9c0ce2b0d794dfe1b7827ca6fb119c5d2537b85b2458a9bcc143066549f624784fe8b3707fc3b5850924fa166a9bbc13109714dd639688b4a6e72ef419d8b84985f0cf419b8c2ea6e308546d6536f8a120e7c41a536d8a3e1cca9b5c34106194d962328ba4a6bf0b640c4535b83d20cca9acc12706314d4628784fca69f10bc214903ca68b03940a253438d2a0cec36053418d16163a941d28302a14cee07781faa67302e403b807b1b5a49bc22d50bb8e0e1c0c85d53358906137a999c4950995452e0aa914b0d794cc60a18330a65f10b4799529fa6821f7a92dcf3321de108c87c5061875e1cd26dfc0ef24b530261cf88ac8fe700d43f98dbe800700d43f980028fa305a43e8929e980b417c211906082af0dbc184415382ae073c0a94a5b980a296c2358c08a6570dbc1df530f89be123c26552f98756028a91fc209247d4b762f78c54a5b7060c1c5514d8d2a453477352d984124b261ef92c7902e1b028e0c7570e9e4702953cf1b1e6a1084787526f80b6131420d525b86e20bb2929c695024e44ba90ed02d243a3aca928c7011761493e03b81ab0145491e11381faa44f0bdc8b1521d884640ba90dc33915451a063a7875d0d02171436c51fd805a3ada8fac3750501477607482eaa39706fc05051c58a3e02828c6c429085e438a41ad1eb231a20d28e0c5190e5d46ee45c8332a3670454186409584a20cc2048c6950d81000e04a800301211ef63de86c0912722ac449519f80f2027a8becbb1171a0e4c5cb516fa5f203fa8b3c0eb05d5455e1c492cb02fe028a8a1c215038144d632280d705ad43d601b8272812703fc00480929ac7035c6b14a41810209fa51bca3714820e6452647ab805e1eaa408c3f7102143862bd932a9bbb193c6ee4f17806a4d6a789c03523653c462f084469e0b15c499c4da9807236a2773c20725913b8610c91ba919b0f544664e1b8b42386a514c205145102be1e880ae81c308ac0704ec780664d3a6f2c13f1bc936863558da09d630e6c9064e17807a385a74cc3b1258d39ee101922690db08ac43648358efa20d273cc52f226939ce11b82351ccf0eec72fc3c31cb705dc1c54e578082481a728c5a10b461d9a721c5151c850c6634a83189c9b144493f4e43890638ee0bc84fa9c6f15742aa85c89c5338a421884251e2538a687a84271e4d2a2602d841694ff07a40f081c294fb29fc53e846708e6326a53eca7f14fa119454444498bc2112270dc5d90b0615aa53fc47108de118c53f4e098b521062702c05703f537f66fe8a7508ce31ba6fec47108c629ba6f8cdf108e211bc53b4df194ea11cc6444de584ae0cc26e0c215016a07ea6decdc11bca36f42128f0a9bcb37946e0c42d1b8137966de8f049bc7109c8224dd781ae34da6e9c59904993706218842721c136f6215841f1e2d36d617982f103891eae3d580649b6349741764dad8a6602e40fd4da5841205426d0c49325b528a6282853890cf080c10682091451214643388509b3b18742b54d938a7e077c0f184fd0eae1fc26c6c079050135fe3a787570e5d35f610b83ec9af3080c9284b0186720cdc5804d6f8eea4b523cec0390f39358e32282d495b70bfc56d489d81b222726abc2f505d5354606c93109a9319543464d378072455c11f4d0b90b2229a682c07919ef0a9c13d4cdd803e004404d4cd38fba349a566c4311599334601c9342813b06e404e4bb9807208fa207c80904621f7416b85cb081d2c560cd87050f392bf601c80fc959b14c42998cef23da337255cc07904fd2156175838a906f01e4051481181c6193c4084797858e02821f8c2c70c01011e023860907e221546a143f19572215402380fb096e35e42508d9907e212946c343f18ba60a3c036856f07e200dc5668da5092a364c8e58797106e20fc41c8363109a1ed444587c3012617dc6be85071afd2b361f888c122ce472a55cc8551b4119a6321866890ab011c07d8afd162a2ee46b88acd1572215472e4acd8a6214cc2cc859715992c268f68e3a957314bc299822b0aea12dc5848cd11572172c2204cd1896e2c2401a857524a5332e00f811e95730fdc44387dd1572193c32183631bca1f0c73d4bb9808e2bf458a80fb0ba612dc584857524de00d42ba8cca962b011c25b8afd1a8e12dc01a8b091bae03ec2508dcf162a15d43b187510c7e18ac5dc8541199722343f49332977314b429785070a1232ba58ac0350aea14bc2998b150fce1f8c3d9888b0126019c22485cb24dd2d5e165825d056d2c5601a857526652c2614a82871bad2bf6304804695f715d46de4acd9c7647b46e0469787ca0bf41e14047808e128434b49418bbe0a02420c2110efa0f8c8c691ea8d2f011c07d8cd1093a10bc6ab4047808e0dae1b580fa8c9b2d4c2828c8a86d710c46684047894a2b3432680fb092a011c1f88573006e1a5c1b58e431ca2190c8b5883710821f741158d8c908314c429985990b2e36d48f68e2886d703ec2b9836b085e25021b5c03706d621048b54941892a33da34bcacd0c9a011c01b80fb0ae645ac34b8da5107e1fa401b88648d2f152c3268acd008e00dc07d857322d620ec44786690d6e1a5c0af842f19c51a5e357852d0a62137a023c0fb0a5a14c47048e25008e1abc35b8de902be137a023c0fb0ea21d7c57d86d9008e38142148cea808f1254707806f0a62) (ReplayFast.packedGroup 6 0x245648a89bc82632bfc6558c29188a04c465749b7936e287a33ac7570eba19d25e0c77b07c5279e19c833d158524564f3833d12292e4606b918e96bf0edc3ab874f27612bfe614833715fd2cde3a7875d06b22b4a343c4231f2d0c9621690788123176416386030d0e02441928893876e130608d830c864b0b1c26082c3064a182e627846f18a10c9630585d9058e180c2c1868705764f5c3a782230a7e468c39683248c17176416386030b06162c15d809104c64f1c02e8dbc8123130416382c306b20d0419a85ed0c16314c62887730b6e303c04888930c5d130616384c1076e176430186870eae1d3c9b647f38fe62cdc1c78b1696771dec3174ad38cfa1b62565c77b0c5e22649054a6b87360e445c847f387360e445c747a186824e843d0479f86824e840a19331208a1e7a3d6c2870fe512169f484848b57478c9d687ac890b08cc2d593c70c4e01742424a1b83c207c406849b78eee286c36189b689830b1c15d85d90c064f5c2c184c1043646941ab826314d62a6e0b193d50222028a260c5d9058e180c3408bc109824ae254ccb3115320cd454d93c116764ac49058cb495372a7461592b107362e1c5574a9987b60f8c3bd8b5e898313045e082c70bb2180c2c1858b15321cb454c86870d022b2c1a084df22c60bdc54d84b095970aec163868715321a049eb8acb05fa1d748d1826303c24f1c02e9332959712c426f8a9b897a36f254cc77705862cc434382c70eae1d3c3ae87330a02461c19a833d06720c3456580f727822a6454d913315a620c254dc39b07222a9254cca9b15312b4e43a87cf0a722b4c8f38a98a30f1d5c3a786870e66461c250936aa30f1ddc1618b3107c61d5c3a787330a020b1c597c83110ea20b445587770a72306c3618c888983176416386030b062cbc19a8339067a033c5e082bb27ae162c34386810a9e1d7456593c1064a1cb42604a9b88de2a6a565cac908de2b2a597c0cf0bb20aec55c82c317822cc4163860327ae02e42c1858b0d0e1a042a9854f165e0eb439691870682153c260c4df244e13028c3c0cf0576130417e803f04c6493c8fc44c181721d943b184b109be4ce407684c1230d2cbe3bb83e310621f3c43a882d102a021c3ab874f0e66140419284a10a720c2c16693f7165e0e240b281a307362e149ac8aaa864b0d049b58263060e00fc19293d501452cbe54c9359165d2f063a7920096bf2d7c1cd8bc0a82316dc3174b31a7ca08241018a98953b2cc419b8a9ca7ef4fdc1774c2b960230aa961d2c3191d26f64de891ea81f144c397540d88c6295aa05c513245d502640b86be80a30144127415380c6054aa03c11b0391501607b8150a80714643994c4d989a315296ac81725a9500610481ff14714ffe44f8708a3f31d943b193e923f2096a113c1b5044d4efe2338c4894a7143c3974a5194a62ffc19c8a5094d704dc9f44a5f821a473a52ec2d9277e0e1a51ac69506724b22516ca35145a0cf419d8a5c946b29ac51a833714bd4ff60ef853ea45f1d5c3a7922ea7f7071c25081c0a7f327dc23189ee95232a4c19c8a9093cf245419c890e937b279c19b89bca7ef1d943b180eb26754fd60908330a7e7157c2b2862687bf1ddc1ef53ef87f64fba9f8c5a9083947268e484fea7df0ff49d493ed8172116a593cb2717dd4fae3ba877718bd4b263bb92c8985f02d402f4adf95960ce456f4c15985e305296cc77725b14fa602c93c6a7cf32442848b50a7cb0844102820b15250b6e6f282daa7c7161c9cd53e18b5210529efc0b5027e017a9ebc54f27ad461e241881f830a36b2242c75d099612141ff8d9c8263461c098881ea7bb2b740ff8b40a7b73144627846918914f663b287570ec61d3c728939b27af15443134be78d0a35fa593cb2707222f9a9d4c55d27514f1e3b287570ec61d3c9e353d58eca1d8c9e9c07700ea07ea9e8c041013545a63b2876327764e3c8b453cf801a003c06253cd80ae10629e5c5e304fd4f2604081faa78f474412d53c5834e028a9e1c2ed06654f0616c8189277f07a41975333a666137a9dec00d002e028a32fc65f09614bc628d92f089d70cf42754bf98a062fe29ddc5e304f938ae71586c0989b141c62653b98bde30024d6c46517e9121624284ca8ceb19d43304915922a0cec4d653b78d121cc2473c8e7067623629dac471272148fe00d8418915b058c081811125d113ae094869304121ddc1cf88ad247e20b442e88ab09d54ece093869527014ec6344936ca75f2c2c1c88b7094830e145208386a75b05fc13f53ab81e2233a9d4c5630c4d047e01f811ea74f176430053a582ee0eac16c8386a7471a248e053a1846608dc196539f8bc62ae29cec7570e9e0edc398539b8b4217229ccc5d90c0536763108d9ca72f0b841c3539596320e7c5e1528d866e2e224bbc183077d1b0e2db86c292c70ffc1fd8977235e258a338c74f0eba0d6433886d8970f45545c3465f846e0ffc32f856a930f2414484856a92ff260c4c3856a92fb25f44bf856aa08b0b7419746c386720242098c69902621d5c3ae885d102a1b0a39dd045084640fa361c4b9251a11e416686608d7f1b0c39d86bea72703140fd539188c6291a9c7c07d04fd4e361ce833d11594e169c284de95432dcc19e8aa0a717036469b53898922132a9c3c39f162d4e1624191ae8d030d6434053838a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x11f623e8e23085a343a23ed4591ae6343c21884271cee38fc2c385a5080e0034020841b1a7e12f40648e6108fa161c2958525109e212423b8629099e172223ec5270a52036423e545b8f1a446a903c1b9240d5166687842d094a388a327c64f05a910ee2e8843aa2b7186c8ad92b2a8af11d42368c02a8ab4eec6ba87f0a8a7143c45a54518cda19e46ce544f87a61a843b35309810a4c22a25c05d289551361db8736a8931e3430d853f03c6117a9a7c0130042027a88fd11f04b541de83b907908523b3239dd449269e1ceaa25c5b1083151267608eb708423ae2950c37725414c1692e82e88cb715fc98246578cb6195c3b3484b8b16101a41cc84b1071511e32986510ecd4b56106877725aa0f8aa22c2010742022c0d154438dde0e2a542c39d2265298e542839314c51df63be821107c620b445594158d265052a20c5830b911a6e34e869b0ad550fe106833724f63b9aa1ed27b02a150ee2ef8d8ca8731e1c8f8869b0cda1b62a1bc6930d8150d60f8845ea86720b48c5541f8596030c312941f228150c61d88d7ca547081c95151c7a38e2f02a17c77f0e5d50b610a91430e5a070aa15c021088d50a60e180870779509e1d592caa84b16b43b354239ca21722a10c233056d507e5ed82b6a83b09740b1405780ae105aa0dc20d2265506609b8162a1834304867842f1df54af6119855f0aae4af28ebc20d23ae032aa0bc60f10fd50562db86c0a47f157c91f5413821e0712a04c6e103a133b62a78ceca80310549fbc41b00ae1fc25f4cb7117d22dea963d2c707c51f4610083a101161f429f9c5db0c014fc633d86d8a577147c39b48018eae1d2c31f45c186a246f22ddc6890e6d07562e085bb232907461c782670ef6183c0e682a503a2075495d41cd90021ffc40e882906da073490553ef8b7a170c8ca53eb8456012c9f4cd1904711e762bf879ca40316049004a9b8bda2a6a54ec6ef15394f761039400a7b31dcc9f553518dda4d42822c6a520894d6619d9358a7071bb49c153318d564cc2956c3af2559113e295844ea27b0fec89e53d78d120c329eac295203532163ba853896bf00d45af464d8c9a321259cd3ad16713db67b68295051e407a7b6cf6d05123d425d2cba5175611a45d653ada7aa4eb2597cb97165e2c42619d05118663e9a9eac297051a0a4c7a553ada2423d3c1448f6aa2430a549d648ad915a44842318c70a78f40e47c4828720e505560aa91c707b54c6e98d828505223db29dbc2232345226644c8bc0a76340cc7c1828720d94eb6147829720394ea606b8f12988b311414782951d5d2a667d3819720291fce3f98a989133226459d53a3a7ae4e629cece8908423a3a9c4c42f084643ea2a1c2090a854db62678414a66729ac5cf531ba03e0a2c7a84e81850a3a0295fc22107661922918c28b1d5d489e89b91e4a0a715f4829521b861a0c7418552018af215cc82851f98aea15ec2c090eea3cf0ecc450466b8c8a19aa8d2c6430cd51eae02587aaa30f27d4843c46f13f1382630e919127d935e67fc842d1d510c961928ecd08563b5a192c431064932ae6558eff08563bda655c431193710b48624c459d020a2473f4ac586722b12619c287210d1fd674887f51d85029622980a497af410483d8285218d2d7e036828726352cde01c8e9e966315ec11f4a9b8af2468254cca9b168126f676482891d6526de83482892059207e5988bd6890b0cf45744131970e2a9a048cb5f058e0aec1618091090a0d643408b3704be136c3a787570cfa1cbc2808731075a0e3426b860b2306207c09888ada242322240fc5010c16460c54c8c3d02ce021c40f8d791b661f2c3bd87ff136d04c63a7867d0eba1d5c39883ad0e5e14041c69183153230f49f78a1b0662144c2809183099e12841848237059a3674098920d105232045d58bd310364afa40fc0b9019e207a33acb5108ca2d22242c2bb058e19d49d4848506ae4fcc4de88ac953730cc1ca8b9c937b0aec16386752752121410d93bd06ae2a6c09c93f127ae4f648a98dbc915b086c0688a1b115919d604887570e9e19d404889bd188a086c05c881f2349311616382bb27de12124dec7570e9e0eb49db4485890a07c405a80b91379304619d8c10955f2e1c90d8aae953b0eb41c449bd812238244de8a9c98574e2426f4a9d8eae1d3c3ae8689261e1cba548ca91153930a6133923097af4f949ee4bbb9f120a5481c4b399f1641d4143903a965f0e441cd8b8c95332d3c59a8a9916212c663bb940907c52c061ca8c3094d729ac58c838f16712a4619e8a909593004c01080a295330e3c8c1448581221d5c3a784850ceb1a243974485959226f416382bb05860244280848501a2085433a860b0eba0e341d69183153220a43ff9121136f2f5c6228c9b1776099c3664485937a0b1c1618b5f090a182a33ac7570e9e4eda242c9bd058e0aec1618091166214043ab874f0eba137c344849d091e1cc41c69183153220b4455848504be09849988b2f257112163ab874f0d121cc426f86210c3a1d742c7879f136e15ac33a82f1090a098a564c2c705760244564868927ae454c9ec939d277a38246de4ac98d12033c048939d0e9e1d5c3978731075a207a54ccb3115321ddc8994a1f960230ac19e8ac8903f144c40f49bd81224e8a40fc7650c3a18848c8933908b6028c9378011103d) (ReplayFast.packedGroup 6 0x316c65386bb0b6e226235dc4030cc61d140e9873f0c561aea351c4570d46149c2948525194a1e2465446a3899a115c20185270a4a1b3c65846538b9213b231bc4030cee18dc2668bf68c6f100c33b852517f5115622c84550fe111f6351845e88af298c51985250a4e32044278457090611f222bc84f146618dc0f584572526332231bc43d109e28cc2018525144218dc32989f507fa100c2b5858d8b1a16142764637909e148c24184fb03d207b431b87670986117a1a5c34b1af929a6285856b087a13f2427c84f146728cc531c49f080528ce266853f043e22d490184030cc61d1429381d303b61cfc2948a331502316c57b84d700c6298c6544a338a7e087c0ef88b52406100c331874503a6076c39f85291466312c572806309ae31f4531c33d229528ce45a84030cc61d140e981db0e7e14a45348a3309ae124c541914525d60cf45318a869a13149c2948c5b067a2bda5fbc52917ed340e19f91bc99eb060c37c838690d316242c2863e902f10b42138e0289db21a42768e188d770f8c40b86ba999302e40fb81f10a461d9c66483fb0822100c29289f50a1616242c2863f1be1332626584f308b1331619a83ec98bf2bfc62f4cc38676452a543d14b08624b62510c6210822117a27fc3fd0b1235ca0bec17d004d11560f5845509fd214619d914c907350ac2b5479f88b2116c3ae86a383e2132a330c45908b61d5c940447d89ee13e43ab928688ef060c91d4403998a11dc29585290a4a11f43308403192a327c24185132699100e66484d1099e100c23b8cc50cc211f429293350f3e1fc422c81eb07f613e4351851314411e7e3308cc5266a11f423b85250eae13dc2898c8c8cc3331423b8cf50a56149c2948525194a326426884cf15f232c43cf87f10c3632bc2398cc3150e0b0c62e447d998a11dc67a84030a56149c2928cc908fa326426884cf15f232c4603879f08b612f4330479f8a4a149c2958c9901722a1c2398063107232ba330c5250a4e28342958c99141e1cfc22d87f109861d5c30e8d9d0f3e198461382cd2686451c9ac447d999236442018477198a3324292847d08b20fec4fa86a288fb100c23b8cc90dfa33d423e85270a461d3c3ab87650c36133c241942309ee392c72c849d10a238649d384351ce133262948525198a31e2378c7830de133162668cc50a1a149c2948c76998b1334293852918ee11dc66292891b2533162668d608de3143c9fe93508d4711643f884bd082207ac27f850b8de21bd42b544f18c361fc223bcd6d099a33d4351847709e2386223bccf50d4611dc2488e5888ef14ac292847719ea1a8c7328c6f0a4e320421e89f5198a35b41fe840308fa148c2858d091ce11a8e6b6847708061d0c293852519021a8c66484d109222ba49758063187a29d416382c305762eac6448c4f03a22f4a351c40307fa35b429289f50a5631bc2938c81087a1a8c23b8cf51b0a134426784b115d2322c07b8d030676306c3cf8bfa9b0b14942938c81090635b6292852918f233d423b88b519d31d140e9873f0a52312c26b84d918fa33a45724d618a5614a46354d038e8a074c0ed873f1c5533a619e92c699871d140e9873f067a1b0440b8bc0997b02e422f484f8a52149463c447788ee149c294852518f2143463b4849a73617242d2845e9077020c223483990720b1419e8c5c90731d140e981db0e7e453a31bc75d08a6132a23bcd85099a11da278ccf509db10b468144779b2211f42018d970c6e13c427783fd0a56148c29284a109a2133c28a84ed10a2213c4298849107620e43148cc31ac232f44fa84770d4633a26b0c63708fa13b442888531b99330e23e84ed10a2214c41d84a119ea330c31b483999ea100c23e91871072330e8b08d6c907317249cd86a3198513b628a84cf09a212846c8847d0c6e15f427884ef09da33d42018e591ac200ec70688390b924e6c661c5a51c2520e67068cc30a4620e4674c0c719d13836261841f1c5933a630d8e1319d21d9a41cc6290a5614948b5883908ed33a63c784c508aa491a31bc47d09da13bc266849d1c1a21444278849198233d470c851309a2365c1fe84030a4614944fa8ce91c3e17fc31b86a38b461a8c2b54ce98a4a2ba42958e230c5211dc0318ce89c4714948d34e13a86a4c3a6cbcd85087a36462958525099a31ba6c2c5270a4a13346404869885621a26b9c5dd0ad5359e31987669a13180c303861b0f021bb43b386a3268d33d62158403086233a4664c40722a633240278cf4880711f420185870b16359c73884311a11359e6b3858709223964285849d1cc9359e2188d7319ea12746b34cf5892233d26b3c85110ae1fa42858d85094a359a6c2c03910c935ce24e84911b2e142c6c84d558f0e18fa69fc455279933f601f920699af01ec01f809e999f01ec04f4403880611f2435c64505a5100e201886b085a10ac681486b88063864434c43119d1214632185270a5211ea285c5270a52190c285885108f5142e29385251c45100e201850b1c1a36142b68ce9005e349c32185270a52213423d450b8b06100c70f8d850ada149c29284951aaa00e4247823f1c261f9c380886b0a15100e2168d730a4e149466b803d080633d424a8ccf22c220ec434848f1c4633f2201c5270a52190c69f84029c471c042854d738b06342269fd1b108f5343e03a807b0fe1)) (q (ReplayFast.packedGroup 6 0x36c16a412b9b0600d411c9215079e0f4c1688b7f07aa2d9c3048dd9000a360c1e887df0fc61fac89d888b0256001c0b580db01ae038c6a9824f1b922f6c990827d1c0e38742e5857b0872485c21d85f30d9a0e4c36f81cc849f382c1e783d305a22dfc4b083d516ce18246ec80051b06330409683c506ca0da4150829f04de37cc17e83031bce38842bf824f062e167c70084bd170612e4430885d0fa60f64440412b9b0600d490a83d305a2258409542d18c1237640028d83198204b41e283d5059e0c446f382d11be60bf417f8d53077a388401c921510da1f7c320866707ea255c7038d891b920d5c1ac836706d20a8414f8907130a08243bb92528ccf360c095c12b02591906096822d07aa0f3c4b68b6b048a1e52168c00505a20b3c6c183d107aa0f3c1b28dc917b64c84992827d1c0e387469285cb07ea15ec8b68035242e1f7c3f483931a822daa304c0051b0604b411683d107a60f541e780f30496382c01a83f7092e354c17982f71c720bec6f38df30c821584710827d0afe08e46e487df0fca223c3048667267e2daa333c3930672199a304c3d3079e2dfc1c88393161a199c08691551545125e1e983d101e6382c1fb8d83025a092c01a921501b204ae9f58ce6800b360c096822d07a20f4c1ea80050256354c1de8039242a1a8c5b48967048a08e43ef879501ae03646ec80f31c1504ae00283d10d762dc400283d10d760f3c5c5812b066e0ce455284db172504ae002812d07aa0f4435d8b69048a125c90a822d1b0600d44b382390fbe1e5409583cf171603dc6f3835706b22a945c982090eee50f224bc3d1000a1aec0968d830eb61d4c692824b1bb20c446f3826118ca339c01786091be637745b88e0b0602125c7108e110e661c145ca460987a20f3c30446bb825a0f441e7866f0d4637cc692824b037237641dc831105fa379a002c3d107a62df4351824b077a00146ec46a39b06021c14a931926423872002c00507a60f445be866f1be6360c35183031c4238f48c746a387a60f445ec400587a60f445be866f1be61a8c0028dd88d47034c1e883d301e60b9c17b8e0b01b2354a002cd83000a0f441e980d71aa62f641818e210afe2f1c435466f9b060a4c1428e1d26423722329c57b265245b231bcb81172e0ce45d7460985fa4c7a2fbcd2519fa0ef2295c3d7155d12de2e985f6881f103c6cc406d845e01b43ca44998f6203f2207c499081e14b42998ba48933126431b8e150ec61d44205863f093218dc35a8e14893333fc69984991cda15fc2958e47081e00d411e87e70f6612dc6e7860910ee39aa2c6c0c90f5914ae24c8e6d0afe34cc03783f50b1a00d4207822b047a194c3ef8e150f2a14ac6b480470b0e460224cc4990b1b14c4299804b009a2a5a24ccd330cde391c25b8dcf00da194c70a84991caa0fdc2c6466f9a660fd403786531c2a1636337852b0b1919be01a840f04561e6c3d79170881f103c31b8e148ca714c4299842f084603ec0ed8e328b1b12bc6b4440f8946103c6e78289050e39ac69985310a6616346dd91ed1c66109c67f458d9b9e14bc5e68e470bae0fd4736858d0afe08ac67f802f047e1f7c3ee85910cdd18de2168cfe881f39b425b8e470c6e194c2078d33052a01bc73585df007214ac2c6857f0456349c25b8e4707ea20243ca86a3116e36ec0258cfe8d470d8c1b782d71bbd103e73686530a5618dc25b8e4707ea16342bf80790d46377c35d8809081e0b5c2c8866f06c633dc6dd46bb807215fc69346a380f200e425b8e4707ea16342bf822b06de0a0413d85cb0ab20a9c6dd8cd30cdf14c4299859f082a38ca329c6370ca619bc07d85df0b062aca33fc57f267a4692329c6371ad239ac14a86528cdf35a42da80470ca734cc03c803f260d18de3ac87511bf21ccc14882931a6639ac2ef863701f610ac2058e148c6f160c31c86008a57036406b852a8b1b1914321852b9bbe184c72a45118c861202276d29f0479115e284820522fd11560bc82190a220712201c67f0cde15aa18cc3d50c461d9a0edc5a50829074e0e984cd063235820c0c50f228905f60c0817c83a7074c22a85290a4a14ac18c8c950806115c25e84c3093e133c276852b0a4e149464c8a07140a148c2d2850b0b9213ec0f691c283a7149418c852b0a5232542688525063214ac2948c950806198c3a281d303b61cfc578858d193a128c6d08817198630822c6c525063214ac29484cf1929115e251840288ab163420143198806115c32983190c6e1d3c3a5874d0a52149463c89f513ee124c22a847d17f610f4208868b0ad5194e22b87910f1a1e2429484cd19d231f42db8c7a8633115c35183190ca61e4426684d91a11194e292852708ae1a8c18c8529194a1abc3a7874d08061344251849315f211f419e8411180e3174345878f0ca50c6642786a308ae149c292870b063232cc3c2878118ba1aec65743198e161a8c44c88b31066229c409884f08ae1d2c29381d303b614943a18c5d06320f7a3a1c4570a4e14943c78caf0bde2eda385c6a3113222bc44a884f08ae100c33187470e86149c0ed873f0a4a1c2ca088cae8e171e043c78cb30e16317244cc4030cc61d1439f86bc8e171d2c45388a91026227c3858319871a0e7c1c98c0716b6310c89193a5059a0c64613484f8d46115c3a3852703a614a43c68791099a) (ReplayFast.packedGroup 6 0x11841e4850912062544493893f127a082c1e681290d2610d21e4c3fb0eae0ff40f584610eaa0ffc0f484cb03be05943a586db0cc6115c1e4859523d60e7c439890312a224fc455833d1add0f261c6876f07da0cfc50785670aaa158c2ae8925130e25cc9d542498cc609243b785350a4a0fec1fe83ff0a122794481895108ee4a4427b820b126205940f481eb0eaa1b6c3ab83c908c2132c49e893f02521a4c21a8927057e4e3419e880c886b18546bd42498ede008c2b183fd07fe092415f859504fe03e41d087391726240c2f684770416251429c86df12f503e61fc83fd07fe115c36d86e10dbe1b7427b89cd142a251448d83a50b3603e486190cb219a10d4240424987fa0ffc108839d23d645fc43888790db61b7c44f883309ee203c48d420f81c6198c24f8a87089e03dc3b783fb07fa25c412491eb0a721654107820b11b20b249f6866684932a1c3b7887110f2227c41982490416203c2ca8a6302ee1c242f78b8d0e1a0e5c16289d4901f0e749c68b7114290926543891b0dbe1c341cb839d122616540bb8a6281c7127c0718a870236203c1248a870ede198c011856313b2140c50a891b0416282c19e82bf0b2a26541d88a6302ee2734133827f1f8d282e1fd83ff1c624ecc50591af136927667f683b123061652407ca870ede198c0118563101e0e5c1ce82bf0b2a09fc5318177139a244c36f850304163f2c29c828d12f74ffc438480f950e0922227c50313e509261fc897b0a062eda071c6630a6a0ffc253844f071a0be417f89d911da402c7e980e308ae1b7c407824888af115c8bf820b120527663b783fb07fa0ffc94884f703d21d5436d84cb065e115c49f892d1206254409486930676082c9c0444f8ede14d41fd83fd07fe27647f48fe71a9e3fac7f6850913ca240c94884f7041605940f481eb0eaa1b6c3ab84cb08c224fc227893c93b3198c29a89d911da24ec1fc8ff707422e525dbcff7172b1e8c7da49d98ede0fec1fe83ff08ee4a4427b81df03d21d543a584cb13b20e641c9890312a224fc2ca812904161a4c1f68335270127663b789d9122624c44e586930252082c1cf9381198a16525c9c3a1072e24c2384c709171b1b8436f89cc97170f1c1e682bf132d2df65038aaf132d0d4e08a835306090686101816903412dc636f87710e192dbe0f7876696d71a841964b6982ee0e0a5b3c22b006a01bc92a4b65a65a228a5adc22b0af61744971823c8d1b135c3464b1d805e2c362bd93268c9f0b64196832b0eaa193a2cfc60f0c1a264c55789ee80a3167c0284b058db22be63aa873088d711ac4aa89ee91ef1404284850311ed25ce4b980b112b128661618594941f0f2c1e6898a93bf144c5074595803a005401280230b2925561fd83fd152d23b64f28a1912a90afe47682bf13bd2bde0ef83ec91ef237454388f69447085c1da864891db0ae44764a199432288a578c92d235e24fa50cc50514312ace7428e811cfd283e1fe83ff269927964f285070a12283a4f2c9490a062512476c2bd11d9278608d84b091db23b455789e108da2792557c62507f60ff40618460954707a40f081c48e732a8c39c904e95470a141499084952f186c22c4a8782f24a42541c0c3227d114622888d101de4512540c173020e0712531c217076207120abc157061928f610992cc946716243014a058d9e1e4a4c2c7210e2e1d9a4b6c4bd0961259e38c864a92c31dfc9f8495d89e612c24abc5d90bb61d9a48cc12706764b5a483d3d3272522fe1cd8a3c916f2f8455f833717dd15be8fc9201208215bc81f48af8cda19e42b548a984fe09ec453c5e7070d226632282d69103062c06a80fe90d73d640cc8fb6909f1aac9bc421d843a506240bc6f70715204e2d8825d22c6096a2f4c5e509de111a042c0850bd209fa3e5c55b0aa617223d4c1270f524d623d8c61b0826117a3d7c27b017a51523d6c33724d51e6e29892608e8f497417747458aa617fa3a1c57f26a91cfe111807b08ba1d9431093388e1708540e246bb982a2c12351c3cb024e1f4a337cae90ccf22fc571464f83d20e1a320c77102d2141c6d946098de64e5a1a5c78b069517de0bc93830a2e071466b81c68be709ec03e93c8854315ec150459593be277401345739232245c013452b97fe0cf455d44fd841249ea25cc0e30c9d08ee2ba823a892f177422344398b7e17142b543d9a68a07ea1e2c5650aae181a1b4cf5b050a3dd21b2c55f0aae172218bc2971e990b5616a8bb107262e3216ac39d071e3102098c52b02610b462b99052854300d414a936684df15942ab85fe849f153c20d42458ab215442e441cd846a50820b5c3d302764cec350832e82573db483d9041050e3e52002cd83000a05ac09581cd242a00d41278d53048a125c6ec4245825a0f4c122424f9b06073401a921502d604ac002812d07a20f4c94b8dd9048b093c5b7822d059e09144ae93e8849f0f545b241cd82d604ac00283d1079e349412583bd264a37646e48365263e37ca0b5c0051b061d6c3a981e503da0f4c1ea866f0d4637cc69283bd03724c9435d8dc90512099c70e8b1d0bee165470884fd0a7e2f242828bca825700146c18cc1025a0f141e983d5079e18246ec82d116ce2dfc0958d25077a4c9407b8dc906ca0d9c14f8df3060606e47108b0d0afe1914101823b033e1f7c3e588090f4e))) (q (q (ReplayFast.packedGroup 6 0x19740554529a86e342c97645258d8e1b3c3b3446b846e08d437c838a88af080c10088ea889f1424387444d90ce0f6a21ac5830bfd0ffe1ff8ef7085243121ffc42308423bfa1fdc209238e36920b7c9bd1de9005600a83ff07f605bc47d88f912aa118c47943ff802a0fec4fd846b13ed0fee239801507f611bc47c43fd8f0e171c36c43fb87f60ff4232846f27da281a1fcc77f15a50fbe62287f487931d5c39942c9885e41f200ac4d700290afe3508330854702a43ea944484930e9c6be423184fe0e22107c69506721af2102c7550e6503e63b980f8831708245e0414b898e1ab200ec519116900564fe83fb003a0ff41ff879f002a4fe200ec01d13e1005600e8015099a052c914895511ea119c501401d803a062c26c89f68317062c23888f08317007426c816f87f60ff49f693f881c7147c258401d803a038a0b6c7832405008e3ba8a28803b005400e89df13e50076102899f0316005401187c7105a00741078a190eee151200ec16d003a1ddc19e83e2803b04a429482bf0b2a0ecc2e0801c8047081400a899f0d1204a40c5852907f20ffc118816d02de0afc2ca83b3003a14648de84b1066a501200ec3b302da159c2aa80230ac615744a48b8b11f2265c0b4801d0fae20141a88649058a09fc4be81df143a2a748dc826713a105be34483f907fe0cf40b74231840a00544cf868902520fe41ff820f143205be6d280f702de12c2107c335067a4afc2ca42058a6a12cc26f418b802a267c28f83f907fe1a244f0416f8a3227da0b6c1ff040e237206ac3a716d1005600a899e81571d2c17583471af9009612d8262802b005426c801513ee009405580d5155e0af415d8a7c81ab0d5c08a80d5058e05b41ce918308e223da0b6c47111c103561eb82cb04364754a0c80d508de260206ac76f073a0f848c1882d0a02140c4559291142a284c36189b4815727dc2ca82c508e20b0c23788fa804b27dc1fd83fd08c611c40128a08802b03544fb80150156052e71b83f907f636f2097c3ab251d03e62db8850815702ac47892f1127502ae4aa846713dd00969f688fe802b280406a801513ed007605580a916f900562668025003a008c00a89fd0ae627c44b8876b03fe14a4094869309d60afc2ca8993079a17041d289c50dc2059c9728435103a27bc44289550b3e27ea06ac0e314020354284876f040a14e4437881b07fa0ffc07c812f057e264c4f98477138a4b944b8412fa6de0cf44fe40f98a121dbc102853910f220cc07c8e7b0b2903e60b485090ede081429c8871113e1f3407c83a10ef2511416282c311f503e61eb82bf0a121b7c3b7816902da052c284876f040a14e443a852507ae0afc47080f9025d05b62b385550ac615744bf414b840a14e443c852512b20f3405488cf0d4604a44b1412f8592260207cc959079a183c30a888281c7009400e8023002a15ca06ac025003a008c00a857313fa082c500876f01c614d429283f907f60ff41ff80d50f8a1f1c42c88730a721404258811b089e279423b929109ee198449881e90eaa24f497b84cb089a4bb449f40d59402038c1fd83ff01aa46bc29a84de81ab035419d8915058a0b0c4dd847511cd0356105876f07f20ffc07c84b10a0214e443988ab01aa24644d740f981ee046c0a8812712590356105876f0a4a0fbc1fc83ff102a035407c89af024e1a549ac934325be054435e823101ae15c42cc804b01ee00b48af84b10f7614043f588090fba14e46e9816d10de184497b40f98c8e199435e40d5902a082c1fc83fb07fe03540a88127125a046c7fa84231ffd0356105876f0a4a0fbc1fc83ff01ee00b425885010a7221bc43c814b01aa03fc3dd8809025e03e40b8816f02da235c030879482db1a549ac88990d7904be1f783fd07fe11dc28a893111a624b40b6812f25bd052e4318501005a0ff41ff91a901f211dc28a8931089e24b497b86c126b21a8c96f82a30b26035c024824d01fe1f043f740f987f20fec1ff89b5268610a421790de81c7280433180e3041e127c12480f9057e052c49283fd07fe0e7c9b7850908ae0cf436d86df09ee246a0a5c3fd07fe25441cf850908ae1b6c36f84f7142903e6071820f093e09243b786630a6a0ff41ff83c909ee23b407c859527ca47ac439887110f222ac44f88330296254450a839f16e1052e0a58903089e0cf435e414b873e30245b8833d123503e61ff83fd09ee09243b786630a4a03e41c6859b0e9a1e3c0a5891f1236240c485891d0dbe28a41cc83cd0c1e21bc43f86930d2a1b74487414b8f1e0e341ff83fd09ee1dbc29285670aaa158c2ae820b0a7221bc3338399031625fc105853910e622ac3c7874d029635bc35f86bd0d2a1b742db89ba8dbb0fec1ff91af067e29744e5414b8e9a0cd419d814b0dba263452e898a8dbb1d341e688cf014e02c489289c714ba26c2333c951124e25144a6844f079a1b7ca0b459b84922494124866301f20e34011856307320d441f6827f12d2077c1c443c98a6a0f2494888ed1212198c36d8457071a1d5c3a585670aaa158c2ae8925073e062c2ca897f0ede198c105853910e622ac30a86bd0b36053c67c46158d261a544b1459b841614e443988ab07f60ff435e833502960fb446781e308c225ca227c3fb07fe1a4c34a8af087931d5c36d87550ede14941fd83fd07fe05940f481eb0996) (ReplayFast.packedGroup 6 0x2b44cd444f858a08a21efc00b046e08d406a91e307be1dd428e89ce87bf115c11b823501aa478c474822907be113c4d44457801608dc11a80d523c60cd419e8a231381113e11b823501aa478c119884f13921e04005899b0ace270496a86630b3d0f7e11b823501aa478c474820704520cec16289c107c620b40a8899a845308dc11a80d523c6270c06a800b04523a6400580d50452085c2fb8a23039a0f3447189a5134202a4307852702e21b9c1ae835b068e2ffc486864913310a8e06a82370cfa0d64183410d8676054443940ad801608dc08686e0801724dc00588ef12de035456482a3046e08d48f185570aca02b44e086a30c8e2ce2151c3d70586002c11b823501aa478c0e680210026237c474809b0545002e00580210026031c1ef83d7237a113c04d845706a2256a22bc2a30399113e00583df237a08dc11a80d523c60d444cd43df846e08d406a91e313860f7c4b780c70042004c04d8201039a02a411a808b275a4aba1f8c78324ad0f7e0638237046a03548f189c1039a0084009809b12d60a8e13382a2867327040b38932801725bc00581cd04ce0b3e11b823501aa478c4e142478c8a196a005c00b12dd08a60e6829d0595002e11b823501aa478c00589cf0452270412382c708de274a114c237046a03548f182c311d211d416289d28017002c19c8ac9015b08d41ca82c70aae15943018b3880170ce411b823501aa478c4a3800b071e1f544998351257d002e1148235039a0b1c4a5823320ae183c46a82c312663b2c95881d1009620a437286e300161ffc05682a4845308dc06a89290d120c1a005c235203a08dc832823320ae08a413090731d9616642ba802f0fb221ec00587ed059e4a9219cc0210026026c1238937054708dc1198235072a415c8328f6b011623ac3f788e5062217fc47142478026008404d8237046a03548f186a31ed624dc04588ee81ab07344b780d504ce0f7c11a83c5167241d4123934e81ab03544e1424792de091c2f781d7858e27e206ac3df048e25bc11b823508d60e0c0eb817701aa0a8c4d9892b0406141c320912106350a8e2278237046a0e143a5838302ee11ac12383390a02480c22b850905450ce611b8235070605dc1f88087089e0354123877102ca0e1436d846b07be36cc19c82c70d790ce63b892490e1e084410488c3128e240441984dd07ba0ce44a743f187e2113e4b780d5048e1dc411b82350706077c1c2874b0db605dc23583df0042004c04d8749275a20ac44f870f0a0214fc22784579286140c4a3444f8e1e113c151c5071419035611b8235070605940bb81d708d60f7c123896f01aa07341e680210466004c4f189ab1266149c283866711d6026c22b808b05463d8418a8f788ccf0fc411b8235070605dc56443f187be25bc2ab8565046a0fc459c43df848e25bc06a8237046a0e741d0866716d224ca123c96f01aa08dc11a89e9048e0e3c1cd89db16d2254a123c0d513d2091c19a89a706820d5c1ac89bf1242289c104877707be09a60a8882c848f269c11b81cd12de1f341338269060e1a0c11b8307060a276c24d81d7137e03544f481cd045208cc5138339095e422c8159059213a4264123858110211f3606a89e9046e08cc11a905720ca419c18889bf06ce477c513833d12411d263b8941b1cf6236a370c35706090d9e11b8233069e2daa1aac1790a2a48421a9c2132825075e11b8233046a0e141c1875526b5035616181cd046e155c2b282350fde0d4c0eb82c513720d5406a89a90c02257c2f7839704ce41d21aac35303ae1fbc162892b0aae00842b282350026180404d895f07422ce20ebc1d7046e0d5418384a706090d560eb82c5134a46f447184751345075e1a981cd079a0d6c1a8835d06aa183c3b688e317fe24340548695040e1f343eb899b0dc21fd40eb8749118a201440c91b906ce4d623fac1cd0c1e02a410387d713364a144ad47d7839a0f3411b823508d60e141c187d713411f361a987cd12520e844ad47cd846e08d406a87cc86ab0b144d2435391fa1fbc4df82c5144a0d541a989a68fdf08dc1198347065a0cac3a686dd83c20fb21aac921040e0d5451381cd01521fbc4ed86dd13111fbe3b981cd0c1e0f3411b823508d60e141c18a170faf1b6c0b2852724a51b764908355144e0cec1038773039a099c8dc880302a2269a1aac355134d1a369a783c50d190d4e11b835286ab08dc1aa86dc8fab256c4cd839512511f364ad899b072e269a3ddc38f11bd1e7e344944c8e1b0d041954709a8860ee236ec683060d1b3e11b82351cb51af635e894b144a190450846bd8ef61af44a98a1702d236ca35ec5ef124619044bc46a38d46248c1c889648d470e3c1cd892e8d1b08d41f7466792d627a41cb89c08ccb07c415b46618ad2155c34641cd93220aec4c888ef039a119c4f641cd818618940e64649840e1dcc9294647858e180a30fc5570aca180a30ac6ed0e651846261841a8bff08dc2ab8565046a0d4418382c52056419c34482890c02428a2cfc11b0615166e08a830888d7060c2354595846e08d41d691e28b27187c15b4573843246da2b3c33f2861158e3aa874d074a2bdc1c341518d2a049c3e38815115605449ac86bd01ee4b821b6c1710dce0db414c87fd104115769618c8a8aab12f40c74545870e0e0c29cc5e7157102ae0bb80d50712)) (q (ReplayFast.packedGroup 6 0x140e2818cee8a2300d432d4503883e109c67544e78876002428844e58a6214cc0ed444b8afe19aa1b6c02f0cfd0dae3f48d8a83f30cdc60d41ef8a562faa0e8ca7b0a0629ca023c0470a5a14cc0cfc2c71bf9064e1628b3e808f064c0e88187008e0454461404783a2061c42286a3032603dc28087590ea214b429781f9175632046448ae902d218340ff836b189e3ac41cd883117f61f3c344819f0e5e07bc023436b83a2061c42285010eb2218a0fcc1d1030e1a620e8c19303a2046c44241ef8b6a17b456541d18a5a14bc351870d169d064e28081e703de14bc1b681c30d461c3428081ef03ce0db40e1884506d61a8c3b181f90a5a14c42978533175632046448b4f0c1a066c0c981991a4613942f685f10dba34ac27184e71a5e184c246801f17f60ecc0c48c4f128230f40e88acb17a6112c15b8243159913961b5850103de079c1b681c30a5a2d3c0cc86a31912183442287590ea21cbc69d867b19161dcc272862b01f51396298852d18f214040f781e70386211433d8c8b0d26198c65d852f1902148c2da84930d72139469748458a5a14bc411c807191a32042838b4e900f233c5aa850316990dae28081ef03ce0db40e186a30a5e1c341b68d1506d614b45d588070b06180c2ef8d47050e350a403c8451ae11a6629788d486db1a642978533233a021c280876303f214b429881e703de201c41191cd115e469c6468bab18de320472785070dbe2d3c0e2838d17f6298c0978c4f187a07441b68bd304ca0adc2258b08915f14b429785010d32201c41191cd0a5e14cc457850311a522be29988ae919f14142848c868243048460048238eb21d44249872e900f1a642978533233a14043ac87510a5a233c72788070e5e1a244118bfa91ab1c343514823919e14bc299919d0eb21a643a885011c9e201c39786891045233e34c88cf0a5a14bc29984e319063204469c46918d9233e28087590ea214b42998e5d100e1cbc462c68910f5218e43188c38a5a14bc21b48078a5a14bc29991a7239a201c2f788af88d231d2403cba90a062ec234cc5010eb21d4430286990e66201c1db88858a5a14cc43dcbfb10472ff42348bf4900f1a64280852f0d4602843ac86050ea21ccc2f68533010e14b43868bab19122fec16182bb075a4f6c5e987f918791c362348b510a0a320a36ec5610aa6180a34cc6050a5e140429881e703de16243948603038a15642b088b1277a12348d5850103ce07bc0e2852f0a66467434c86dd1ab637d4717819b1b6d1b7628081e703de071422586a38a5a14bc2998c6d18de14145a4469983de14040f381c50a5a14cc6af8df703361a365ac8b4e8bf300348a845958c86191470786131bb5158e277895c878b1a649bb433f867e158c52e832f0e961b7219cc63b1acd0c567d58287211107760da85f8820b02f4060810482432fe45fd402191de267400583c5076e24dc4b783c50b2a270c045868d00160f141d98595076e0084009809b0242208c0e680a9071a0f3411b823504ce059c9578f4b1ece3474403857b0f9e1ee40ee819f1176036c0a493108243208c0e680a9079a08dc11982350d460ce449989c10116099c4038d1d1ece3d7c0ee831502421c344d54823841a08044994807839a099c005838d100e208c3a0c2a50e824912351c00b12b61a8c4b5468d8dfa0f1611a934f078a25bc2ab8013080e04ac216868c90f3106c6de4873851e4152405c3e505950c4e25b880b062521c60f681e5285121be02d8e048fa3141c3e848638f0a479a28bc2170f0a0ed40bc8e790a2e498a42cc0c1004d214604b80990d8520e628a817906a520868a0944a903b15fc5b28f048c8f01ec020809f0b16177432340018002001c07e405f8abe169c2d2805f004d206603b93c490271d743a786d88f4b15ac3d285c8902308ac9f4480f8b52509200ac015115d10e600a843888070054201480d802a20e2402c01514d1142e00a850a82fb00540be4803802a46623fec01524d91fd600a93ee83ab00540ea47ef802a50e234dc0150d351fb600a923c8fb30054a2847d7802a489a3d0c0150f410b6e00a82da8fab00546ce47cd802a386a3ddc01525dd1ec600a92e8820b00540824775802a46223a4c01515811d0e00a91f08dcf00548f046e5802a46b2371c01523291b8600a91388d87005489b413d802a04f2013c015004d15ae00a856a8d7b1c042a046a387662622333cde31d81192611b8233068a2daa0aac20902a91906319863b0bff07b45b745f780ba204a2cfc7732829159e376940e859f0aac16745279ce6002a26ec0c10f610d2601a874285a31604168421d8692087222bc079254102ee00a829d039a02ea227ce0919790f7e1eb8a90859f178c8b442a38eee1b0a06ac33b1dcd02b60e6899b04ce256a005c0ad00160b1c47740ad839a0b3c4b78267046a02b4063934f1ed60324765400b8016035428e9186815b08dc11a80d523c625bc056838f138502b64ee82c3015908a64fa846913d905c605c87f0815b0f7c22b844f071e08a42938171041a073405483cd046e08cc4ad80ad054624144c18777067a0f8c41881dd024e04a44af884f12e908a61ef844f071e03541148781001625e48f4868912b5113e22789dc88af113c1ef87bb11d50f7e11b823501aa478c1ef89d70546266a1efc237046a03548f183df1222) (q (ReplayFast.packedGroup 6 0x2b5a471c8e31ab127a60f887f084d7049c13592de93cb176c37d49e3810247d24f0c2091469277e1b782e90ac236324edc4d10d5a25fe3af897e93b33acc216902c93af07940f98162937b0f0c4de83be9377160c4dd49d58b06180a360c7730d81274e77290950846424a2c0c57d0b022a6c82a49d186de072c22185ea939f160ca208ced0e461c643b34819807e20624e6c00f080d272e16c83be939301e497c9314938f0bc417e80f4938b1bcc37b8438928f251c77a49c187a2140c4c2c52d130926d63aa89b4937f42bc77a84232169255e4ab85f2937b0bc41c549bb90c618024dcd1f30db21a8412d40ed81da1232401c09710050dde2f38376936b17ac4bd49b381e612c24d8c6f925b526be43186fa897f12fc26f49ab8ec6028a4b1c01712c526a626184de934f06ac3b18885001a027a1bbc37704f926962a787589347011c20d49a1842a070a4cfc75506e60cca4cdc5330eb11c9638d87249333372c0f1938f0ab21d624cbc97b0a0526263aa8373065d1a1e4c4939d085e1a1a4cac047082d264e1b7916293231484247847691b30a740e681ab013223621a2c6a1068a0fe24c6c77f0ea1047e458811e93170d0c91b49899f1e3e4c2148e86930f176c4c2c6f30ad5260e3cd86a70ad526062848b24897f12fc258490d921a31a24a5cc13129631824bfc6570961201e403883492fb3d1473e842f1e7d1c96392850291c7238c19d8c0e92f71aa4352856a92f33ccc76b82891d8125d614089738ac20bba4b8c5e50a0525ae17f83c292d31e2429f4015802a12746bf49658d5a140a4b1c01f0289257e39683c292bb07ec1ec814501da12c24adc4c709bd2566281838b0d721ab21bac375010225024abc37503f52556263814492a71c64391850292a31df41b0894f8d961b5c281494d929a3be420f8ef6929b109c21690be91b30f5436188d892970cec56e494987422b824a3c42d215d02ee0f181f10176058a4a2ce831efa108c7bf494381224e9a49fcee9085a4262264c05b099124f643186010122241a49dcec9085a41a2499d33109bd24c65a18395186924be0db8219125b25b426f4421a4b6463478684211e310b2683b892d05923b3a496c42108463b5a495c6070dd215aa485c92b12163bfa495c90b084e4322485c42508623be20aec15902ba07ea1ffc3ff121642fa494c8630fde181a493c4bf0d59247e48f875507f1249603c854504f5243660b833b15c122fe45f890c91fb23f47c44907920e1802491c243025a1ae419388630ad52486290850b24f9247e33e891d8efe1cc248dc4cf031d24660f5891583c60712489c7550e961b62488c9111d6e10c481f4911885610b4760490f836e06b40fd48bf873a22fa486ca39074229b2485d0c9085e3be233bc677061924260c784bd2181241e34d8530920b1c743af49038082027a480c02d162923fe2628416863b0c7461b48fd8d6e3e3247dc763013d23e6299825a91db033c06681fa91d723b447548f787864cac18448f581261f9a0bec17d09f5118e2378462812700cc3e087b3012523ce07581448d77305456f86ba91e3315c19b8c2491df0afc19885a30b91118e2318c2291db4ed42338bb291d74e4452448e78afe2ee235ed1770d7921f614a85d10ca5214ea068a5890871ae4175457788ca118c65b454d91ce15347cc828720fd153614482951edd139e03780fa893315dc2e883f509c6190c43e854d1086214c273408f8066126404748e981b23c4a473cf53208e0a3c81048e5851240ba264c4c924ed238e19b833d183d238638693bc91bf1ec406848dd83c6490246dc3d3026e07ea088ce5f0709040e10a86988177040c08880ba91b3086c05b81fa91af0d0c52f433f85b20e9419f48d5854e021202cc05900aa07ea469c1eb2336449c30e845e919f1bbc1d487329187201c420486f810207ea16dc34105b5110e22284430bca13ea023c04710dd203e023880e8f4b011c3d24339808e0ce2292c0470a4922be0239304910b011c4834863808e255a422c04714791fbe023898487b3011c1ec45f5808e17d23bec04725f517ce02385f28e8f011c3a34319808e0c620b5c04702d51dd60238db08ecf011ca114763808e4f4a32bc0470cad1d7e02394468eb3011c88f4751808e513a386c0471b811b960238e508d8b011c8e140af808e02ba35cc04724b91a8e023913c8d33011c966460d808e1dd2076c04701d91656023925e8a67011c8e84531808e1b92297c0470d8914b6023918481cb011c0724503808e1d9a0fdc04703f513963c085c70cfa0fe43aa869d0fde1cc2207d14124f107d62ef827d010a483a0f3c33d0ef903ee8b6803525f9011e023840f093e011c207849d008e103c250852f01f60cd40fa87510a5a14c40f3875f02c6137c36c84e50a0514be29980fb066a011c20781f50ea214b429881e70ebe00bc29784a1093a123c0b184df0d5e1b64272860d0afe4c0c2ca8643084638ba299ccd9008e103c24e86a281f7011c207849d0a661a6407d46a3885a361a34cc42b086233aa299c26103ea079c671853301ee058c023840f093e011c20787510a5a14c43af84df093a1b646f484e5084637b2299c5331a9919ae00f82808c270034945460d9a2238942118e408a67011c250840e8a5f011c24f840e8a57005c95944b7851212da291c3110971) (ReplayFast.packedGroup 6 0x128424f830c8973358c25c8fdc936f26dc8574397941e33ac548438f871e2b841cb8ace97f32fe41864d478ce61a142b54d43860e38d418647ed80ba1fb235ec57b0d7a08f26a0c5d1163934ee9fb81da9a67179c37d4d2f816e2d92544d44b151134ae53582ea9a4f146439b44c989921182692c5a51345348e17b88b89a431b942b54d1d8372028268ac97b06612a269988415151216b41984ad58c4a2b5234fc69f0835344619684c906552b5606182b6871f0e741c78ad48d5b140c40786ac9a1725ec19648739eba21cc8144ceb851a0a4c80d4a2595d617bc5774a0f944a40ca18bc31719d6283c8194d09a5ba31425e7c3e907ce0ddc5e793bb225a140c1948956941b29ac177431799d6283418b47d18bde1db43e84cff8372047a67cc07919ef0aac9e54cf58faa05c2677ca6b05d933ae7bd902b052a428a3c5c2210f160fb2674cdfd010a1fc2673c7d508b103b629080ed096132d65e083e327b232d2671c42b1ad533662158d3499a710ac6fd4cc998d631cc5718543189133161488fa697772eec86c4cc39f2640fc14a90ee998312849014cbba1da1e8c8264cb7817e1cca659c57f22310da69d6836899632fac592839f180132be18f837103f532a66538f9103363cfa653c19d032e3fda652d309228132763c48cda993306d40d581fa992b509c1774c5b87a629ac94c49b58eba26d2618c54f23f529ae0758c30926329ac498933295830b1c62d8604934305e428a89a081df03bc0758ac105d1321e4b8844698fb1dfc36c49718bc225c252dc49d088e124427d4a598faa32f24d6c9ad17f9295e52d945714ae11a452c44038806204a63cc33d17fd31be298895300152fce1d0839b17e531b65188aeb18cb11d45744c6197fa295423a8bfa9897312c0424c5d8efe1cca4cbc3d3132d316e04887ee98af0dec98082ee98974b0407349cb861a272c1844aa182ee2a82622c757012226f2621d30919ea35d2620c70322f10fe61fc8cec98731f5422f4c358b121c7443186028e8b15843a244e586b213925e3d3b916e92c8659093ae933317745e348d9812e2362159c2b31331250e1638942896f15ec25b420f8eee083a613c6f3184d30b632a8d5691af04dc46b48cf8f0a233a59cc65d16712e862fe85fb058e00842b54533848614ca5b3c3f516cd1ea61e587a881570e9c0554653852a194a4bbc97707152e6e1c88ba096272c4c5cd47eda7421fb250fd0ab2162108c778494b943e252a5efcbed157a0cdc5ef4b0396060cdc61641f983f22ba2618c0ef03f5309e170838490ab002c3d8417f803e05fc42a4c258f0e1b62611c6850dcd307e26189c0982f26cc1854c158ac2179c4fd85029827082c56b4aa181020a0a3cdcaa117fd1d0e2fe87810e861b8c3cd4c09884e429a603caab177a0cf45ce49f38f02090c096823313e5260e4c18502954b2a945534bb7976e2dda5dacbb517392fe618483ad05dd2fde04b8099004d2fd626f8495235d2f9e5478aa697c32eac5cb8bb126de2c424d7c179135d040e1e1810307752c6e16c85aa87232c6c1cf8bc4834b0e440d24bd98eae1cd2552cab107262a925dad387177d2c4e589839f17692f2e0838117004d2f262128f1a951f2ac41cf8a8e935f07b42ff8177135d2f1e2c58607080e1bb4007849687bb1ddc1ee4bb9894a128c90d4bb796e62dec9b78b0a8e131c241e14bb3884e40f25d4d0af0f4640ca5cac97b0b652e4e5f38b928a6704b42994b93a45e1b9a5c6c5590ac21ab42964b8b8ab246425bec1ab11d92dc640789a296b70fd45ad44498c7e446c2244a09842a014c5044b6f9dee42640a78fe48a5714ac20c4b658446034225ac4b309692d661438eca969b3d5c145902296530a441428f7096472c8c1ce8b2895bb4c8456e4b49872a2c8a5a3c38f07362cd256fc09701322b7a5a1c2d907052cf66558911050a0c92564cac902b92ce61bf80ef05dd2cce84d8ee908524282590c38f07362c8258ac56317992c261c4817b10860e1257bd0711f0e0a1c81b4af18df2472256fc3d30dc2009c0fd80ef06652b766c08d21050e371a569c05313412b361758e6693170f0c1df82d913152b2640c80528d4f1a9c2d94ac187a207ea557c67b285d28a65148ec295371d4c3b2863e94e729cc218842d215928a65148ed89523419c815828921452a1e3a6935694e73bac2158ef287170efc1e182d9071529b614482951ee529a65348eaf051a3ad2534c28905263b2a531c2f91a910da659c836905160a448134a5f88623ae251ec425084e3b0251cca3921f210c478c4a39884a109c7994a35884e3e5a514c2851e01289e1e183bf05e226c2512d06d050a428a50eced9084e41fa50cceb905123b3a50bc41f025527e62f3827c93eb27d44fc8b33072e2d1a50acbfb10822faa509c5e70a0528467418eb3052a3bd2507c2911f05283614982951ef5282e14a90ae928b251414a921c941312740e14a079eb20a3c8124a039f3a4124143908091ff011c47f81fa9403105420b854f1b7127f69d889fd051e4f524fecf4d05123da24e6c27d04f615444e649fb8b461ab24fcc38f073a2cf24fbc2d518620e5c62a49f587360e841ca8c3893e709644f649f18ebe1ae418549ef8cba0c1a4f6c5fb0bfa1b8c4cb49e78e32176c3034967848604b412d896711f1238e6ae88e313ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab43f786ef182d02c605480b1148d123624684b095b34c6c81a4a93823604bc60b43198d520c62534ca69077d219e4338a92958b2b1456c4b298a1229ea548c53304b507460e88a7480ff01fc61c49ed87a627b2470c8e10bf123c659488f08c43020462b44e7852a139a272c00b09c906ce31081b2950b145454845e38ee22a12159c1eb05650ad62f182b483af075c01049d186e227424edc74d13b500562ad8014927b0b1c49e495987a22562497c213125d054619d815095bf085456f4c158bc630526e9c5a526d927b63c089ec924708dc4914b1b875a2c6a4b2c74527e61e4c4b24c1199ee0df23fbd24b119e1fda486d06f050e3e12332c13107bf24341ef42dd85ba25ec19887490cc92d360648b5e96530cf46084af796522d3457b4dcf965e06740cd8f3c97e748c475a48fd91fa3dea5dbc09503e24b12585cb7b161614245bb4b23976e2fcc5914dcd84ba2b541654ccb801e332a6e5c17527f5372667b85029b8f04640848026886b177421a448d838a05cc0bc848c97e72fcc5db4b2f9faa427c0cc8f7a96032c045974ca58bbe16ac925437d86fa140a49fcca515a91fbe3908717127e1fba6e2c78328052f961218262969309441654b2196422f945a48b728c2b1e0c28786149b83022c5ba42b5856a4e3a6ddc2b10595353641d8d4d092d36e61a6941896532ca457b4db78a3e18126d9c0c91d8933a63a68ce89b632a741774987930e0e223d0c97b0f41368612f93309b3b09641984d9997de0cf455f4d9794d60b9a6b9c45908b61d3c6b94c4d989a2cfa6c9c1f70eca1fc26c8c7f108b6188420d4d8990b21f543f84d879b7e070a6a9c7830dc6500a168cd5305a2410c2b8903e9b0b0c841b985029b070f4417346598b5a19626c0c57519a126566d689949afb011c2694d63805e0192654cd63085610b479a497d92fa32a26bdc4cd252935ce0f1853e9ae31f344cb4d6f8e261c743b3491588be234c48a4d6d8fe229f26b4c8d10961359e018803b1d29358e787843121e109a613483e29107183c4414d618e0a19fa42cc0bd10b1015602a845e9abf117c05e849687931d3c1e442058e9a0812353c1971f6d06ce20886a6835306cc0d481fa9abb1b8c3994d41a52e44c432e92ca86ff07ec1bf8cee995347646a08ca9085e40446adc1971f4135663a593fc9aa70b442bf857521e125f60cd819d12f9350677e90c3085e434a699c17909f133ae37788ae99d31d543ae8761130520ee2ee883a81df03bc1754c63901e15aa5dad0371f6206647a74bb3821e473a442c1af11f506de0db81ad110919ae953938921ca10a4878437d8bce0df43358746968f49fc5ae4b01968e2c0459f4af183062bc25a0c86f08e222fc5a0486f90de2ed25aec4f11bf92d065d88b11175649d45cb409d813a098a534c521091e11da437c86f18c60e845a0486f873a0e6c5ae42738dc61cc2082c97b2459027604e84d9020904e61398d06820b04141638226820b0b1c04e86350c7229a45d98139004237f408287f119d624ca03ec07d10dd2ece16380a1013a043c163809d0c6a29a409cc16323aa23744eb81391a4a117c6fe40bb81760ada534c2c7044e0b1c04e8213057a078c31c80a1126618d41638ce8883f107c5d98eb6883f107c2168eb892af4e3c4ab494981d21dd223bc9b1010a11da4a2c94514d22a4a4a2c39b129124fe26186ac813b027413144d389a6105a04ec63901391fd600b80c1092e1fc2139c57919bd02762e3809c83b71fd48bd409d858a34cc04e92210f1a18a431a82bd03b613340f7893f0a7e078c139493f8a320f0c658893e83b70af431a82c51a6616f42e1809d24421e3431484cd1a8214fc0f081e304e6238c195833105b21d546a9894503b61ebc4998ba716222e5c5548baf09d62ec26a9c68922f525161df89f7129909ce4a38273010a27f45d38b971552150c5d742738fe209cc0ed89449a8313343c682c70042127c2508519141e0c244e583bf05c227ec4e04d33813a0b1c91080a08d3f079498b42c988420b24144873a8d3b1a7434f4c1f839612c204ec09d04c52ea6558928d17452cae5cb8337170107e60fc8c4e960742ec85e870521712a7e5818c62945328a45554a69873a2a7a516c37d1a6528a65ce8337170927be5348a28813b171c04e483f93de350a2bcc5d316190dae267897f252909ce5168273205a350485442738af200c48b58273107e0dac8184a2d9dd63a0c87a8eee94274c945098d8c87bf0f7c5958a9306762d124eccd0f1bf9256e03f8446926704ac21683ee813b027416382c5126628b4238894a813b098c16386350c7a18e404e82bd0b8616f426f895b13fa089a4adc2c7004202146fe8459183e1eba113cbab08e2291204ec6350c7a18e415e85c30b7a354c16282c7044e256c16380210c52355c4758ba913b2343c2e585d3013a15ac6e291cb12fd355e0b7842d136d256e26f82c700424c9498a8079010a27044ad84c312ae11649e7809e9aa718e46a983970c522ea44ec85d3127527665d490e113b1354e2de85c3057a18f431a82c700424c5404289c109be130c6a7c4591bf924361d0839b1219353603f81fa9a932414389880f174133ae15e808497db128439b4485989e12146454abd97fe2fb419e8abc93ef27dc8be4ae1a662238a567c9f717d12a462448e3a941f) (ReplayFast.packedGroup 6 0x11760209153249e153c93788ec82ab033c06692030e9e0554273845d010a166c92781ab001a289c8c885592369166e06780cd004a23b402384c512b9139e47f924f001a25d20aac04122a6493c2a784cd13450136026816d012232f46d4404d85760d441a0830b058e166c0298ad3009a22b465e93ed18963112026cad300a6286c6de838d066a088c9db8b65240602cc3a589bd010a255c91a8551080e13342488ad3223a36f41638605018e28e433b866709ce01346268c63052a4b4451a81548b3736f4163830b0082101c2cd924f0aa222b465e93ed0eae01ec52d459ba4061d3c65e82c70c0a01044e48c630b3628e2516c1c918ba2bdc37684369403007c16f894093af133450047318f0602fc398426993ae150c104877704d22e0a512cc930bde323a509c025058e28924ebcb9f08ca2e6224cc22b0b2e12624d4d395173d261e827911722163cbc60c90969303025c401813d185d25d6266841692cb253c4d448a78d7228b4281426d84da2e8a117c22f09312156391860490a3468c91f88de835306f442a81a8908b1d3c3ab87308faf0294281477da71e229c2f947598af6485a118cd9723ba19742b082308e13203c20d441d909e4b9c20e46c38016163c13946bf88c2056604181590bfd19de2188425190a38a2211d0f31e6e108c87e46718b6e1afa31bcbab172e2c0441a4621957224942b080ee8b3b0b1c12282bb15710e062ff83811425166e2ce86670512166a2cec425086228622cdced7084e41f22c0c581234113d665891e316410ef6826828921050d0e33886810fa9086e005898683e71c241c1417b852e3ad20adc243025a50648ea875882b313d4223411580161b8c62e411399622ddc585918316e503d60408a6b06f625d2076cce90995009626d802503e6025c04c810f058e03b495e87d681db009408781f3019a03d404383bd02b632644228357012e0aec13d826109b203d41638b3d16f211bc5bb4025804a0f4c10d8137069a479408989ab03e50096012811502b203b400591d513ae237426c84d104360b1c33b830d10a20d0a0acc357004b07cc04380f5004a05360a68004804b0094089821b03e605644d5402581ea07cc04383bd09b61344076821b02f623748ea8851277a021c1de82c705860aec4a680251a561514580417b843603d40f980ed09a213640ad835b010e0ef43b18335058e098406682bb11da32ac591817b164e11bc3f9417b9b7a0cd4377817b0b3630b41c28a4124f230ca2cdc17b0b36072c31084b1167a140460b459b8dde0e1493c88ac826b30044c08bfa81db0b0c0f980cd01da04541dc83d1159104ce0998ee308563b72099c431085a4242076c2c30efa03b46f184db09b2479409989d709a20b1c4b286050dba2fe2076c77d09b6479409a8de309b247544eb88dd0436134416392bd10a20aec01280ed06871a2c61c88ac81db0b1c3be84db23ca04d446e81f31bc6136410d89d723aa134442882bb004a4af409980f5028e166c0768bf906860bbc57886f90f2601ec47c86c304c600a43b3856d018e107c11f87e70f8216744658c090c6e358c78682891d99358e2138d6300023fca604cc091dd5378e3be81f3043623748f291d5026a136c1dc83d1058e0aec0128d2b0e122ae42ac82450eb2098a5c5d2b30e1108a611481d68efb07cc0668b8b03e601e403b808701ea0d5c1ad870904961df25c5c4d106b60d5c1dc83d109b207cc3be83b90306028c163800d115a113c6c88b8b0835377e87784311e1925962c4868912c9376e4e583c29bb30b0c1e140ed97f203b25b1c18f056e2b549f0499580a6465c4ca4acd857602124d2c703084125ce09588db80ca10bc1f741f389b237620b1c10f02c6127453f40f59bbe086c07a8163026e07cc0f482bb0d6a454c4d2826282c712940b148d980ca0fbc214854c804b156c2a985c900492146692872f831e098a1c8c391073a0e6c5b1434386de25cc9bf40f59bb6043c10d8ddf01ea08dc428849d22a6154c06688450e5e07140f6817319de0d0c177472f85e206ac46d82e881eb376c6ef810f0946086c0a3849d09b2056c24886b50816454c2a885530aae03d40e2883906161cdc0bb81211b1a292c39c8b7481eb026410d81ab11b203d455c87b11932236c1f287530eb61cbc1ab8acc9bbf376c0878a0889cf139c7d046f5a5d62f6c14086f509ed139e826911309ce440a610c4651841376e16384d909a237640668e57115a4ef46c84dd9843636c616391a3115936a616388ac9b0718143cc8d5c9867156420a4a6d852e3d62503c6050dba4d246d8404d99661f9c0268f331d523b8c9d48e8e80cb30cc5368a06809b1f042ce8065009a00048014a6d94da30ca659c23f166232ca642c04f1d11318e9b28bac98a707ec5358620981f035c78b4a4ba06e42347f68da921a525969d38ced12c928fe30291a710de4352011cb510046320a388c2891eed076651f8a4b0d2a1c4451540cb83b2032a5dfca67108229d25c7c28920dd2dfe5bf884117091c46524871114952c5e58b8bbf07322e3a5cac5fd0bf62e544f64a47948e1c64396897f0d59291e3448a4683eb07d4513476f866a28520a8c151105904364208c5515ae314c3b7820b10823214607810d15ad210e6c18842910b028401f888498af218c6314c1796e621045bb4a4793e2)) (q (ReplayFast.packedGroup 6 0x8c0d583af16fa4c5403b80ef042a36f419280ad0d46038a077c77f0a3a0b1c205845d0ace113c4564077804a0d844ce86e0809b005410a80230586097415d80cd00ee04441a780ef009a08a40bb9315030508a610a80cd01de01340c2c6210a8a060e6558b3d17d103be6cb80ef02ee1bcc3108388809b013449281772629013610a8111193a0b1c3028183035a05e4090804d0c99060e24e870a825f093c20341118016033404b8099042a00941b086e1121e1a640888d69042a213c19986a50919044608884ef19dd0446012884f06661d3490184de80ef0aec1618015004606fc03b834f025e307c0d580cd02220ddc9cf8950825f033410a812f022213bc077412f957215448a94111877606ac40b8111136246443a5875702e23b84052c2c710f501de1dd80cd0206025c04c802506c21b842af85650aae15a4293846b101a1d2c3ab81711dc208a200ac023014a005409782c3069e0aec06780cd0efe0b1c458807701de210c36e884480ef0094067818311621b0c03b81850dde478c95a891c830b0614376851318b91b0e06780cd0c420dc627a8caa8307010405189ab099e258a097c0a500460094161825d019a033c1b086c3063e23b4361802506c20c7c3b19273066a028c020812f0306055621b8a14825f29ac0c288d10a2612c200ac0a500461da4161834f0efe0ee406680cf025e0dc453580ef11da210c2b08237004a0b1c9de86dd11e600542628dbc825f0ee49de812f00820ee4377877f099e05523b4c0a500460094161825d019a033c1dc8361195e1b0e0128361109e18de93984de825f493c09744e780f249e2097c0a300f2510a052c2c30046029409788b10c6e0d3c36b82eb05ce210c37982bb273e139c8ab463780460294097802506c20c7c06789ab09cf01040a8412f80460294097834704ba03344278cb11956395c9de82c71b2226b2097c0a5004604bc1618151996232aa097c023008200949de88b1014601dc161836111da133c0a240a59bb2008e163834100460bc40528151042a147c540812f0e6e1b74177415186820d6401180a50122139c0a89273058e1b7402986c30ed21fbc31b4769804a2142361c58b080e0044503415185e20aec12e8351004a349c40f87370a0202441a8835906820cd401282c709be22b4305849d02e206cc42080850d860da43b4815116fd139e052809100460bc41a082c70fae139a0a8c025058e2e745de8aab02a232d2273c2f10682139c012873706b2137c24e82bb019a033c1788341058e14a42628c53167a19323ebc7d711621b7405f82ef05764ad41c48405107605c46d447d7a4e60292398c49d1955139e1118731019a29aa1c8c46f1261070610a81c084d30e4463483a11689029601182f106a20d641a082bb04ba09a405282150382033411b821514d62fdc273805b121e1a6444c44ef8aa6454a273c099042a00944c084de814b008c17882bb06820d641a8825d04d2029447f8053046e0d6416383510f26181419a802509be22b425e84c30366230c2c784e70a42248427787d691870b1c3058605093a230c97589cd06d2193247fca1b06b223fa461c823118628fa47fc2c7004a36f4615875d0c6f32f445640a580460aec1a0835906a2097413480cd019e14a4163879305e2009426f84bd0986131447689ab18a62ce4020880f0a0612c4052850113220d4419a8b3d0c6d14a61638dbd1cae4fb4456426985e2088c13485290383014c0e0452985e209a41118237019a29ac5fb8529008e06b40bb889985de154c8a98a928a5308dc1118a6b17ee30bc28d8aa284d30bc419a852904d21c6e9db8b65016a25d2134c90b16ca02cc9db8223058e181411b8dbd1472226413d82df11be127424884cd04d20a4c33a871b0cee21aa134c025058e2f9c1348b9a91330b1c30293b7004a0da45f38b9b099a09a2294c0cd11320bc447f8409277a0cd401282c712ea1cfc051927900822cf45f389a917361dcc2db8529099a2c4a47fd3bd044600946de804113561334479489985e2242c44c873f014601046554899a77a25d2428c4e71b7920d644c8132859f0ddc1678502900f0fbc21880648e4b10c4784471b8e3610c42128f148e3743dc2138f2c877b0ef42188bc8877b43ec2138f34809b01342188ebf24563b52026c3bd2225008e011830b004a013404887250e3614646d4896519790de62b09190809b0134011850105760c2c1c6835106b20d0419a82c706f2201c5348215259e4adc5d293db106a323461e8bd328123222403c045044614ec40393b7058e18144b98c62900f014c50d823506ee255c16788df0ab215842818927138d0de601281bf277a22c41df8a690a7613340a288ed06f205563848dbc809b1274011c15502da013401284e7100e014c0aa830b0576008a326cbab08de2eb2011c3ad004a0edc1a8816d103e0e341ac8335058e12448a2860b07b620c441488751036008c41a885080471934428846f0045214661e8c8117a648cc5d54807804a0c2c0aa816d009a1174273459b80b605120aac04d061600940aa859b008a139c0298a1b0446265442884bd138d166e185835102aa2b4c1df804d071a166c163860506a20d6419a802509be124425992eb1046182c40391a7130e444a2cdd3b713ad0556185804d08ba0aec1a88341004a0554273c3591259) (ReplayFast.packedGroup 6 0x17ec2fe878108160d2c28e84df13061c4c58a892f124311846fe485390a6119c2388c02879f07ac0f181c287830ee41e083cf12a521ee16380211a8e21ea3f9c40b069625fa2ffc50b0bfe121a1ecd16312464cc202bc18f15aa015c5b1434b869602821c8c3910fe50d2e250834b07b2147493f860487b300fc04f84a10372129c1ec83c913b10f661a5803f013e01ec48a888503e22d74302434b807e027c03d84a1122a22140f88b471242129c0dc803f122a22140f8919f0bf212840d7810f0236069c1ec834b1be2135c29f89270e9e2d5a1a5c34b116a137a495d37b031e0cb2493d2bb03de23cc1cb8bb08f0b171c36a85bf1aba1e12492c13f06550e3e1c78aa4924313346f8491d894214fa48ac4a5029b021c0a6490f97ca04b2348c753058e1a440f2853f0eca07dc66b87f1033d24162f3932291ff4c3473748f39606429484f87012145041612c81048d4716243518d6e8f0b160c67687850b9118c63b2874f0eba18c44dd48e58636320222cc459056a116a468c2a704c51e1636a86c913750fb63c283ec8abb0094163866f27b60cf42ae43ed84420fb2461c1ff04062a9a257c305095e0c1a457c74d11530bdc196489992c601f2444c58910a214920dbc5f9036e02822f8cd5f0be121ee42887330c0d21462ed892a9083161497f481f805a19fa40bc2cb07ca098a3fbc7f705951f863508c7c8bef16c402e85f7083516e68e5872d24e1151e8b686530fc2151c2dc480d8f0218fa139c00b0efe16fc2e282728fdf24548c941738e9a2be202fc1eb02e6017a3ebd06b11ca42d23d8c6ef20c11da66c381c88ec7299c2398c508e87130c5b8472f84aa0ada387c25305951c3616582ad04c5071e0108749059506a60e3817503510b8e3ae8765079230d417146c3951246ba254c03509522b1a264c1f109911a960f989b11075179e13085e68d471e042c287130bf618c44828d208c43072c975929a8bcf097c04e43458dd21bac21c8344825304a4951459b8bba28ca2b4d1970099047608e85028acb40b45058f7c8a9b4a846e445299e763d1c1448f3889df285c2a642118422313c1048ae88423084460944d3804a0b1c62f4463804a0b1c33793db066e118c01282c70cde0cdc6108afe89574dcc555446b8d12159a22ec33717b910763b8870e85c71d3c5ec42cfa6161cba127c45908be07c46a642318a060c8445741bd898a166a02acc3700aa096a0c2ccb70615054606a929d26b1047e0d98742822b3c940278e8c82172acc5f9829116b103be07c8b8881cb133420a40ad898a137a026c04506b20054163804d01de02b402982bb04c249c43cc80e50216085495b81c727461c5c4a7410b804a184c2678878815b0054022804d01de0b1c05681bb0c0a0f240b6877f23d22f340b888ac81df0d3c1ac82c3004a0b1c67f8053057649c436e87230e5a477490180ef042a36c2077cccb17150396255858b022901361308045069e0d6400a82c701ca085408f82bb009a2474077851d0e6e4ab437581bb1b960a0c95b810a809b039415d811f009a01141a78359058600540a8821501a202cc02986d70d96061460888a8830b35041c1818282a3005407281a7012e085415d811f009a01141a78359058603341188184823f005407281b9009a06f410a82bb256e286c02282c70dae1b2c90182cf12e62e92085c3691749039602283590586005402680e517da0542072c3c307721bbc250942e815b00941ac811e809b129400a404584c2011408582c7015a1812022c0e5002a014c50d8045042a1c3406880b3009a06a60058dc6809b0394022821501a202cc0298a1b0e1a042c01282c306c2005412e81bd009a3f0419982371b8d013650d82c304ba00941b0821501a202cc1dd899f0a4e371a022c01509420054072810b0586011439b8cb1094a32aa022c4a1004a0b0c34b927307721bbc12e8a1b058e0114691804c823b179c13f410b802a039417e8a1b00a604d40d482fd05760bcc9388ca50216129459e410b82160bf4005811d0f622d94114c2c70c9906a607280150352042c17e800b023a1ec45b282bb05e60da46218053058e12942c788ad00161ebc3048d888353039400a84a102160bf4005811d0f622d941a883350e6e2f8209ac215038e041c08b81a881cb0394114800b002a00fc012811f1032025c01282c3026a23b2072c261002a046c00a8341004a033c06680e5103223b49de8145049e1314294424f802a20641a08223019a23b4072811b004a4ef426681448453005401281b905fa047a00ac261002904d637083608223210430541038b0e101a077c77f108a33ac48e402396a211bc5a7401580460054056d273058e01de5fd846f17f90136403864c808b3f04a178888802b00541618023008a013416181c1066a04d450a404d838232c465581c119624edc4eb890a808b005412e82c30046011450d8103009a01dc50d810303c636c203bc0b9016a134c6de40458776286c0128361133e149c08180b9016a078c026804511be0b8c20e8dbc809b28241e140158046009400a804d0586097403b80ad06c21dfc8f480ef022206b40b983c906d5044628f870a81df0b1c28f8737040a0f243cc858b18dd02b600580cd012e026410a82c70dc223b4487869902e61cdc10286dd278501de06682bb0586005402680970132))) (q (q (ReplayFast.packedGroup 6 0x4d7c05b8025089a0b943f08085240a07bc0aa444d886e4c8402642e58bbe275209ec4370bbe08d439687170e4204f41e9924b194a0b94026844d0b0635c2226c0b7004a1cb41f692b50bbe4e3c21b813d04fe02045b2924b26be005c390851304c62fec4dc815517fe11bc6cc444b99d21a6c26f413d8e5a00942ef932104fe329400f813d1132088c990872d086e009436e84a109be0bac56086cb061904f699085df04fe007c3968ca5086e1b7425084cf05d6011418640b78bbe085430280b7256a2a84925942d075e12845f140b78c0a147c22580b7004a1814990851d042a177c09e871913c607ec0a184df05562632225c605016e009499082150bbe36dc09e89e3075e07ec4a08899098e0aac4a9413d816e0094302851d042a10dc2ef823525a650ec03c80990dde1a6409e8c5d09bd10de2c4934887fb4dd48de43c1893a22d2189c31315b210ac14543718d7611bc4a5431386264c6c142829108563dca189d3c708562432145cf59204a0a2c9e3424b8bb2189a121c577194211bc64f41838b16302a0bfcea908563a7a0b1c3bb0305026e014809b223904a61098162823f047c0948ffa823f090c08f8587080e0034756817f084e37c445690050172169420d84cf1091091e24388048487047c2c38407001a090c80285a52369090e2138eac83e7138c189418595f6211a0bfc17f0bce405c756842f1ff505fe0f98f49030a3f3c0bf90190c520af404290090ba2194c7dd41f3830a3f3c1638041233d06160bf90190ba63ab43148fbb05122c720bfc639023d058614a87a2825310b4756411fa02e10c4756410d817e0cd428082c5021a146c50a410d80aa18e44af8cb10e61038e84890f1226a3fe205fc49d06b20d441a0863906ae015415e86330c9602fc2868dbd099a106c3fa8414817f0b1c19a8501017e14546fe915b144e038a05fc5010bda0b1c6fe915b01c60e3405f40e3967a04345d540bf84222efc2388c8d11ca313a02ac055093a17f402a8407001e0af495982c50c660044006918101c61e0431c811f04c6090c4f9812d11f2259c61b8713017e07240c284f51215047e2fe8055080e003c15e92b3058a18cc008800d01c617ec31c82c700420974094811f02c227b45ca86910286105a0b0c5fd080e003c959811f0c6600348c085fb058e00840bf841703e61a6c0b041f383e60f044a981c883e71d840f681e503860f020bfc4d1099e0d820b0cdfd09b20d8208fc6330bfa101c008800f0f02091c42181f302c2047c3ad817e83e749a40f986a5250d058619a85fd2302058433d84d704961c6437681c9145a10dc60b424b858e00842fe85fb0d36317419c86410d3d05862fe840700220b9c00691810bf61e041b0814709b2092c25181610e660ee40e181eb224e3642125c7190dda072427a84371495091e2fe8407002217ec3c082c7004227b44cb8691133227a2094c25d0bfa0154203800f0c6600448c087810c720b1c344835706820d640c28719025237f426f817f8bfa17ec3c082c7004233a44c181b31b262e842ff8446825317f402a91810d121e042038011068206141d683b70e320e341ac8357066a0af41628633001a038c31c82c70a7e13340fe81df03c607942488709228a117c19c868f015e4efc226882d10521f1c40d8129174e31dc61d8bd118522d2a094c17f02522bb20bfc677259102be53c8a3114ce150c538405582be1cb402a8a0f058a18cc0af872d00aa139428f85190e2e17f42fd87810c720b1c010835709be33a44c180af000a2c04669405582be146438b8781058e05fc15e86330d7e01546fe417f82be147c38b872d0e4e17f42fd87810c720b1c01082bd0c660b144cb82d102fe492c1b88231252e210c002824b01a624446558cd119c505fe1e885ab25522c241bd895082bf038c2fe85fb0f0218e4163802107fa0af431982c504ba112c12385b30e320ee44cb83d1015e1a6c1b084d902be05fc2b5415f82be25fa0bfc3d10ab6203c6a78c4b0d4a05fc31084968b6717f42fd878110f636f465585ad015e2c82123c5fd0bf61e042d9887b039244a42ad810f02121a448ee8361194a1abc33d891119522cf470b824702651a462ad82c7004225ec97380af05d916ce2fe85fb0f020b1c0108719075e265c92589111b7a0c942d9800519b20a1c3d145b38e32253c4a9880f06c2043c4ed444b8c72038c1fe86890b660b441ac83410c661e0437e8691099a24446de8ca91c2e08fc52387e505e6223c22581328d2318e41fe85b306b20d5c12e8633058e37f408f84de8b6700144658910823f0b1c010811e878317f42fd8781015e0f042d9887a87fb0b143c085fb0bfa0ff435f8633057a1a4416387f310d602bc02a87190e2620fc5288ab709b211c45fd486b8f021afc31982bd0eaa015604e853300a91fce2fd85fd07fa1afc34882c711c613646fe46bf8c6627cc04e43fd858e008434d867b07f91a4631c8a72897b44547d48199202d1236435904c81c70b1c050851f01c61a44205887081c718cc16380a10f0218e4205892301c6254c0d587190e8636f2071c923058e1e04050851f0fe6102c1a5851d0bf6071448c912701c6352449040e38a3e071448c851d01c6081424684bd0d7e37f2491c40b058e0d2c050851f22ca1e040da89230cf647a41b54923858e028410981e30042) (ReplayFast.packedGroup 6 0x14384477d800a1df207ac00501e91ed600288a68f5b00146c247a5800a315a3c2c0051a990df6002837c8eeb00144a4436b800a0daa3b3c00511f51ab600286ac8ecb00146774761800a34923afc005190d1d6e0028a6a89eb001427a4753800a32623a3c00512e11cc600289528e43001460a4717800a27c2372c00516f91b8e00289a28d8b00144bf46bf800a2572289c0050a251ae600289aa82bb00140ae469f800a273a33bc005133519ae002894e8caf00144834059800a01622fac005125117ce00288e08baf001449e45d1800a23b2023c005008d172e00287a48673001419c4599800a218a2b8c0050be914c600285f28a5f00143a34503800a1dd227ec0050ecd13a6002865689cb00143af44c1800a36b222ec0050dc9116600286c48867001435c441d800a14c21ffc0050a5d0a0e002850283f700140fd407d800a01f414143f583c650720d2c9f5034909b610487ac834b2c440d2826c87e719ac4d283fe87b302f46e343d58eaa26121aec19f11590076161801c8417082c0ff8b4e803b0d441a38bdd06b60d745188aeb003a31921aec35d07aa007495543d586a22ff41a880f914a90f4e002888918490f469ac92e1041d0806100820315ae009453343cd88ba2faa173c25f1b790ad6239846514dd09fe9758bda848f2aac5568475145508b6960808508b1068e74e81a11fe23ec40d18fe5093a128c2488fed023e3fac380836c83ef010466741a183423a720f6c3d9186d06860d084311fdd06860d08fe5034710b474e41a189463a740d084271fcd068600286390b4a51040058583093a1e12026c005009905a634184c0829b001413f40cb80c61f243dc80cb254504e630d84e5152d023e28386df02d2080c418882b0f9e209c44f81a103464864274841d01b217bc047412d95ce2bac54a8a310fa22bba08ec7e911cd013e1e688828053001415a811c800b0014123890e800b00a42518004805300a46868247086239d2014c04f07a600a4123812d1a0200bc0a68e6f11fe07b409c823c83db091c1e883d5052a0a2469a93151ba104e63f1888b07a6091c21991751cc504b60278029025a10c4663814d1a0e00d41e883d50bda18ac14a82a1027235d467841e589fa3692096c04f07a60014205812d0b3208b424e81ed03ee39a467d8e45161e0fd42e887df03ca1f743218e5283ef07b448a83f3000a102c1e883d50862341c678870113d64c5435f41ed800a1d6c0f6807b22a6154452d41e589220012027c247009d053642580048053091c014804f99aa10c46cd402983ca0534002800f048e1d943a9863f005232fc24b4029800a010c0278753048e1d9431f932103ee13c4014404f848e35ac2188ccc80530f4c014812d045a013c17380d7047e1fa42b88599086234346788cdf0c8a0fd42eb87da8ae300140208247025a34d46808e491ba2012c1438b6687a7091c2ba8da685cf091c67084311bc1013e002804100220034123812d07a20f4c52182e705de15c4178855b009e1a7c20c804b0b9639242148e268b97091c5b380d91c5107960a682470bda2a6a0a6c14d03c915c60028043008200a4123812d045a331c69e8d351a2634a468d8d2d0ae21c842eb86430ced0796002804103ca36c46f842478dc6465c123404f800a013c6794247848e10ce24e8004848f1c5c01086e3000a161c1e8876503ee1d4c0f281ed07aa14fc2038df11bfa003c314863908be1fc42d284331aea091c22385cb0e621d8469c8b4d1ba91d8658e86531a891cc60028587080e003c0fb876503ca1d4c29f8dfd0fe200840f6845f0b4a091c22385cb0e620f541e88d751be218e431486e30e2e44741f78b0d1a0d1cc625280048e43035c06c8d1f148634b238bc71719ca367a38bc14d03ee1d946fe87f10dc60f541e88d75000a345c66a8d7710ee1ed4446849d1a2e00146ca88c10946368a371c6b500091afe683828919bd1a964788ac515e50b9617293dd10cd0536002875303ca336a002c14d085a00120a6c14d266e340234fc29115ba37fa0a6c14d232e2412292c5890dce1492348c06905490a361468293050a3f32146cfb9051a3eb2306c60d17ad1a3e1e586950f7919de1fa80732291199e3818efc8cc3434c88a87032225197632e819b03323e2232ecd5b21a519260cd81971f491906218842d1f25189e382901282ff35e4218817e8c1b18341498b8e8c1b407c146903482f739fc0bd8ec2899302142f989f92776132428141a7812e069c37088ec868b0d144c645ff8ad61b8c43187348bbf2e9416388ea886f192421b45d9922a22121bfc75b06fd16ce48a860c88831e0c22044c98eba13222d5c51d0cc1011616380448aef1bdc4e8451389b6276a16ec23705b906be0d7892e89eb0854401426b867609aa1bfc65d06fd13962d28d3a898f25145f344878c36170c31f444d844614344b444418dda294a21bc6a105b509fe03e827e80ff111c03f844085cb07fc1008203145d06263338a3d14bd04f609e90b3084e3bca09ec42508623bb205bc01f140206244a0408187362cca022c2bb0c0a177c09e8081008a11344ea924b086e1bbc62e85df04fe005c99080b6808b020421b85df04fe005c99089d50f32096c022826282ab373c5978f81032e3f7a05bc6ef0e4623e41314081827a05b421b813d2496233c2ef827f0102)) (q (ReplayFast.packedGroup 6 0x171c31c85bd058e008409c831923aa136425181db0252074c17483208253454c0944321877e0c34429431982720af431e8635058a098425285c30b8e18e42de82c70042137c25192210a7e076c0ef81d305d20efc1868ab7072e0bae4798b7a85d30b1c01083d512b1074e39088f70ad6165413e4139858e00a42668dfc8053170c8a9849d057a18f431a82c504be098425285c30c7216f416380210206128c007801103b6074c09c84f1152e4cc426189c1005214bc18c41d38c720b1c010849d094a098412f82c50c6a18f415e84a303b6040c00885c30b8e16f404281d32442072409484df2662076442182e883b30c241d5852e83a70af40428639058e008424e84a504c20b1431a863d0946076c08185bd0b8612442e385b5063210cc2b5843d05d60c344e581d3099a1344411811503b2238c4fe41d9826207640648f8085d70f0c175431986120ba4175c36916e90ba6163802107760f5473342af8072239c3f387c10fbe213433f91590a0e457a11bc1d11c7608c651d8b2914e9074e16380210b7a170c2b585c7171a27ec2e583be83972b8426f41c78afa45aa062c6550e561c7c3948715046e03140e3802524061a140e586ab0bea1f541ae41cb955e137a0e3c1c70e560be43948231077222d41628c60838f0dbc39484a3055e0be438f8715038e136c5ba812b039616142f384fc8397236c5ba41c783960ea406282f90e3e1c5432a823703de19e43a886e7038d072e39484a3055e0be41b78b7513fa09844b940c58e5203140e582f9263a0ea41b78729004a4c4c0e989fd16e9074e17c931d0752009439587290e2a2abc55b41cb8caa0be48b38dbf0e52174415740c58caa0be498e83a9046e1a1406287bb03a5031617480c505f24c741b7865505d600646df801f03961cac22187150e3e08dc3428533075217d42bb82b71a8e117454382ca818b195417c872b05d6007c00c931d0e3e1c5411b81e3018a14fc3dd857714fa351c22e880c85d3195417c82eb0032007c98e83a90e56188489584a30e3e1c5411b86850cf61f542fa82b12582339c54884470ab2144c165836101390ac626186ac855f0abc1d4865505f208c466e82eb05622d241b782cb15aa1c7c38a83190e5608dc6a3859303c614fc52b42b1855e1c7c11b82b10bea14b430c8d46856308c438a871f055e3374543865505f20bac1b782370b0a18d422c87ad064e26d472b809c855f195417c823119ba0bb2118c6550b760edc1d782ed22ca16ec1d782af17b619541db82ed003e0ba43e1872b08a21c7c38a83b50ed2078c78885f504620c9c15b871305950abe2dd8655076e0ebc17682e90032007c38f8715076a0abc19082310a9a0ac424386850e91121e32a823718450ac615885ff1b750abe32a85bb076e0ebc17482ed0276006400f871f076a1c743a987d30bea0cc432882af1b76121c06247d38b760ebc32a83b705da007c174813b0e3a1d4c3d882370d0a26d23d8c2a904f51c762dd83af0f8619541db872b0ed2078c176823705d204ec00f83b50a3a1a14328875d136a09ec15e8d6c8e27128c04e46518caa08dc2fa83310dce1f6a2ddc6850b7517fe30d80c48b7713fc3c0851f0f6217fc2dd931c8bff147c27f87810f621f0c5518655046e49942ff86e71b3a098440645ad8e261c7424d8283067216249cc449b89361ca439384a70391126e2d6849b0eba015428e8bcd02e223122d6c05509ff14746f8449b8ca21d74394800b0e4e4e0c73c84ff0bba16b424d87ef03911f3665e87f283a71b9c165404f83a6013a347c1d30d1d1ea60e9912e8f4f074c94146d983a61ea2351c1d30f4d19b60e987d28c0f074c43f45f58e3e1c5414145db842647540e142458c7209144ea452586b2247a1e8c7990b065104428857086bf42e431590b6836f205445583d082bf29240128aaa828b0b1c010814502be19b4389852482bf05142c487870d8e16643034145881618cc31c8787058e0af495a815f028a10cc0509165036e0d641a78842836f1b6448986a1192a0baa0afc2bd0f0e0b1c12e85f91371051616385f90f2e057c31c85db12260d3c1af82bd058e45946fe84cf24fe05140db415f858e057c0504163922234dc0bf415f8bb61d54319878702c6153c32585f502bd058e16386331a1e027c01f91650c72244c1ac8755057a4ad41628787004221442a985fd135e058c4d885450b720daa2edc63906721b2c13143ffa20e43fc6d7900684df09bc39483ff00161f32137c26f19da176a1ffc6a30e260ffa2edc7cd0b0a51042b585db07fd03860cc88f501c116be1638bcd1c9a02821bfc75506fe0cba27ac0b909ea4ada194c5830b1636f2191c329064602721fcc5af07f120165e38bfc90071a643b247f5900245ea0e2c177074e07123f9d2c10595105e02384168917011c9b0417d804e122c0be46a38e52002c35147dd8af6484c11e474980420b2c3a48b568fb70abc16545338a662a442b587490bd51cbe18b815516210a3e294828f052a3eb2353c8651965188e16586230e5d069e7ac86a72071001600281a68bff00142ff4525800a1492264c00509911f460028a0c8f9f00149b846a3800a1a8a0dbc005036d1f2600289a68e8700143a147bd800a35f23dcc005179d1536002854c802b001400a4135800a04d2127c005049d08c600282308e13) (q (ReplayFast.packedGroup 6 0x12744eb83c109220b2c0c7914100ae09fc49f43a9a8b6275a19dc74f0fe10c8e24e84a30bda0c8c39b833b06420ea433084310cce3cc21dac4cd0782136426b8c7b18a22bac2a18c8e8647454c2a7804106450cee8a9854f00820ed4191c33b06450ed62518321076a12742f6873707521c0438390da8753454c2a780410642127425183a908e611bc53d8c8d004a13341e084d715de31fc62a854319250ed68a9854f00820c8424e85ed094618ac1d487010e0e0cec21891530a9e010425183231e050cee16391530aae153c020833a87530c646488737064749bc92785d10be646d46f84319858e1fd453d846708e231d4a2d8c8c85db0c8424e84a50922128c17691530a9e49bc18c91530aa2010419183a9201a443c01c8701076a17441db8293249e433a1dbc701007227ac43691010fc6449c4458837096e42021dad19f2102174c14487dc8753010431584311e563a9401c86bd05260a2477d8ed3249e17448cf433b8bf245940fb841910b213c2191d10908623c92176c321093a129424884a306460cec7aa8f4100720bb219dc49106420c642518491094a1274190832308623c9401a829509461244252849d06420c8c218862b0d7a3caa191d0491f3a4034884910f01c30a5407043218b0e1694081826f001a133c98543199d7a10c482442ed886218ac7458f251e560a5435e42e389221294152843122264434160d119055e4052152cf291d563cdc1578f2e84d309a45cd426f8052172212cd03b055e4342125c1a30e06189a104c20908ca2c1c6338cb90a8632b2104caf518b2328c2a18c9683cf27142b841dd9e420a2476841c5896a11fa0c9c323152101ae13786730e89000e0e28fd70326000c35a8f3c80073a6c0e28fd708623f842c380c91a9607747f181e71fb63ebc2bd829504be00a48b6858d00063ef421387df0fce3f143d58fd910121ecc0ff85a522e6416c09d85c900d601a408f8dd30daa1e9c2298433024e13a425c8fd083cf07747f18faf00564da20eec1c51fae10c47f08faf0c72161c2138fd9093a1694a2088411ba6047c2bf858d1f8a01146d591410fed07162168e9a8357169409d4105804a00842a78559020906a69a480552695064e74d84311fc104ee0148840806f085c0e2401186de363403c89df0ac21ec41768dbf0eca004409d85d103b900c601b8031007a39fa0aac1550045054e00b840c824b1454258409589fe04940c98095066a097c0d486a11bca0d9c15f8153143506a609283b7066a288c28e81508327025433d877f066a1f8448982630576085433b81ab00a5049604a8335024905465ef846f116d049633d877f024a171436482730b32180a092c67b18fa147c1024095866a288c04a83b703dd02560a88125066a288c28f819305960b8c04a92650936081204acde50129064e010878100aa1cd495d92650dd616ec6a382590659025604a8bb703c207c489485b31545054628f81510f3e0cd451181ee82cb095c49241538dca04ec5fb41518a3e054404c811900a605020a8c125066a0b1c3cc86dd02a21aac28e84de82a30aec2d681510e461c6410a82c727421cc46f2824b0faa1ff426081430e120ca20a8c51f040a3794096c21524ce002c5fb81a90391049619a8a23156e1a24449412382ce099c3a040f98dfa18a43028aa90bde008c56b8e7b10561fec1d080f914620284096808b08ea11b414c8f8b15d22b8c16582650186189451389fd258a135c47140f99552008c56b80f91cf620c443a812323d62ba2091caa90bde008c1008ad7074203e4924831b15ce1dc473d882b113e4bd456886db0dfa18a4302850d04464354907853f057602143c48977144e238c85c40f98bde39ec41788950a12141c5748ae7089a2bb42db8b3b0c1e0aec55a40d580aa2e4c065c029011301544064033858e0b14533402380462d2c1908033167e02245a780cb16a211d40f383b51475032e04483a9169d02260198b3f0112136454a40898642008c2a18b4a80670b0c51d82c508e62d42011c033169e11c401182c7147500ce06a82c714760c8407c8b3f09aa2a5419e877704120f8c41880cb105a1f1c0a9803325460494091893512722c44044916e81ab03e459f832109aa2a5419e877704120f8c41688ab01aa2cb4355893716a211cc3388a3b0cea198c11180b9009a2d9499891631bca1cfc12f875b004e010453940f9899a2d3c23782c516a1035606a8a95004a0c6451d40d586420cec06a8b510d2a16dc36088b31066062c59f80f9058628ea06ac321024e0f2c1638a3b01aa081c0a887c5059a1ffc0c9873d0eee1dac59f8b5505822c7c58880a9054a1a8c132826702ca510c59a4193858e28eca1f8192876b009454a4321876a0c8429a8022876b0c841d4c2c708e228ea0eac1d50ae10c865a984d7169d0c6626a8471169d0bae7608e8f052a0a1c79980451dad0ba600b87ec84f3466c22141db8b2e3c520e9ce911cfe0a4c74241398506142c3af40298052179a094c02f166d00a624e8029057a18f431a82c504be098425285c30b8e18e41638021092204e436181290946076c0e94129a44204a426f41d38042272c1e1885309b214fc0f08d150656074c281801f19ba09ec1b4879b05d5074e42984d90a7e077c92c827927a22c940f78154827300a415e863d0c6a0b1413084a50b86) (ReplayFast.packedGroup 6 0x104163804906ba133426c84d7078202bc2338cc88093010424e849100062a5c30d845f03d601248a284fb0e9600a40c1911a8093000c020861b08be2a5c4ad85590aa21794024857104dd0126251804100062a5c30d845f12b6127400081eb094a078c0e194490be217948bd9309017a07c42248a870f0e1e3c61588dd137a0d5c1b481128083003c0208df0801f01041ae8003197a1d740128001001e286c615400f8002124424e800300820d749f68cbd0eba1d3c3ab800f094615a4409400f8206014c00784fb0ebd010624e8003099a136426b83c10092010490192730e9e32f433a83b5041211945718c73189213ac63540418006010496083c10595012624e84a50002000c2b988d31ae62b4c020c2b5076900d627c8d5909ed00b63a5853e8027025c370875280130fac3c94001800612748a984910aa200040048d331c7601ec2228757197a07da004c003094a127424880010d6a00240c391530ada38a40c4938b1d4e109c8004009a2a615448c880030946129424e8491000200240c380130d6a010401a89191546116c0248061019e1a646c6802c80c31d9c10c835c806b454c2a880030946129424e84910002002400986b5006a061c1d58d8d009200b67148189077a0a24380879d005a3a5a024d251077900d6402927f024100268a98551081601046bf87371cf21474004919103e200d2000c0030002028472b93ed0091000672b801322a615b4248840b093a129425186b50082000c7148837000201840338ebf1d823b1475d8eaf1d72165c11740678072019c7988f231e6a3b6c03984e30512061421d40678072190c0338f2d1e3e3b5414481db16b5019e32188c91136228c42687e9113a07744364061823e3a547538ea31d5212647504001906e0284051806703120ef4000802d084e3ff48008fc90e0207ca016c289084e3f22000c02f04560fdc06c80011426018468c86a6800308ac016823d0fbe1f9c3ca87c100c20002024d27306b900d6230835c8027102c35a80031471002637281b50ecd000e25182370922129419080030082127420591530a9e15b49378009002601c401a9117023e43740cd8048806b00d4036808d00de3ee40cd904e811b3aac0cd8f2e80df00d40368643005e1a9c33f87df04960e8442680d9038a4c42036c06d1f723aac125836c80db4e2c82789011d85012682a938b023d00d686a82590345004e4eb800322a6153c266841b0182005c9378551093a010425280a30ea6086422a853f23220cea004c003081612741908491046e128c171904a8007127401a858b080e0034009800313ce002431d885480131c2426183390dba1e92001c06d006a129488e8321092208dc2518003001201246b0811f0c92036407f87bf0fca4bcc43282911f51012625184a5064200d403682370922000c00481c903420abc0378f8c801307240048bb5004500260468f39033a008a001c1c90b16101c007811500063d5c81b8fb5032e008a001d11d0812000c0d090d721a60364473867f0c8615fc3ef87e526222134447915908fe19a436f92ed0d66457442d40038006047c88a8fa501b23602001d11d081215fc00180d9009233443df8fa10fca2c3a001c643039244747a190110522144440e86b30d62000c588867f0dfe1bf47a183490fbe213444382911aca15fc0ca818d073237747e980fd001203749a58fcb04ea09c42ea829d0f520c7414f8f6481fb3d0c2bf8643090211fc27084b3092e063c8038f6500962d9a024c64307ee03648af8ec7110203f432e81911a620524587881f0fbe0e84426865b22b211fc27092ed092e21847cd80490cd901b6248806d094600d42c58407022a0c84218910880db0c84248806d1f3a10c4745408d8336008a036c0350b16101c0078321094a1244036900d1e4e066401181c915a603245228a5514060eac4a0406d886200d42c58407001e12942488ea51d7a06642ba80230392279c71d84971e3a34dc25480d7050e3b7c9b18ed2806b12942488237094601b408e91111e52412c2bf8f9f006a403c0cc88e71a6e1f9c00487b30192023208ec2370642047482884311d8504762528237094601b42488321054a10c4160406f8332008a036c491046e128c7d1904f222e442c32184a52026036403684b308fe047442b406d81b20fdc82780350456063c8318f2f0096239c3ef884d00da1e548ac908500de1384984910480e3493c2f985d10832027c05080bd0ea5012602480711021071632d8147038908de2f684a30922129424e832105da0c8c13f835d05d637c488d87870542063c26f81471be217b43fa880106320d7c3808237023e15ec6a8435f9be217b41ae911b0f1e0d7c1d480c9177e0cd413143a99d7e23a475342a19be217b43fa880109660c641508237209a10c475f4237846e1c046d98f5c854317b46f8911d06320a8438083a91f5210c474943a9823e03640cc8f16854337c4314835f052a45b41508b0d0af21f7c2a5884d07fe11ec23f84e101b24c247e5435f9d1a10c47d042eb84fe0c8c1768321093a129424884a30752133c01282c706ba17b402991a3256e0884305804d0c9a008c1cd835f05d6322428485051922451464142eb8c5617bc24684bd06da0baa1afd183191212141af43a98642128c0c7804d04c509fe19189d7276e13342f683210752))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec1c141d1a7b61a341cf82428037161c00d41798dd61ba421c8912822b1dfc1398b048227127c02640cb822a084c31981d101962a5c1278355022620e2065c11502f218cc10984d10dc6032c32541d189b20d720bcc11509b2084c0f481eb02f21e140e8411580aa0d5c1628cb10786092a085c10b08620452125c029047b32ac001890a847711d425542378b064e641e842318bfa17ec34d8730845f049c3d340b5842a07ac05980b51b8e070a115c23b1b164bcc7fc4211991e1194639420d90e60a54388420984f6264c61b4205834a2d0c6584155839205520b9c205019e05ca0a4c2c7004a05242378abc8403009447141ff84c23682068c0d1004507de1f382ca83e70fc417f844083bb1b4409d8c310b4616842fa407980f215320edc2f91365074e08785da83a313c41ae41cf8696129c02641c58caa1f420d0c2fd05fe12c20becbad08e629120bac1f107e903d63aa80f480bf07a402f4159854e1ee20a0c74702b101be33d806e818b03145314129801a0ba201ec03d025104fe0ff820080ef07ac03b4105869a041209ac1b50f9104be0058d82825b1df40fd40f985b224aa07ac74d0e85017e0ba805e815f04d48a140958016354a03bc1df01e9018616c832a80930f0c1df8373061100ce29a8033058e06840198025058e11bc575806101f214040248c1d066e50cc01982c708de140407c8061009230740128aeb0a6e1f1c42e88ab04da00941638aeb0862109c9a19239191e133c63d404988de1bb416390870a6a0d7405c807718f6120c3558a21028613ec9a684cb23de01240ef843d082605f46a384b1007e36c203bc025058e11bc57585350a8601dc6478091131901860308033058e11bc9f3406180660b1c843853506ba009407c850102f21f3c0308cbd0eae38ec7218a8508f202bc09f864d08de31ec60e83c510c220cc04a8c9107c2068204ac5350a2e02548c5860a80c314d41ae850101f200cc05c81c508a608540bc8047025a10f421f82c708de461c6e384f5015e26840a0818f0ec204bc54284570df219340308c3f17aa099c19241c58fe21d5c90f40af97ee4ada019c5350a0237c406a847101f214d41188df100420d7428080af0066010401080af038a0b9c04e41c5831e0272057c1790c3613742418e4309f21d543a5843f08fa371c208850b10d2000c2b140338a6a37c401981c5015e0d6452a41c586ae2952019c3d7006503e629a81c501f211c416381d0838b071416181c5058e11bc64185050046085429a835d0172140430582bb0c9a2f549048c3f24d20ebc2738be2838b14d428080d51be10686161860a81f314d423791cc81a3370452a408f944a2eba036c3a52379013e0e28aeb03b62bbc04780f9009e2ba40e28aeb08d2076c57781c515d6068402781c515c631b40278ae9039e09940478ad7042a01b405c92b110561fec068808705322aa20e7c1cf042a074c0278ae9038a2bac23491a315c5074e0e28aeb03b62bbc0d0804f038a19bc043804f011e084456b8ae903b62bbc0e28aeb122e074c55a84751462085404c809701722aa41ce87f90bc62b444158699113e1b843bc8ae7080a26c41d581bf0c41074e15d81cf838a013c636408f809e07141618c6c80db076c0e98aee809f076c57781c515d6245c239846514622b8c11180b909ae0b0c56b808f0046146c266920315ca1d2c3a7817108be10240c7806d2612013c1c6839325962b42036c1791c762a142608047092a2fdc53f404f95da1a4c1e381c515d6076c577876d15ce24fc36f8ab5009e183c42f8607097620a40e7806c811f071457584731462135c576846515c602e40ed8aef1cf60e7c416808f10ba22ac573850d24061d343a784cd08be0a8c5728409031e2b0c349859f09760cd49fa41db838a2bac0ed847324e628c20edc1c515d611bc57441c5858a071457482c708e228c20e9c39d155107161638a310052071457182bd156a02a4a2d80411552456c56b84d715da1ddc0e981db014249fc2dc8b3c83b70c4c1c6864123ad074e01481c515c6516c0208aa9057a456c2f682c714622b5c106808701160c4c011838d24fe1474726850115de0c6c57341c5858e119c51841a18bde2aa20cfd11b033d06565c9880c80cf0fbc4fe814f00cd064626b804980920d720c2c35d197a37c20bdc1d302f60a541488f0081ab0b1c01080d48307033c0b6414997de31e455f406da266482c0364145879a2aea077c75513120cbc17b8774810729345588bc301de2f12018c791044a2472015c0311c2e3adc0158f50804f216401380830fe1048e3ff881b0245044e0a482c7014206d402a864b0b5e18cc0a2864719fa363c2dc8113097e36e428941498bba180c3028799065237bc69f926f08a61d4c39893bd0c21020e04181fa82430ad4638846714ed047e6f88a971bf9047633e82730a4904569e3828b050a0a447b94113962a0ce2007c2c7001d040e2bd854681ff2eec07f8cc520a103fe1498a6c81fb1694937401b8b4a09ba00cc00d003600649de88de819f0b1c3968519019d037667a835c81471464051872d019f283c03b40a386ba186c065403b807a359a01cc03b007247f2046c5590aa209ba039d1bf08b901c62b8845d04dd01be3bf856680db1ddc3b88cb880cf0a3c2948fb9050e3f32030c4470bd213cc37a88cc8083) (ReplayFast.packedGroup 6 0x2a245398025058e03d426f93310d56104c11984f5058612140f780f9072204a6073860a81eb36f454480b904462d94094874d0eaa1aac07a92030e1206b400c41299b7a04a426682ce82db0b1c0c1860482c74dfc1c54155804a0b1c1b84141804a0b1c5d6846f180d04fe14a81888277009431b8dda8263043c8e9412f8082326c77f412582360c3418483ab03b5046603b89e3061503c60248d5481df0e340d28cb1098e29741ef8b8681a301240cf40bd858e00840ca409d8c0a012631c80411b7a0124003944b00a90126003804900ab010404e4049831e130c2d8926f0aaa00a430d8055058e008400382bd0c760b14078833922b630dc2cc85530b1616241e980bd01a201244c481250df5034605e818f098616c4937861b058e486c5ff80ef09e20dfc0a080d1239e06bc09740ef82ea29cc59e879a81a3028410280d111f902f62d8926f00ba186c163802101de176409884f103d602f408c810f179604ba098c2c70b6249bc2ec818f0986186c69f814102ba046408d812f94e60c4c3cd4119840a32aa086c2bd186d03c62d880070c6618ec15e81ec816f02dc3f840e78066460a059c0e701b6039c50d805301e2088c5b28d2f276e02cc24580ed09de08d40a6853119ee079c04640f1858e286c07881098c9a0416508842d0ac903c6163860b004a013c19b833d2572097c15f81f908de3072073c0f101ce36f416391870c160d7405c87f10c3a16a42018025009e0b1c95c833d14e503c607393b71b7a2a24111802514e6238c02987bc81cf36f438d80e681db0b1c63140e786ba02e43f882c70c9a1d740128a1b19564adc12e804d01ba25cc8dd931281cb32c40bb8ace81bf0d9c1a240dd85fe0132069c02501a628a206dc0270099034e01284d30bde2a7a065c025026103162c3826e81830f7441688ab041d02fe5d18b8901e2062c1fd882d01ee06da058c025009d029e12f82be81370aac1be4095837e06ec182407f83921cba035c7d90839017e75b82931e1900e614681a2806b07c446e80ed09bd00b60829384805700e47d9402784c200ac368813b0b42127c0d5802718620b1c0b68184804f129c01586d1035604ec2d0855f011a156c0168cbd0b0a0c14013807f2326039c22284051436007c3d082ee804f1b44015802d0586009409d855f011a127c2c28027143605543d088e2804f00ac36881ab0276169c2d0849f005a0b0c2da8027058e0614251866302da124c01a805f0c9e06944a6402d8da200ac163806b027616842c282bb093e169c2d181ab0946198c2da81dd018a17d417f832d09260b0c01683bf08ee017e01282c7197a008c471813f0422287c58c8c4c805b0b1c16180250b4202341d5827d197a318c471816f084e1f5a015c02902421b44130813b094e161424985a10abe02342ad849f0b4606ac23e8ce7187201fc0f581e311ba13ec01684de804f026402f870a803b018c07d4007803a043400e8055004e001c00e80cb04ba18cc31d82c50056137c04d82ff0129026e1b083bb0f5a213a04ac0950056009c003801d0082032c319863b05fa0eac0d086c5097e4cd419c85990df5025600e80410056001c162802915b60f0c34b80a71b7900ae0038041003a18cc31d82c500520b1c93f8adb0786231c34b82f106c61b140158d7b01a6007c04d891105a208fc3ef8809106a32a2015c007003a0af416281f4804f133c00e80070c660b1c0108231058a0d641e18187008200a436982d1004e034c0848162804f007402080cb000e18cc163802104620b141ac83c30c760eec33586f30d9626bc37c86d3069e00a41b581b1023236f40de8417008e009a003c02b06b20254003801d01960af4319863b058e02c438b80c109be02fca0392b501b60bd42498c0d16d234cc4f283390986047a06dc01d0056030400380bf0162246431980a708be0d72060c01d2442001a058c02b0236001a053c359003a010406584df017e25b2015c095003a192c02080291b7a00ac59e8b748057007415e915b0a55001e00e8055003a010406582c7058a0b940148335018203dc06e8dbd122232ac1a584a719620694263802b05a232a41ac82f306c608fc13481330fbe2d0432287eb10120b5c169800701be036c1e5826b0f4e029c27880e50b22093405880a9117d037600e82bd010a030402082c5005232ac65881a505e6092a060c01d00820af401480c101ba02140978cab167a25f4588412f8f2e007206ec01d00820b1401482c701ba36f45a084cd003a18cc32594008183030406ec041003a00a465540c1803a0b1405f8cb0816f03041ec83ce812b015400ec095003a37c2004c6d70011025600e804d0b12187c36e859b01b9007626b801d0c0a025426c825d0b1202da04ac01d0b12013200ec01d012a18143c1872724050256026801d8c0a4d243cc86dd04c2025400e8dcd0e924f346de4095825e1e6430284a3012904be30286dd26921e0c396816d116a14fc0f18748816f02dc00e8dcd024102de36e812f0e3214640d483750b16093c17e83ad016e2f6c8e48d7a849f04bc0d4858b003a1e6428e869f06c222e4427824f0c2621e2127c51d003a02840158361061e04bc34f824e84b3133402b412f803a09743c18519025e162c3cc82451b8a1bbca0f84cd082a36f200ec2c50039093e4888ca902662e440bf424b880a)) (q (ReplayFast.packedGroup 6 0x66c65d400b8016001200ec23d0033036c002400d82260012005c96b009a001605982c3004a00141c68019011e07e41638128800b006401282c3001a0014005816911c5002e0028019004a0b0c0a24005800a003410a82c300160064047802503de029435080b9256e37940b58bf6800b0064012800d0586002c04780050382026404b843705b61b842ae875d0f9e32f43fe805d0395001610a8117020e237c04b8004801b014c00e82c30032023c00680a501961a844b0800b0b8a16fc20e806b0792033c08a400d80a60074161808f058e0aec04880df001a0e449e0864f05b24dec58d86a904ae12bc0468878801b0074048805301be029c00680c680a700741618019011e014c0aa80ef0cfa04ea029c0190586002c047815501de19f408e877f0b8a16fc0b985d6803b0b0c00c808f058e014c05380c701aa03d407480ef01ee034c216846f175a007405c82bb0d6a139c30640f7803a029c35a842d218d03be01282c702a103560638053014e0354006c0ef01ee161c00640f781720b1c42440f580a608f2077c431025d03a616384350c6205c206ac1910019032e0478148818f023c1ae40538586023c16381d1058606946588019004a014c06380ef0eba05c433282bb05b202141c240c78586069465887570dee1be40b891910039014e16181a51962002c02987550e9627146f54053858632c40d28019018e032c0b88025098e023c5668405070a0e2416c8053179a2cac29088230e71032e005875708a61874312868114820b8467a40c785860694658800b004a031c65e822d0eba1d5c61380ef0d022962063c2c3011e0b1c0e840198082031c163801914e5031e53980c7019603a421680d502dd03a64db80d5857608d467c931503ce1672065c08f0451031e04782c7021102fe6ef842b265d023e15d808f04be03d4000808f04be4edca2580411b79023e26b808f05860804059c0410019023e13180b3018e0e3416184d724e60b1c0b6802701960004266859d072e2eb44a3808f0162201450788f3017d031e05980c70197000400640c781660004161816d0b6a02cc26b80c70b3a355a063c16d128e135c93982c7011e02c45cb89e1170102ce1318b65276e135c93982c7011a49c48fb89fd18c501be33d877f00de3f043af40afa6620afc26f40a79d6a01044658ef681031adc034c873041a0c5202cc0d5058e4712022c1371765007650d805300b201a400e8263008a0b1c2c1802711de250c04085830f9602346a18bf10c0102062c1800b0b7e195c10d85611a8500760348059003a0c34021c02704c5007600e8043094a05ec216806181020184820408185260a447ca406182f60a5c2168f508087007403480591436014c05782c7175a11bc07693b72346088443780610166010a030c0f727ad010e1638bad08de286c06393b72346057c1108391173a01843bd8b85024e079200ec06900b2286c02980af004a0b1c0638081175a2c4413182c3057616d401380a7061a0c1c074804308de057c5b68b9d0c1e483456588290ffe02cc7748f7b20562d7c348801c81670b1c5d6846f004a050415f8a288087098c029800b04464edc46f804309162532040c36900d2016413182c30576009c042830d010217148c080b281030da41618a1b019614c43d782230101032e16183171436009403088e280d3001c034836900a6032c15d804d0f5e021417a83870eae05c2065c00700d20da450d80530576013417a812d04460d72034c0db1436014c0578b11058e2eb41a08007066a016401280c705860aec02680a706020bd4085813d029a18ac0d391db0af6058c7a28fc3033a063407d87ab16fe01a40654163893e19720a6ca99029a10c4755414d832e10c4748413d800e04bc31584311e01042e1638bad000e014c50d80c7044604b41c1810b24e60692085c12f0c5641d481d8b5f1f15032e1e5822e8103157418b85de80b3097c15d8a1b00b2020402982c3015e0b1c2fb944b05b24edc1c88bb91955020615d8c3680b3042c02c825d1436014c05782c70016097c065878b027a2e9434693db08c6020209ec3431979032e50d8053015e032c8d1822102aa04f2065c2c70195042e02c825d02c6286c02980af058e002c8228a5904be032e5d2868d12160e841cd824307da4f6a02cc0531436088c697825f00b2032c09682d90a61032e9db810b01d90166111825d237a097c02980591a5e2d94163825b056604f4065814d07f20da2065d1bd09ae032a0b1c04102c6160c6de41638d16010412f858e829b009416386bb02aa11949db86a4827705cc63e40f59b7a003461b40a791862c4200cc61f046d001601f80050dc21ae2006c0f5014e0234122816304460b0c15d8019001a286c0a68932803300940278baf172e07fc2a18ba6801b03d4053808d058e058c11182bb15720b0c12283650f96033401381ff04be316c006841f27be2fdc9398019143a0a144a6813b078622bc6604019858e284c51282891a120cf449d400da616011c006816500b6006440c924f26d6200a0b1c0f5014e00940ff84de814f135c05380f5019a1a846f293a104be2b7c01182bf03d207fc98582c7046e2dac15d85c505860b1c32688ad030a182c9f68c39089e1d5c2f0839b2816058c4a640a781ea286c05340f59b7a03d448d826281f31c9487640f59b7a) (ReplayFast.packedGroup 6 0x14fc0f1868923821fc406640c78f0611ac3c1850f018e1ca408740c78de21e0c287853f03be06040f1812128a618541d680b717b636ac2668489092a03345fc830902221cc422f832700ae031a088c6250109043e37688a0821b46f404f88b48217135c03a410984820a4c62041078cc204bc3828707223103d614e8084800b001408b40f1800a2812004c005001103be002810a81cf001408340df800a2eb2041c0050105036e00280ee81ab00143e640cf800a037a066c00501b5032e00280d4818f001406640bf800a031a05ec005017d02ce00287ca814300140594091800a0282045c00527c5022600292b8810b00140484015800a0052009c0050025016e0028b6080b300145ea4055800a323a029c00517f901260028c7a808b0014623403b8152081c36c40298d120c2a011c219251d008600280208023025c05880330ea61314167400580920af400280290c5210ac218801100823a1c4888ddf10fa194c78385d3010a0c92008c0230052186c01d8d0f021e0014218842b00920af405880030226017c4888cab1bbe0a24008832500aa0824167403b9a1e044c6de402380461e341ae40238052047403c8619000a109421880290092008c67c89ef008a10649e6805b0075011650c8a38804700a430b8005084a10c40248023147204fc74440238c32012420c815307dd001600282c5008a00a4007802300b2014c027835701120e6c5ba408986ba186c09780890785014e02c800500460b140078097019600a4001839b00ba018c073805280bb3b0414a8e8e80b3001401182c5001e080c04b82bd008a0cd40148049021e01641cd806507b6099441487ff09b2013c02e808b00c63a3a02ec06b0d9a017202cc029021e01e2002c2bd058a01140658029017a033c007804f00b249fc024835d0006186c03280850009016602c8033039e04bc551891905aa1a6410c800305260e7476080630015033e02280bd093a013c28082c5066a00a407880630a36033a078cf0b11963b02065c0290092032c82884a3094a44640789014819700a402480cb1e6503c6078849d222503c615784912219032e21690ee808b00a40228079021e000a03cd37d0019011615e8055008200a402480450f1a043ca2584210e760b2414a82930d0e04bc05885390196064c03c4045858a0154020802900920d7430d8a73021236f40788089021a03d40278045012e262c07f40f5801e051c19e848508e20132076c0ed00823baa076c4011d66232c7754021804211cc5fe400f81da03d4014810f1892119c00740ed801e11c462740a38cf6028c003884501da02cc051867b000e349a051c67b0efe045408880a30e6503b60768088822f031c08b40a3800e028a090c00703e5047e1fe8074823b012431f410f8092516a084c049150d03e60ec830c81cb0ac414140b585ba02d2068c3950245032e0658096817b0d5c26c80bd0a020b143b740bd805213641ab80d100ea02f2068c2c501a20e34072835281a3043c1628213047a0eec0bb8033038502e658b8475017103063b9862e816f012436e4075809202ca01ec041206900ee3a993bc805700ec01e802a806700440598011021200cc06180da8067025c00084d904c202940e781870ea636f4003856f037a0c7c0bf89111bae04ca008c261012e06fc0da924d00221e1c06840118022025c0df81b5249a016413083e5071a001c19a835d0c36343c0898911119603e46ef8033191a313c60d8c8b0e020302008c00704c22a1c04b81bf036a493412e8341016e07c403a833302260044192891100060a246ef842b085a25e205bc34d012e06fc0da924d0ea6050c26f40038006089a002c005016d045e0018622806b001401a41138006240a088c00502f1042e00181f68213000c4054107800605f207dc003023d03de0018d1c8107000c04140f580061d8a077c003048d03b600281d481d3001409c40df80061f6a06ec0050895036e001812081ab000c5a440d380060d2a067c003177d033600188168197000c09a40c780061c3205fc0030e1d02e60018a36816b001468540b3800637c2058c0030bf102b6001919e814b000c8b240a18006507a04fc00323950266001809e812f000c050409180060b2a047c00314c901be002856a80d7000c527405d800629ba029c00314e901360018a78804b000c53840218006295200ec00314c100660018a8c802b000c5454013800629da007c00314cd00360018a448017000c53d40058042000e009800b008200646de801d000a001c00180bf12220a4c076400b801a002c002800f009a03742d58b650016146c05a400f8586002c006851d037e480c3a58015019a003a00ac1cd03ae27744b789ff0d9e50244e140138586002c006851d000a4edc05c80131dc21d2c00780dd0a4d004e002800b001a0b0c9db81cf0a3a146c385801d02ee27da007c00b000a073c04c80250026370c00a400d800a0b0c0058215000e00941638db106ba182c02080970172193413080bf1b7a24441498289047a039c1928753037e469c207806f0159002e00682c700163224058820b000a01343318335001e0b0c6458c4f0b6e2c62007c0050da60132006c00500160cd4163803305860442005d27305860014005800d044625a400382c7003208f400780bf12220a4c02684a704d22eb4588817f0b6e))) (q (q (ReplayFast.packedGroup 6 0x37c0298683141e003411d807e81130b640268053004e0214681821d00a6010c00280db00de1a2402c406f814e04bc2178b6e80b302e406f404d8062013417c8020809b01bc019802100de025412f8089009a0164042409584c6022e00280e681130ec404b40738c563c2a037c06f05e20082037c06f00e601d4007898e80e7232c01080e70052000409583a507ce0fa426480cc80df031c465807b00de43c48778f931e1642b47fc80e1029e43b4452848f21d101be6ef806b94e632a431584310d6e040c7434069919604aa02cc09102ae2b5200bd0ef002e3e4a02bc62b01bd015615c802c806b03443db402d80b211cc035401b8062014a008c261004e12942c3805300ce004400d80c50166023402b802100aa021407783e9074a0ecc2488073006a00b43e840578022006c02a83c10109015600092c100f101360148078806300c4024c02901cd00c601880a080530004042401f86b646f40504017912e41e2004c3510041000600b802100020024130802701a60c32000c017012e005c01980050042005c00f8057037e0eac0698001007e1abc1318067016602346c6802903e2049405783310e9a488a014c1b5056e1f443a793312446137a00fc017036a00841d580d3007e1abc1ab801f0166009c46b88dd0099007e010835700f5005e0108029004e00fc357808d05720984063801706d20c5c02e82a90092169400f800505b24cc49128280809302840078029057209840138017061a129406383690552017418b803f0d5e007c16c811b13ea253200fc05d061a01dc0ae88e2802f00fc3578029011a0ae413080c7000a005c4fe80690b0e022c05a80bb11c5005e01f86af0052023415c8261000a0aa44f1801f05ee12940ae8055002e01bc0f088e317ea01243a6891c80df00fc35780050656238a00bc2b9005212941308055007e1abc046801711c5007e01f86af0052023415582a9004e02cc130806702ae4d74140801f05de005c23080cc805300a42188029085601040638f0d1d0e0a5475b40298082031c014405785fe010a004c009167a0024063800106d100a6661842d00ad002605084d9018e002407f843102f5002603d800906820082004c08904ee0ae4000807b055600fc35780c7000a0d8404a84df26820374004860900de06cc1ae4009839e0dec1c080290011025601f86af055201ec15c8361011209dc0e782ab012a0c2c08c809705be003c10c84551b6a1a6429d80b112aa1ed204ac49f0046025a044c2b9000a0244066403f802200fa040c005008501ee002826280c3031c0304069818e24ca02ec3070041015e063805d1e6501560638104802f00149988057059e005c9a98164809b1f44033403d818e00f47c28295218d00fe02a8473009900e603680208023135c05040058072003c04e80050cc60974008807b0102019a008c01101c90016008803f011201a40138095000a208446c40958072003c04e803904ba02148de803f002201a401082f9007e004412f85f711b100fe12e8039054e021401f91bc8113030c01c408180720a9c018808480f700e4153807b237a021203dc039001e01ec1b78159117901ee1538085074a0562032c4a300cd00e603d8039007f0a9c0428159074a008201cc00500f60d7412e80390b6200448a080ef007e01d406a825f00ca246c03a8089094e020203dc07500220da41ae8039054e30dc04287af067e008201cc00501f5004601c810f010a0ab401c800500222a0c066403984ba02640558d05013201ec04b8217237a01d40698039072e02ac4f7814f009e2374098821d0042071404a4099810a00148a080cc80f7097403d80d300a501ee12f825d000a043c04280cf019602fc12a82a700f606e40df875300ce03ac05b874b0002031c03385eb0b1e197a03dc0d3013e0974033810f00f6003c1e183bf05c20014458920f000235ea03dc10f010a00148a0835c80cf0c240104005817a009c06388d5000a025c403403f818e019c0ad804e800b097400280cf0bc2449c0508031021a15ca002c25d017a009c04c8005017e22d40504005813200fc12e80bd004e2354079807b014a1d4c08880cb000a03c43aa874b0e2a1d7c07486f90d160eea078c027000a044c38f849301e209e426c81bd08bd044e27282830d8e052a088c0f9007d03ce04c825d017a031c46a81d3009e129c0334099893e02f201fc25d017a031c46a89ef06d20e5c03d8099012e00fc01c814f009e127c09840bd84ba02f412f807b013200fc04b80a511aa014c04f81b50222033c06580bf016e1d2c0109427061203cc3e88e3b06f1044605e807b013200fc029810f812e03e61d8802081cb097c40340bd84be031c05e40d584ba27f2063c0750187003c04e40bd91aa201a05bc0f9004102b646590ae815702ac1d380968157025c0bb8037068e0d4415c83eb0a8a0294421939f015500de04b817704921d2c1c480ad006e127c02940ad807e02b2029c30d0041012617e88a8804b073c0dc8306801f02dc8ff81fd043e089400784d7099a07bc05e882d00a601242398024817b12b45e0805480a722ac029859f17fd02de066878301aa1a24003811f010a02dc063914101864b0449f8625261220ec96280bd153a350c38c87310d3a039206ac519099a22d408786892382021402b80d50199043e06393090f06) (ReplayFast.packedGroup 5 0x108c602831100a2071c87140178842000600b800101cd005e0028003000e005c013805d01a60034010808507d20e9400c806901cd00661bb93bb04fa15440384017802e00140018007094e017200bc0050032001c468829d01a60084181800d1196001c035801680330034003800304c617dc6de400d894a001600680070006019c013802f0086001411c87e70f8229cc099817f029e0402006c00700060192003c8cb000e01040068f0d005e00841a8826104ba15bc877905f003608fa006c8cb001a073c02080190042003417e80a706023c3c70b810904c201ca00cc8cb0042003418080030032009404b401984c2008400682fd0082007c1808431094200647c9400d919600340108041003a098417f8f0b0c56001c02080a700be037a00ec003003a0084019830a801b232c130800c8047018c00a400d80420d440208029001a097402b905d00960104001909101ae097482e802100562cc43ef88090af60d44042829d09da152416b8363012201e2006c041004209847fc802b16621f7c3f5835104ba00347df401d9196008c0208e871d3e000c76e80d7003a029c0cb8f168047008c0208021003a000c185826102fe127c00e8041003e00b400190c3211e329c607402d808200ac59887e70332024a011c041004200ac59887df0fd6098412e83511f2600347b1401d80820984011801d1e160584747401d80420d4401487a300420bfc130801d06a200a412e804100562cc43ef88090af6001c0018f9320ba038c848804b06c6035c5b390e7010a2f6c14e8016803b01047fc81611e8900660038737005e008411c87e311160d041ac8335020e15043ac85cd0b9e0324316801d0031008e01083510052015a00dc7df0fd6003607a9242800701040268003004e098400d400380420034026802306ae0d041ac82f5000e0004001800f01060fcc000800304b20aa403b802d098a130c0fd853d013500b603b82a90cb2026c29d853d008e1afa011c02100460bec006826304a20ae402691b304c629cc471810b000a238c0518ba912360fca011c00d009a098c12882530572008c6de84d1059d008e0168263000a014c0188053154e1a245078003151e008c1c74031800a29cc3418b86805b098c002822b0fce1f0405381a3025e10bc5b78afd0852036448490be801b0084006835101090036010800d023602140268053010201348de8002803f018401e401d8d1e0072006c031009a014c0138081004202142e083d71622037c11587e5104a022401682cd003e036c01b806f0dfa19ec1d1800d02ce11d45c2803b1779007e00f8084806f013401085c101b601bc02c803700ea)) (q (ReplayFast.packedGroup 3 0x12407380c700aa02848de80f90072135c04a808d000a025c1f74005853a09f2000c0011d5d000e14d80018002001c045804280030004003800300ba03dc0334001818e001c001800504be008400680010142136468880ed01fa135c04688e3057201b411280e700fa0fba006c001019a039c11683ee800b001c04a4001818e000406980048003003400b825f005e009c2c0823f0fbe202400080050006125400c88cb2126417c29190ea8033001c0564017802e00040068019000e098c00185f7054e15bc2c6832480333e542178fa6802f003400b802704be00bc2c0823f0fce20f43ef87eb0006001c00089d3137e) (q (ReplayFast.packedGroup 2 0x1600784730015000602480a1001e039c0018055237a03e401c84d700020054022805b015200d445d40018092015403d808d000a00041338473011d000e02480e700aa028401c80070006013c03180128007012426b807b011a001400885b5007e031c8de838d0c1e17bc06088910ff6000c0438932800f) (ReplayFast.packedGroup 0 0x24800901421364050800f000600040028023009d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30047 : (runProg 6 (evenMask 217) (s30047,get4 s30047 0) p30047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h68 h82 h84 h86 h88 h102 h104 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,Z7141,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z4620 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,(R (R (R Z5558 u26 26) u38 38) u102 102),Z1712,Z1712⟩,⟨(R Z2801 u86 86),Z6534,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,Z7476,(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),Z4889,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2108 u42 42),(R (R Z5807 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3006,(R Z6716 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4050,Z7805,(R (R Z485 u26 26) u42 42)⟩,⟨Z1330,Z5052,Z1330,Z1330⟩,⟨Z2348,(R Z6018 u68 68),Z2348,Z2348⟩,⟨Z3194,(R Z6837 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R Z4304 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1493,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R Z6190 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),Z6978,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7193 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),Z4718,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1821 36),Z5628,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2849 127),Z6566,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3848,Z7640,(R (R Z297 u86 86) u102 102)⟩,⟨Z1142,(R (R Z4938 u26 26) u86 86),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5836,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3051 127),(R Z6739 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,⟨Z1371,(R Z5103 u26 26),Z1371,Z1371⟩,⟨(R Z2398 u102 102),Z6058,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3217,(R Z6861 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z694,(R Z4402 u26 26),Z694,Z694⟩,⟨Z1520,(R Z5371 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2621 113),(R Z6228 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,Z7031,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z7255 u82 82),(R u65 Z68 65)⟩,⟨(R Z889 u26 26),(R Z4787 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1918 u102 102),(R (R Z5679 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3878,Z7691,(R u79 Z344 79)⟩,⟨(R u88 Z1217 88),(R Z4977 u26 26),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 Z2219 108),Z5915,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3096 u44 44),(R (R Z6761 u68 68) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4169,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1422 84),Z5144,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2510 49),(R Z6102 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z6895,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,Z4470,Z718,Z718⟩,⟨(R Z1551 u86 86),(R Z5415 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2684,Z6288,Z2684,Z2684⟩,⟨Z3418,Z7064,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3724,Z7368,(R u36 Z150 36)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4837,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,Z5748,Z2029,Z2029⟩,⟨Z2961,Z6671,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),(R Z3988 u86 86),Z7738,(R u1 Z424 1)⟩,⟨Z1268,Z5011,Z1268,Z1268⟩,⟨Z2295,(R Z5978 u68 68),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z6814 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4263 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1443,Z5191,Z1443,Z1443⟩,⟨(R u113 Z2534 113),Z6147,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z6921,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4524,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1630 u24 24),(R Z5518 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),Z6438,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,Z7115,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,Z7151,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4648,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,(R Z5581 u26 26),Z1765,Z1765⟩,⟨(R (R Z2805 u86 86) u102 102),Z6540,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z250,Z3810,Z7488,Z250⟩,⟨Z1083,Z4898,Z1083,Z1083⟩,⟨(R u106 Z2116 106),(R (R Z5811 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3010 106),(R Z6722 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4060 u86 86),Z7837,(R u106 Z492 106)⟩,⟨(R Z1338 u82 82),Z5056,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,(R Z6023 u68 68),Z2364,Z2364⟩,⟨Z3198,(R Z6844 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z676,(R Z4310 u86 86),Z676,Z676⟩,⟨Z1497,(R Z5351 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2572 113),(R Z6198 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),Z6989,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7201 u82 82),Z35⟩,⟨Z811,Z4733,Z811,Z811⟩,⟨(R u36 Z1828 36),Z5647,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2859,Z6572,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3859,Z7644,(R u15 Z308 15)⟩,⟨(R u88 Z1158 88),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2179 106),Z5855,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3062 127),(R Z6745 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4134 u26 26),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1387,(R Z5114 u26 26),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6070,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,(R Z6872 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z704,Z4422,Z704,Z704⟩,⟨Z1530,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2632 113),Z6242,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3345,Z7035,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R Z7280 u82 82),(R u1 Z89 1)⟩,⟨Z936,(R Z4795 u86 86),Z936,Z936⟩,⟨Z1923,(R (R Z5717 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2927 49),Z6618,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3882,Z7702,(R u40 Z366 40)⟩,⟨(R u88 Z1228 88),Z4987,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2235,(R Z5955 u68 68),Z2235,Z2235⟩,⟨(R u108 Z3105 108),(R Z6781 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z567,Z4176,Z567,Z567⟩,⟨Z1426,(R (R Z5157 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u49 Z2515 49),Z6120,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,Z4490,Z722,Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5438,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2694 u100 100),Z6310,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3437,Z7073,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3746,Z7424,(R u1 Z195 1)⟩,⟨Z1027,Z4853,Z1027,Z1027⟩,⟨(R u40 Z2038 40),Z5752,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6694,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4002,Z7756,(R u65 Z440 65)⟩,⟨Z1283,(R (R Z5025 u38 38) u102 102),Z1283,Z1283⟩,⟨Z2318,(R Z5991 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6818 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4268 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1465,(R Z5315 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2538 113),Z6156,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,Z6934,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),Z4550,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1647 88),(R Z5531 u26 26),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2745 113),Z6456,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,Z7120,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7167,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4698,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,Z5600,Z1808,Z1808⟩,⟨(R u63 Z2821 63),Z6554,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3827,Z7594,(R Z271 u38 38)⟩,⟨Z1093,Z4908,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5815 u38 38) u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3023 63),(R Z6729 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z499,Z4074,Z7842,Z499⟩,⟨Z1343,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1343,Z1343⟩,⟨Z2378,(R Z6028 u68 68),Z2378,Z2378⟩,⟨Z3203,(R Z6848 u68 68),Z3203,Z3203⟩⟩,⟨⟨Z683,(R (R Z4334 u38 38) u102 102),Z683,Z683⟩,⟨Z1503,(R Z5360 u86 86),Z1503,Z1503⟩,⟨Z2594,(R Z6211 u82 82),Z2594,Z2594⟩,⟨(R u127 Z3300 127),Z6997,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R Z7230 u82 82),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4742 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5654 u38 38) u102 102),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2886,Z6586,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z3863,Z7656,(R u15 Z320 15)⟩,⟨(R u88 Z1165 88),(R Z4951 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2187 106),Z5864,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3073,(R (R Z6751 u68 68) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),Z4144,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1392,Z5125,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6085,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,(R Z6880 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z709,Z4440,Z709,Z709⟩,⟨Z1538,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1538,Z1538⟩,⟨(R u113 Z2636 113),Z6256,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z7042 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R Z7290 u82 82),(R u1 Z104 1)⟩,⟨(R u84 Z948 84),(R Z4813 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1990,(R (R Z5722 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z6628,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3886,Z7721,(R (R Z401 u68 68) u104 104)⟩,⟨Z1248,(R (R Z4993 u38 38) u102 102),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5960 u68 68),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6785 u68 68),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4184,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u84 Z1431 84),(R (R Z5162 u38 38) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u113 Z2526 113),Z6128,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R Z6907 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4500,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5475 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),Z6338,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,Z7095,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3759,Z7440,(R u1 Z207 1)⟩,⟨Z1044,(R (R Z4870 u38 38) u102 102),Z1044,Z1044⟩,⟨(R u40 (R u36 Z2048 36) 40),(R (R Z5793 u38 38) u102 102),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z2995,Z6703,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4016 u38 38) u102 102),Z7767,(R u65 Z450 65)⟩,⟨Z1315,Z5032,Z1315,Z1315⟩,⟨Z2330,(R Z5998 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R Z6825 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R (R Z5328 u26 26) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2543 49),Z6164,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z6942,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4600 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5540 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2775,Z6484,Z2775,Z2775⟩,⟨Z3506,Z7126,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z7172,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4708,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),(R (R Z5619 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2837 127),Z6559,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,Z3832,Z7633,Z284⟩,⟨(R Z1100 u24 24),Z4917,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2170 106),Z5828,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3037 63),(R Z6735 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4088 u38 38) u102 102),Z7852,(R u106 Z503 106)⟩,⟨Z1364,(R Z5085 u86 86),Z1364,Z1364⟩,⟨(R u106 Z2386 106),Z6038,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3212,(R Z6854 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z689,(R Z4370 u26 26),Z689,Z689⟩,⟨Z1510,(R Z5365 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R Z6220 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,Z7007,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7245 u82 82),(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4757,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1894 u38 38),Z5662,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2898 88),Z6594,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3873,Z7683,(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4968 u26 26),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2212 u44 44),Z5872,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z6755 u68 68) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4155 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1401,Z5135,Z1401,Z1401⟩,⟨(R Z2477 u44 44),Z6094,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3229,(R Z6884 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z714,Z4458,Z714,Z714⟩,⟨(R Z1547 u86 86),(R Z5411 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2669 u20 20),Z6278,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3397,(R Z7051 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,Z7332,(R u65 Z128 65)⟩,⟨(R u84 Z952 84),(R Z4822 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2024 u104 104),Z5731,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3976,Z7730,(R u1 Z415 1)⟩,⟨Z1262,Z5004,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5964 u68 68) u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3119,(R Z6791 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u108 Z595 108),(R Z4256 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1435 84),Z5169,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2530 113),Z6134,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R Z6914 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4508,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1625,(R Z5509 u26 26),Z1625,Z1625⟩,⟨(R u113 Z2727 113),Z6410,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z7109,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3764,Z7450,(R u65 Z226 65)⟩,⟨Z1069,(R (R Z4874 u38 38) u102 102),Z1069,Z1069⟩,⟨Z2083,(R (R Z5803 u38 38) u102 102),Z2083,Z2083⟩,⟨Z3002,Z6708,Z3002,Z3002⟩⟩,⟨⟨Z460,Z4036,Z7794,Z460⟩,⟨Z1321,Z5047,Z1321,Z1321⟩,⟨Z2343,(R Z6013 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6830 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4294 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1483,(R (R Z5337 u26 26) u86 86),Z1483,Z1483⟩,⟨(R u49 Z2547 49),(R Z6176 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z6960,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4610 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5554 u26 26) u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2779 u38 38),Z6520,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3527,Z7134,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,Z7142,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4628,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5562 u26 26),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6535,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,Z7483,(R u65 Z238 65)⟩,⟨Z1075,Z4892,Z1075,Z1075⟩,⟨(R u106 Z2110 106),(R (R Z5808 u38 38) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3007 106),(R Z6719 u68 68),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z488,Z4052,Z7812,Z488⟩,⟨Z1333,Z5053,Z1333,Z1333⟩,⟨Z2351,(R Z6019 u68 68),Z2351,Z2351⟩,⟨Z3195,(R Z6838 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),(R Z4306 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,(R Z5346 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2568 113),(R Z6194 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),Z6980,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7198 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),Z4720,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1822 36),Z5629,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2850 127),Z6567,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3849,Z7641,(R (R Z298 u86 86) u102 102)⟩,⟨Z1148,(R Z4939 u86 86),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5837,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3056 127),(R Z6740 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4126 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1377,(R Z5104 u26 26),Z1377,Z1377⟩,⟨Z2401,Z6060,Z2401,Z2401⟩,⟨Z3218,(R Z6862 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z695,(R Z4406 u26 26),Z695,Z695⟩,⟨(R Z1522 u26 26),(R Z5372 u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2622 113),(R Z6230 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3326,Z7032,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R Z7256 u82 82),(R u65 Z70 65)⟩,⟨Z917,(R Z4788 u86 86),Z917,Z917⟩,⟨(R Z1919 u102 102),Z5698,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),Z6608,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,Z7693,(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4982 u38 38) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 Z2223 108),Z5931,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3097 u44 44),(R (R Z6762 u68 68) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4170,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1423,Z5145,Z1423,Z1423⟩,⟨(R u49 Z2511 49),(R Z6104 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),Z6897,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R (R Z4478 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1552 u86 86),(R Z5416 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u84 Z2686 84),Z6290,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3420,Z7065,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3733,Z7393,(R u36 Z159 36)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4843,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5749,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R Z3994 u26 26),Z7739,(R u1 Z426 1)⟩,⟨Z1273,(R (R Z5021 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2300,(R Z5984 u68 68),Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z6815 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4264 u86 86),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6148,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z6922,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4534,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1631 u24 24),(R Z5519 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),Z6440,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z7116,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,Z7159,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4676,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1770 36),Z5587,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2806,Z6546,Z2806,Z2806⟩⟩,⟨⟨Z261,Z3813,Z7567,Z261⟩,⟨Z1084,Z4902,Z1084,Z1084⟩,⟨Z2122,(R (R Z5812 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u106 Z3011 106),(R Z6725 u68 68),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4064,Z7838,(R u106 Z495 106)⟩,⟨(R Z1339 u82 82),(R (R Z5074 u26 26) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6025 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3199,(R Z6845 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z677,Z4320,Z677,Z677⟩,⟨Z1499,(R Z5352 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R Z6202 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3297 127),Z6990,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7227 u82 82),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4735 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5648,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u40 Z2871 40),Z6578,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,Z7648,(R u15 Z309 15)⟩,⟨(R u88 Z1159 88),(R Z4948 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2180 106),Z5857,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3063 127),(R Z6746 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4138,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6072,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,(R Z6873 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z705,Z4426,Z705,Z705⟩,⟨Z1532,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1532,Z1532⟩,⟨(R u113 Z2633 113),Z6246,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,Z7036,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R Z7281 u82 82),(R u1 Z91 1)⟩,⟨(R Z938 u20 20),(R Z4797 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1978 40),(R (R Z5719 u38 38) u102 102),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2929 49),Z6619,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3883,Z7708,(R Z374 u24 24)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4988,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2241,(R Z5957 u68 68),Z2241,Z2241⟩,⟨(R u108 Z3107 108),(R Z6782 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z568,Z4178,Z568,Z568⟩,⟨Z1427,(R (R Z5159 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2518 49),Z6121,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),(R Z6902 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,Z4492,Z723,Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5439,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,Z6314,Z2700,Z2700⟩,⟨Z3451,Z7078,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3747,Z7425,(R u1 Z199 1)⟩,⟨Z1031,Z4857,Z1031,Z1031⟩,⟨(R u40 Z2039 40),(R (R Z5790 u38 38) u102 102),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6696,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4006,Z7757,(R u65 Z446 65)⟩,⟨Z1285,(R (R Z5026 u38 38) u102 102),Z1285,Z1285⟩,⟨Z2319,(R Z5992 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z6819 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4270 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1470,(R Z5316 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2540 113),Z6158,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z6935,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4551,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5533 u26 26) u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2750,Z6458,Z2750,Z2750⟩,⟨Z3498,Z7122,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7168,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),Z4700,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1809,Z5604,Z1809,Z1809⟩,⟨(R u63 Z2824 63),Z6555,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3828,Z7595,(R Z272 u38 38)⟩,⟨Z1094,Z4910,Z1094,Z1094⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5816 u38 38) u102 102),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3024 63),(R Z6730 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4076,Z7849,(R u106 Z500 106)⟩,⟨Z1345,(R Z5082 u86 86),Z1345,Z1345⟩,⟨(R u106 Z2380 106),Z6030,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3208,(R Z6850 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z684,(R (R Z4336 u38 38) u102 102),Z684,Z684⟩,⟨Z1504,(R Z5361 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R Z6212 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3316,Z6998,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z7236 u82 82),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4745,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5659,Z1871,Z1871⟩,⟨(R u88 Z2889 88),Z6588,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,Z7657,(R u79 Z328 79)⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨Z3082,(R (R Z6752 u68 68) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z539 79),Z4146,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1393,Z5127,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6088,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3226,(R Z6881 u68 68),Z3226,Z3226⟩⟩,⟨⟨Z710,Z4450,Z710,Z710⟩,⟨Z1539,(R Z5393 u86 86),Z1539,Z1539⟩,⟨Z2645,Z6262,Z2645,Z2645⟩,⟨Z3378,(R Z7043 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z113,Z3703,(R Z7291 u82 82),Z113⟩,⟨(R u84 Z949 84),(R Z4815 u26 26),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2015,(R (R Z5723 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6658,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3902,Z7727,Z406⟩,⟨(R Z1257 u26 26),Z4998,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2274 108),(R (R Z5961 u68 68) u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3113 108),(R Z6787 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4186,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1432,(R (R Z5163 u38 38) u102 102),Z1432,Z1432⟩,⟨(R u113 Z2527 113),Z6130,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z6908 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4502,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5477 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),Z6340,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,Z7103,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,Z7441,(R u1 Z213 1)⟩,⟨Z1046,(R (R Z4871 u38 38) u102 102),Z1046,Z1046⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z5794 u38 38) u102 102),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u106 Z2997 106),Z6704,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4020,Z7768,(R u65 Z452 65)⟩,⟨Z1317,Z5034,Z1317,Z1317⟩,⟨Z2338,(R Z6006 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R Z6826 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4284 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,(R (R Z5329 u26 26) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2544 49),Z6167,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z6943,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4604 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5541 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2776 u38 38),Z6494,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3517,Z7128,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R Z7190 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z789 79),Z4710,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1815 u100 100),(R (R Z5621 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2840 127),Z6560,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3842,Z7634,(R Z294 u86 86)⟩,⟨(R Z1102 u24 24),Z4918,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u106 Z2172 106),Z5832,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3045 127),(R Z6736 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4104,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1366,(R Z5086 u86 86),Z1366,Z1366⟩,⟨(R u106 Z2387 106),Z6042,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3213,(R Z6855 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z690,(R Z4374 u26 26),Z690,Z690⟩,⟨Z1514,(R Z5367 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2607 49),(R Z6222 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3321,Z7012,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z7246 u82 82),(R u1 Z44 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4759 u38 38) u102 102),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z1896 u38 38),(R (R Z5674 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2900 88),Z6596,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,Z7684,(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z4970 u26 26) u38 38) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2214 u44 44),Z5878,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3093,(R (R Z6756 u68 68) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4156 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,Z5136,Z1404,Z1404⟩,⟨(R u108 Z2492 108),Z6096,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3233 63),Z6886,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,Z4460,Z715,Z715⟩,⟨(R Z1548 u86 86),(R Z5412 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2678,Z6280,Z2678,Z2678⟩,⟨Z3412,(R Z7052 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,Z7349,(R u65 Z129 65)⟩,⟨Z969,(R Z4823 u26 26),Z969,Z969⟩,⟨(R Z2025 u104 104),Z5738,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),Z6664,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3978,Z7731,(R u1 Z420 1)⟩,⟨Z1264,Z5007,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5966 u68 68),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3124,(R Z6792 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4258 u26 26) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u84 Z1437 84),Z5183,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2531 113),Z6136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R Z6915 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4510,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1627 u24 24),(R Z5510 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2731 113),Z6412,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z7110,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,Z7451,(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R (R Z4875 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2104 u42 42),(R (R Z5804 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3003 106),Z6712,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4040,Z7795,(R Z481 u42 42)⟩,⟨Z1324,Z5049,Z1324,Z1324⟩,⟨Z2344,(R Z6014 u68 68),Z2344,Z2344⟩,⟨Z3175,(R Z6833 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R Z4296 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R (R Z5339 u26 26) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2548 49),(R Z6182 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),Z6971,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4612 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5555 u26 26) u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,Z6522,Z2781,Z2781⟩,⟨Z3528,Z7136,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,Z7144,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4634,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z1758 106),(R Z5563 u26 26),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6536,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7484,(R u65 Z239 65)⟩,⟨Z1081,Z4893,Z1081,Z1081⟩,⟨(R u106 Z2112 106),(R (R Z5809 u38 38) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3008 106),(R Z6720 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4058 u86 86),Z7813,(R u106 Z489 106)⟩,⟨(R Z1335 u82 82),Z5054,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2352,(R Z6020 u68 68),Z2352,Z2352⟩,⟨Z3196,(R Z6839 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z669,(R Z4307 u86 86),Z669,Z669⟩,⟨Z1495,(R Z5348 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2569 113),(R Z6195 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),Z6982,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3602,(R Z7199 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z794 79),Z4726,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5630,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u127 Z2852 127),Z6568,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3854,Z7642,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),(R Z4940 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5853,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6742 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4128 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1381,(R (R (R Z5106 u26 26) u38 38) u102 102),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6062,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3219,(R Z6870 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z696,(R Z4410 u26 26),Z696,Z696⟩,⟨Z1527,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1527,Z1527⟩,⟨(R u113 Z2623 113),(R Z6232 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,Z7033,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3666,(R Z7262 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z934,(R (R (R Z4790 u38 38) u86 86) u102 102),Z934,Z934⟩,⟨(R Z1920 u102 102),Z5702,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z6614,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3880,Z7694,Z349⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4983,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u108 Z2224 108),Z5943,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3099,(R (R Z6763 u68 68) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z562,Z4172,Z562,Z562⟩,⟨Z1424,Z5146,Z1424,Z1424⟩,⟨(R u49 Z2512 49),Z6106,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3242 63),Z6898,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z720,(R (R Z4480 u38 38) u102 102),Z720,Z720⟩,⟨Z1553,(R Z5417 u86 86),Z1553,Z1553⟩,⟨(R u84 Z2688 84),Z6302,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3432,Z7070,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3739,Z7412,(R Z162 u20 20)⟩,⟨Z1023,Z4848,Z1023,Z1023⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5750,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2966,Z6691,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),Z3998,Z7740,(R u65 Z434 65)⟩,⟨Z1274,(R (R Z5023 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2301,(R Z5986 u68 68),Z2301,Z2301⟩,⟨(R u63 Z3139 63),(R Z6816 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z618,(R Z4266 u86 86),Z618,Z618⟩,⟨Z1452,(R (R Z5313 u26 26) u86 86),Z1452,Z1452⟩,⟨(R u113 Z2536 113),Z6153,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),Z6928,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4544,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1643 88),(R Z5521 u26 26),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2743 113),Z6444,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,Z7118,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,Z7160,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4694,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1773 36),Z5596,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2814 63),Z6547,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3817,Z7584,(R Z269 u38 38)⟩,⟨Z1085,Z4903,Z1085,Z1085⟩,⟨Z2135,(R (R Z5813 u38 38) u102 102),Z2135,Z2135⟩,⟨Z3013,(R Z6727 u68 68),Z3013,Z3013⟩⟩,⟨⟨Z497,(R Z4066 u26 26),Z7840,Z497⟩,⟨(R Z1340 u82 82),(R Z5075 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2375 106),(R Z6026 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3200,(R Z6846 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z679,Z4324,Z679,Z679⟩,⟨Z1500,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2575 113),(R Z6204 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3298 127),Z6991,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7228 u82 82),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4738,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5649,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u40 Z2873 40),Z6579,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3861,Z7649,(R u15 Z314 15)⟩,⟨(R u88 Z1161 88),(R Z4949 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2181 106),Z5861,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3068,(R Z6747 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z529 15),Z4140,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1389,(R (R Z5118 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6078,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3223,(R Z6878 u68 68),Z3223,Z3223⟩⟩,⟨⟨Z706,Z4428,Z706,Z706⟩,⟨Z1533,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1533,Z1533⟩,⟨(R u113 Z2634 113),Z6250,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,(R Z7038 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7287 u82 82),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R Z4798 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1983 40),(R (R Z5720 u38 38) u102 102),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2930 49),Z6620,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3884,Z7719,(R u88 Z382 88)⟩,⟨Z1235,Z4990,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5958 u68 68),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3108,(R Z6783 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z576,Z4180,Z576,Z576⟩,⟨(R u84 Z1428 84),(R (R Z5160 u38 38) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2524 49),Z6124,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R Z6905 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4496,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5462,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2701 49),Z6318,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3452,Z7080,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3756,Z7432,(R u1 Z200 1)⟩,⟨Z1032,Z4858,Z1032,Z1032⟩,⟨(R u40 Z2040 40),(R (R Z5791 u38 38) u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2992,Z6700,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4008,Z7763,(R u65 Z447 65)⟩,⟨Z1286,(R (R Z5027 u38 38) u102 102),Z1286,Z1286⟩,⟨Z2326,(R Z5994 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6820 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4271 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1471,(R Z5323 u86 86),Z1471,Z1471⟩,⟨Z2541,Z6159,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z6936,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4590 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R Z5538 u26 26),Z1655,Z1655⟩,⟨Z2753,Z6460,Z2753,Z2753⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7170,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z4704,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),Z5605,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2826 63),Z6556,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3829,Z7603,(R Z273 u38 38)⟩,⟨Z1095,(R (R Z4912 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5824,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3025 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4080,Z7850,(R u106 Z501 106)⟩,⟨Z1355,(R Z5083 u86 86),Z1355,Z1355⟩,⟨(R u106 Z2381 106),Z6032,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3210,(R Z6852 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z685,Z4352,Z685,Z685⟩,⟨Z1508,(R Z5362 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2596 49),(R Z6218 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,Z6999,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z7238 u82 82),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4749,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5660,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2892 88),Z6590,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,Z7658,(R u79 Z331 79)⟩,⟨Z1171,(R (R Z4957 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2203,Z5869,Z2203,Z2203⟩,⟨Z3084,(R (R Z6753 u68 68) u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4153 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1394,(R (R Z5129 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2454,Z6090,Z2454,Z2454⟩,⟨Z3227,(R Z6882 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z711,Z4452,Z711,Z711⟩,⟨Z1542,(R Z5407 u86 86),Z1542,Z1542⟩,⟨Z2647,Z6264,Z2647,Z2647⟩,⟨Z3380,(R Z7049 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R Z7292 u82 82),(R u65 Z126 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4817 u26 26) u38 38) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2016,(R (R Z5724 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6660,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3903,Z7728,(R u1 Z411 1)⟩,⟨(R Z1259 u26 26),Z5001,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2275 108),(R (R Z5962 u68 68) u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3114 108),(R Z6789 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4188,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1433,(R (R Z5164 u38 38) u102 102),Z1433,Z1433⟩,⟨(R u113 Z2528 113),Z6131,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z6911 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5478 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2713 49),Z6342,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3462,Z7107,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3762,Z7442,(R u65 Z221 65)⟩,⟨Z1048,(R (R Z4872 u38 38) u102 102),Z1048,Z1048⟩,⟨(R u40 Z2050 40),(R (R Z5795 u38 38) u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2998,Z6706,Z2998,Z2998⟩⟩,⟨⟨Z455,Z4028,Z7784,Z455⟩,⟨Z1318,Z5035,Z1318,Z1318⟩,⟨Z2341,(R Z6007 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R Z6827 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4290 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R (R (R (R Z5331 u26 26) u38 38) u86 86) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2545 49),(R Z6170 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),Z6944,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4606 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5551 u26 26) u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2777 u38 38),Z6500,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3521,Z7131,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R Z7191 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z790 79),Z4712,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1817,(R (R Z5622 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6562,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3845,Z7637,(R Z295 u102 102)⟩,⟨Z1129,Z4919,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5833,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3049 127),(R Z6737 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4112,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1369,Z5089,Z1369,Z1369⟩,⟨Z2390,Z6043,Z2390,Z2390⟩,⟨Z3214,(R Z6857 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z691,(R (R (R Z4386 u26 26) u38 38) u102 102),Z691,Z691⟩,⟨Z1515,(R Z5369 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2609 49),(R Z6224 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7248 u82 82),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4767,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,(R (R Z5676 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u88 Z2903 88),Z6598,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,Z7687,(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4975 u26 26),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2217 108),Z5883,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3094 u44 44),(R (R Z6758 u68 68) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4160,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1413,Z5137,Z1413,Z1413⟩,⟨(R u108 Z2499 108),Z6098,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3234 63),Z6889,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z716,Z4464,Z716,Z716⟩,⟨Z1549,(R Z5413 u86 86),Z1549,Z1549⟩,⟨(R u84 Z2680 84),Z6282,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3415,Z7056,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7359,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4827,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2027 u104 104),Z5743,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),Z6668,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3980,Z7732,(R u1 Z421 1)⟩,⟨Z1265,Z5008,Z1265,Z1265⟩,⟨(R u108 Z2287 108),(R Z5968 u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3125 63),(R Z6808 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4259 u26 26) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u84 Z1438 84),Z5189,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2532 113),Z6138,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z6916 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4518 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5512 u26 26) u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2732 113),Z6418,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z7112,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3767,Z7458,(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),Z4879,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2105 u42 42),(R (R Z5805 u38 38) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3004,(R Z6713 u68 68),Z3004,Z3004⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4046,Z7796,(R (R Z483 u26 26) u42 42)⟩,⟨Z1326,Z5050,Z1326,Z1326⟩,⟨Z2345,(R Z6015 u68 68),Z2345,Z2345⟩,⟨Z3177,(R Z6835 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R Z4298 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z5340 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2549 49),(R Z6184 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),Z6972,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R (R Z4616 u38 38) u102 102),Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5556 u26 26) u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2790,Z6524,Z2790,Z2790⟩,⟨Z3531,Z7137,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7148,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4636,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5577 u26 26),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6538,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3794,Z7486,Z247⟩,⟨Z1082,Z4894,Z1082,Z1082⟩,⟨(R u106 Z2115 106),(R (R Z5810 u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3009,(R Z6721 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z491,(R Z4059 u86 86),Z7814,Z491⟩,⟨(R Z1336 u82 82),Z5055,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2358,(R Z6022 u68 68),Z2358,Z2358⟩,⟨Z3197,(R Z6840 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z671,(R Z4308 u86 86),Z671,Z671⟩,⟨Z1496,(R Z5350 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2570 113),(R Z6196 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),Z6988,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7200 u82 82),(R u65 Z34 65)⟩,⟨Z810,Z4730,Z810,Z810⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5643,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2855,Z6570,Z2855,Z2855⟩⟩,⟨⟨Z300,Z3858,Z7643,Z300⟩,⟨(R u88 Z1156 88),(R Z4941 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5854,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6744 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4132,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,(R Z5112 u26 26),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6066,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,(R Z6871 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z702,(R Z4418 u26 26),Z702,Z702⟩,⟨Z1529,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2624 113),Z6234,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3342,Z7034,Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z88,Z3670,(R Z7263 u82 82),Z88⟩,⟨Z935,(R Z4791 u86 86),Z935,Z935⟩,⟨(R Z1922 u102 102),Z5706,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2926 49),Z6616,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z353,Z3881,Z7695,Z353⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4986,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2225 108),(R Z5954 u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3100 108),(R Z6778 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z565,Z4174,Z565,Z565⟩,⟨(R u84 Z1425 84),Z5147,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2514 49),Z6112,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z6899,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z721,Z4484,Z721,Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5432,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2691 84),Z6306,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3434,Z7071,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z194,Z3745,Z7423,Z194⟩,⟨Z1025,(R (R Z4850 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5751,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R Z2987 u26 26),Z6692,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4000,Z7745,(R u65 Z437 65)⟩,⟨Z1282,(R (R Z5024 u38 38) u102 102),Z1282,Z1282⟩,⟨Z2303,(R Z5990 u68 68),Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R Z6817 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4267 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1464,(R Z5314 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2537 113),Z6155,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),Z6933,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4548,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1646 88),(R Z5529 u26 26),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2744 113),Z6454,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,Z7119,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,Z7161,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4696,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1785,(R (R Z5599 u38 38) u102 102),Z1785,Z1785⟩,⟨(R u63 Z2815 63),Z6548,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3823,Z7593,(R Z270 u38 38)⟩,⟨Z1086,(R Z4905 u86 86),Z1086,Z1086⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5814 u38 38) u102 102),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3018,(R Z6728 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z498 106),Z4072,Z7841,(R u106 Z498 106)⟩,⟨Z1341,(R Z5077 u86 86),Z1341,Z1341⟩,⟨Z2377,(R Z6027 u68 68),Z2377,Z2377⟩,⟨Z3201,(R Z6847 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z682,Z4327,Z682,Z682⟩,⟨Z1502,(R Z5359 u86 86),Z1502,Z1502⟩,⟨(R Z2593 u82 82),(R Z6210 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3299 127),Z6992,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7229 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4740,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1834 36),Z5650,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2881 u24 24),Z6580,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z317 15),Z3862,Z7650,(R u15 Z317 15)⟩,⟨(R u88 Z1162 88),(R Z4950 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2182 106),Z5863,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3071,(R (R Z6749 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z530 15),Z4142,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1390,Z5123,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6080,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,(R Z6879 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z708,(R (R Z4436 u38 38) u102 102),Z708,Z708⟩,⟨Z1536,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2635 113),Z6254,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R Z7041 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,(R Z7288 u82 82),(R u1 Z101 1)⟩,⟨(R Z941 u20 20),(R (R Z4804 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1989,(R (R Z5721 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z6624,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3885,Z7720,(R u88 Z393 88)⟩,⟨Z1247,Z4991,Z1247,Z1247⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5959 u68 68),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6784 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z579,Z4182,Z579,Z579⟩,⟨(R u84 Z1429 84),(R (R Z5161 u38 38) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2525 113),Z6125,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R Z6906 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4498,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5463,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2705 49),Z6336,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3456,Z7081,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3758,Z7434,(R u1 Z201 1)⟩,⟨Z1038,(R (R Z4868 u38 38) u102 102),Z1038,Z1038⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z5792 u38 38) u102 102),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u106 Z2994 106),Z6702,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4014 u38 38) u102 102),Z7766,(R u65 Z449 65)⟩,⟨Z1287,(R (R Z5028 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2329,(R Z5996 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R Z6821 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1478,(R (R Z5327 u26 26) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z6160,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6937,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4592 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,(R Z5539 u26 26),Z1659,Z1659⟩,⟨Z2768,Z6482,Z2768,Z2768⟩,⟨Z3505,Z7125,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7171,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4706,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),Z5607,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2834 127),Z6558,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3830,Z7628,Z275⟩,⟨Z1096,Z4916,Z1096,Z1096⟩,⟨(R u106 Z2169 106),Z5827,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3035 63),(R Z6733 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z502,(R (R Z4086 u38 38) u102 102),Z7851,Z502⟩,⟨Z1356,(R Z5084 u86 86),Z1356,Z1356⟩,⟨Z2384,(R Z6034 u82 82),Z2384,Z2384⟩,⟨Z3211,(R Z6853 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z688,Z4356,Z688,Z688⟩,⟨Z1509,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R Z6219 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,Z7006,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7244 u82 82),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4752 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),Z5661,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2896,Z6592,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z334 79),Z3868,Z7682,(R u79 Z334 79)⟩,⟨Z1181,(R Z4966 u26 26),Z1181,Z1181⟩,⟨Z2204,Z5870,Z2204,Z2204⟩,⟨Z3086,(R (R Z6754 u68 68) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4154 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1400,Z5134,Z1400,Z1400⟩,⟨(R u40 Z2468 40),Z6092,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3228,(R Z6883 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z712,Z4454,Z712,Z712⟩,⟨Z1545,(R Z5408 u86 86),Z1545,Z1545⟩,⟨(R u36 Z2664 36),Z6270,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3392,(R Z7050 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z7296,(R u65 Z127 65)⟩,⟨(R u84 Z951 84),(R Z4818 u26 26),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2019,Z5730,Z2019,Z2019⟩,⟨(R u113 Z2952 113),Z6662,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3922,Z7729,(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),(R (R Z5003 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5963 u68 68) u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6790 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4255 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u84 Z1434 84),Z5167,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2529 113),Z6132,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R Z6913 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4506,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6344,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,Z7108,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3763,Z7444,(R u65 Z225 65)⟩,⟨Z1064,(R (R Z4873 u38 38) u102 102),Z1064,Z1064⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5802 u38 38) u102 102),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u106 Z3001 106),Z6707,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z459,Z4032,Z7791,Z459⟩,⟨Z1320,Z5042,Z1320,Z1320⟩,⟨Z2342,(R Z6008 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z6829 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4292 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R (R Z5336 u26 26) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2546 49),(R Z6174 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),Z6945,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4608 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5553 u26 26) u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2778 u38 38),Z6504,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3524,Z7133,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7192 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),Z4714,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5623 u38 38) u102 102),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u127 Z2847 127),Z6563,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3847,Z7639,(R (R Z296 u86 86) u102 102)⟩,⟨Z1141,Z4920,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5834,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3050 127),(R Z6738 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z506,Z4116,Z506,Z506⟩,⟨Z1370,(R (R Z5093 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u106 Z2393 106),Z6050,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3216,(R Z6859 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z692,(R (R (R Z4388 u26 26) u38 38) u102 102),Z692,Z692⟩,⟨Z1516,(R Z5370 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z6226 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,Z7025,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7254 u82 82),(R u65 Z66 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4786 u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1912,(R (R Z5677 u38 38) u102 102),Z1912,Z1912⟩,⟨(R Z2906 u104 104),Z6599,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,Z7688,(R u79 Z343 79)⟩,⟨(R u88 Z1216 88),(R Z4976 u26 26),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 Z2218 108),Z5891,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3095 u44 44),(R (R Z6760 u68 68) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1421,(R (R Z5139 u38 38) u102 102),Z1421,Z1421⟩,⟨(R Z2504 u104 104),Z6099,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3235 63),Z6891,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,Z4466,Z717,Z717⟩,⟨(R Z1550 u86 86),(R Z5414 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u84 Z2682 84),Z6286,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3417,Z7058,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3722,Z7360,(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4836,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2028 u104 104),Z5747,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3986 u86 86),Z7735,(R u1 Z423 1)⟩,⟨Z1267,Z5009,Z1267,Z1267⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5970 u68 68),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3127 63),(R Z6812 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4262 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u84 Z1440 84),Z5190,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),Z6917,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4520 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,(R Z5517 u26 26),Z1629,Z1629⟩,⟨(R u113 Z2733 113),Z6436,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,Z7114,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3769,Z7459,(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),Z4880,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2107 u42 42),(R (R Z5806 u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3005 106),(R (R Z6714 u68 68) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4048,Z7804,(R (R Z484 u26 26) u42 42)⟩,⟨Z1327,Z5051,Z1327,Z1327⟩,⟨Z2347,(R Z6016 u68 68),Z2347,Z2347⟩,⟨Z3184,(R Z6836 u68 68),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z658 79),(R Z4300 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,(R Z5341 u86 86),Z1492,Z1492⟩,⟨(R u49 Z2550 49),(R Z6186 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z6973,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4618 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5557 u26 26) u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2800 u102 102),Z6526,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3536,Z7139,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30047 ok30047)
