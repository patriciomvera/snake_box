import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s33211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 13556842570) (lf 57349)) (node (lf 10805813393) (lf 927827290380009496) (lf 10805813393) (lf 10805813393)) (node (lf 8486466154191170060422) (lf 981894682412531770) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724936103172250681444) (lf 738667311682322444) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1188963496839159812) (lf 927848736091652124) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1351112876580175884) (lf 1080983764853276696) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 51132995625029) (lf 1117005965339295822) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329235005) (lf 7231952420594004721684) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 109964250579008) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1116978477548601372) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 891817739512496148) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3350935) (lf 93469628776486) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 7084252365015470014480) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311917) (lf 1135024762163740716) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 8117513249515194957880) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3539325) (lf 14764802140) (lf 1204363)) (node (lf 10773348923200854310916) (lf 136347495268376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416439435) (lf 109964048367680) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712130775) (lf 7231952416195958210572) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624270987) (lf 10939433004) (lf 13624270987) (lf 13624270987)) (node (lf 1581231) (lf 1134992876326191132) (lf 1581231) (lf 1581231)) (node (lf 102762974726248130400632900) (lf 1135043453861691476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153060609606779068) (lf 7969939277134040809492) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1220629) (lf 131954818703472) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1080959575597105196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 12819152934) (lf 778331) (lf 778331)) (node (lf 3522841) (lf 108862791794726) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663780156267462668) (lf 1080943082922672144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 109962840408110) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 7969732104954111623176) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 111063291478076) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1080966172666970136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 8043744292016778559552) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950943288) (lf 108861046964236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321394720907) (lf 95668451049518) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282388627) (lf 7084387479601361141788) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068054) (lf 860285394489851912) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105535) (lf 91270471270436) (lf 2105535) (lf 2105535))) (node (node (lf 3691192343) (lf 136352529055828) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 981886979388424236) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 990896933730746424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 7969840210036866383914) (lf 3260709) (lf 3260709))) (node (node (lf 6936696433977169445004) (lf 900825488254566416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17248559293) (lf 900825490804703286) (lf 17248559293) (lf 17248559293)) (node (lf 16040943823) (lf 7969876220142187741192) (lf 16040943823) (lf 16040943823)) (node (lf 3178841) (lf 111063828348996) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10134560903) (lf 107215269134360) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 136352864600088) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618231379) (lf 131954818023508) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615723) (lf 6789140490831622602772) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745222795) (lf 1135014320695902262) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 927851484870721564) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 846753702135431180) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 9002893903664964468772) (lf 2105597) (lf 2105597))) (node (node (lf 48932092846089) (lf 79167790186512) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393259) (lf 131954818023468) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 13557555274) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 134152364916786) (lf 3457327) (lf 3457327))) (node (node (lf 1319067) (lf 981863889644453904) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 1116992771199762486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986896947) (lf 134149546344456) (lf 7986896947) (lf 7986896947)) (node (lf 3178857) (lf 134153572876356) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155655) (lf 3424633) (lf 9002984000946279481426) (lf 155655)) (node (lf 1581217) (lf 1080949679992307736) (lf 1581217) (lf 1581217)) (node (lf 119310502125705) (lf 9150512904345811009594) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980549875) (lf 6936723446222775697420) (lf 16980549875) (lf 16980549875))) (node (node (lf 13490004101) (lf 1116999920441557020) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 1135043453861691416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 9150548944137946316878) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227422780) (lf 103364025614356) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5570207763) (lf 963877535526600768) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 9150548916650155622428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 990896931314827284) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326217) (lf 7231970444888118886438) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 7895909104260166680592) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696652828) (lf 1135043453861691436) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15503777959) (lf 8117197971152999383048) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 118759604551736) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 1876133) (lf 109962840096792) (lf 1876133) (lf 1876133)) (node (lf 1053962173196812426) (lf 1117002671636545600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781975) (lf 101164465455116) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 131952334995500) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174669969) (lf 783712102706954268) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038939215052822) (lf 9298239994716249522262) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056887) (lf 9002956945263654748180) (lf 1056887) (lf 1056887))) (node (node (lf 10182728842672787832836) (lf 113262784577614) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 109963377033260) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832836769) (lf 909832139498405930) (lf 14832836769) (lf 14832836769)) (node (lf 3473693) (lf 972868785957175334) (lf 3473693) (lf 3473693))) (node (node (lf 121506572230805) (lf 783705505637187600) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 1135017068938100782) (lf 1581247) (lf 1581247)) (node (lf 1126030764498567338) (lf 765686710423339016) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162443) (lf 118759872987196) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 107212048072720) (lf 10000375941) (lf 10000375941)) (node (lf 1368201) (lf 927847081589604376) (lf 1368201) (lf 1368201)) (node (lf 131405532717199) (lf 8855419045659984740416) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905775325369) (lf 7969939272735994298380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 79174300680324) (lf 1080971124630487086) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816619585683) (lf 7896044218846057807900) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882133) (lf 909832137216704520) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023615) (lf 6936804524210208047140) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 981902379597906006) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 109964048203820) (lf 2039993) (lf 2039993)) (node (lf 1876163) (lf 1098983324787834936) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 111062083518506) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 9150449830861283524624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 8855301946572114755638) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 108860778528776) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 945863680867319876) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 138551552344088) (lf 13355835527) (lf 13355835527)) (node (lf 837765199679471754) (lf 981897974504865816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020455122562727954) (lf 1080981571735781462) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 8117306064141126238228) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 927848738104918074) (lf 13892968591) (lf 13892968591)) (node (lf 16443187365) (lf 1080973872201596956) (lf 16443187365) (lf 16443187365)) (node (lf 104576584825608357357961242) (lf 945860934504169484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 8117513238520078680100) (lf 17249018049) (lf 17249018049))) (node (node (lf 84628054252196339615170568) (lf 864770297587499024) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150620029098) (lf 963883575726948396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 1098993770618060882) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 7969840217733447778360) (lf 3277107) (lf 3277107))) (node (node (lf 1269911) (lf 8043744265628499492880) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 8855419040162426601526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662547) (lf 7748299120674179547148) (lf 16443662547) (lf 16443662547)) (node (lf 3342697) (lf 118760544075846) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 14093713490) (lf 1138821)) (node (lf 417827) (lf 102258474057752) (lf 417827) (lf 417827)) (node (lf 972888033719779464) (lf 8043744288718243676218) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1135043461982863588) (lf 6567806579146423091212) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033271307) (lf 100066497314860) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 864776894657429532) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076821) (lf 981902372551442516) (lf 51133264076821) (lf 51133264076821)) (node (lf 139105067049149) (lf 8117450179329202356244) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 9298140883638609985564) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 9932890132) (lf 8389369941) (lf 8389369941)) (node (lf 3178773) (lf 103365233573926) (lf 3178773) (lf 3178773))) (node (node (lf 33537319477269) (lf 9297861653864642740240) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091067) (lf 837765193840148526) (lf 16980091067) (lf 16980091067)) (node (lf 13282196226605860044900) (lf 7231790284410349322248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 134152767569976) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 734172510832263184) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 109963377033240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614413) (lf 8043708263219759530048) (lf 614413) (lf 614413)) (node (lf 2039929) (lf 846753702739410956) (lf 2039929) (lf 2039929))) (node (node (lf 24740957888523) (lf 878301994572759086) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174817425) (lf 9297942725255005323292) (lf 16174817425) (lf 16174817425)) (node (lf 119311441748119) (lf 9298276037806919712880) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007727) (lf 9002983966861419020308) (lf 1007727) (lf 1007727))) (node (node (lf 10182981046450943836164) (lf 1117005970372755534) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331224) (lf 1080963973643681836) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 140752254075040) (lf 909832140035276850) (lf 140752254075040) (lf 140752254075040)) (node (lf 3408159) (lf 11140923430) (lf 3408159) (lf 3408159))) (node (node (lf 103914654638229) (lf 900819990696345616) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 1080959575597416494) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 9002812823478508863496) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 1098981670956892220) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221798021) (lf 1134986279256350736) (lf 13221798021) (lf 13221798021)) (node (lf 1515657) (lf 1080969471201902616) (lf 1515657) (lf 1515657)) (node (lf 130855776895118) (lf 113263120121934) (lf 130855776895118) (lf 130855776895118)) (node (lf 1153058410315284696) (lf 8117540246923703418892) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1171471) (lf 1135014320159031342) (lf 1171471) (lf 1171471)) (node (lf 12416606373) (lf 900825489059872796) (lf 12416606373) (lf 12416606373)) (node (lf 1549304248486510676) (lf 12818907144) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8658067577) (lf 9002839860469435924516) (lf 8658067577) (lf 8658067577))) (node (node (lf 963870385950048390) (lf 1080983770423492698) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94902964506261946789871642) (lf 981890277923356716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892547) (lf 107764958167108) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 11409358890) (lf 3195179) (lf 3195179))) (node (node (lf 270351) (lf 963880281084444688) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 963880283634581558) (lf 1663171) (lf 1663171)) (node (lf 8657969257) (lf 8117513223126915891208) (lf 8657969257) (lf 8657969257)) (node (lf 3490139) (lf 972885278631592004) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7305658333200028598407) (lf 783715955829489692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 117653516222488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 1117012567778066522) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 7231871355800711905300) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035172900632860393480) (lf 981886984287633466) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443220117) (lf 7896134290838605381660) (lf 16443220117) (lf 16443220117)) (node (lf 121510733439131) (lf 105012756545548) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 972867686445547556) (lf 3162371) (lf 3162371))) (node (node (lf 1946378259) (lf 963849490866044944) (lf 1946378259) (lf 1946378259)) (node (lf 1548349) (lf 1135020364117164076) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 14765514844) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 7748515317645549535288) (lf 3506487) (lf 3506487))) (node (node (lf 1564815) (lf 9150666003643397701648) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 9298239977124063477814) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731)) (node (lf 3441009) (lf 7969939306820854759498) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 9003002018643323879512) (lf 1138823)) (node (lf 1466531) (lf 5637505048) (lf 1466531) (lf 1466531)) (node (lf 6107553867) (lf 9150666026733141884986) (lf 6107553867) (lf 6107553867)) (node (lf 7986798679) (lf 93467883945996) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403029131) (lf 13423370284) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 963856087935975452) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 1080983764853276756) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664395965) (lf 108861583835156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013756563) (lf 117661167542358) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418967) (lf 837765192095219756) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353243) (lf 105014367158308) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 882796793409601574) (lf 3326229) (lf 3326229))) (node (node (lf 85835946946058649289785356) (lf 109960826814480) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 864786791604420654) (lf 139101174472861) (lf 139101174472861)) (node (lf 1621361844068098148) (lf 9002677715489687502856) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195205) (lf 9002893916859104002108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 819744752043212816) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1080963973643681816) (lf 15503581351) (lf 15503581351)) (node (lf 565261) (lf 963875879145603136) (lf 565261) (lf 565261)) (node (lf 66528306077785) (lf 8117450174931155845132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3020038157) (lf 109962841055278) (lf 3020038157) (lf 3020038157)) (node (lf 11289668611578869858322) (lf 7896026204447548293148) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 118211661586583) (lf 115461539487826) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 9932963860) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771907383428) (lf 131948912214051) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526455) (lf 109963645501484) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 11946156082) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 6936804527508742930474) (lf 3522847) (lf 3522847))) (node (node (lf 103914386137229) (lf 900822189719633936) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601568) (lf 7084387493895012302902) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 7231970428395444469768) (lf 16175194347) (lf 16175194347)) (node (lf 3408215) (lf 9002902928456405270596) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 10939105304) (lf 2617319431) (lf 2617319431)) (node (lf 25841543503883) (lf 13422460952) (lf 25841543503883) (lf 25841543503883)) (node (lf 647185) (lf 1117005970708299854) (lf 647185) (lf 647185)) (node (lf 1153058410315055288) (lf 120955675049996) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9731956875) (lf 107214598209590) (lf 9731956875) (lf 9731956875)) (node (lf 12685041813) (lf 8043645193033766928412) (lf 12685041813) (lf 12685041813)) (node (lf 16711885015) (lf 860277698176778252) (lf 16711885015) (lf 16711885015)) (node (lf 8658034753) (lf 7748515306650433257508) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759285257) (lf 1135039060579942512) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 113263120072748) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 909835989198389318) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 103366038880306) (lf 3457325) (lf 3457325))) (node (node (lf 778267) (lf 927820693713305616) (lf 778267) (lf 778267)) (node (lf 125907571875973) (lf 1135017069474971702) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986913395) (lf 9002983960264349253640) (lf 7986913395) (lf 7986913395)) (node (lf 3162467) (lf 120959433146436) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9739988966106397196292) (lf 878307490923020316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124849165) (lf 981902372551442456) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 1135043458961997944) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 9002758786880050085908) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731940489) (lf 1116999922454822970) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675520901268) (lf 9298086840443081441308) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1126020867820241098) (lf 860280997248581652) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260675) (lf 11006705700) (lf 3260675) (lf 3260675))) (node (node (lf 6107389979) (lf 1134986279256260624) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 136347495596076) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 852063) (lf 7986815079) (lf 7986815079)) (node (lf 3326265) (lf 107764488110136) (lf 3326265) (lf 3326265))) (node (node (lf 4362346525) (lf 783712100156669976) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 8855301948771138011194) (lf 127007486173319) (lf 127007486173319)) (node (lf 2007157) (lf 6936714439023520940044) (lf 2007157) (lf 2007157)) (node (lf 3178869) (lf 118760812511306) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 134153975529546) (lf 155653)) (node (lf 12953329821) (lf 85767544340504) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 1080973874214862906) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724918087124272316500) (lf 90169349013516) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731907719) (lf 107212853379100) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 1135026961187029016) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 1135020364117213262) (lf 64327672045651) (lf 64327672045651)) (node (lf 14020102025499227619420) (lf 8117396136133673811988) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1543675923) (lf 927848738507571264) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1134992876326518812) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 909832138022010900) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 97867675353126) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 900805697044971536) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1080983764853276716) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 6051162634893771505672) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 115461069619256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3359103) (lf 134155183489116) (lf 1335435)) (node (lf 1315106069256880132) (lf 138546786959384) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1053962173398212802) (lf 963880284305670208) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130743) (lf 7305739392490930634764) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 13086916652) (lf 11476885643) (lf 11476885643)) (node (lf 1433745) (lf 7084333436405832597532) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (node (lf 1139548161054572732) (lf 8117513229723985657876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15944596496403) (lf 136352865214584) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 1135002771930857516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 11140849702) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 111061815083046) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 1116971880478507024) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 981894681607225390) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 90169080578056) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 115461338054716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 109964250185744) (lf 9463472261) (lf 9463472261)) (node (lf 1368229) (lf 1116994970222805016) (lf 1368229) (lf 1368229)) (node (lf 5302214727) (lf 8855401031261475225664) (lf 5302214727) (lf 5302214727)) (node (lf 113643749955258445950812216) (lf 7748542315054057996300) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86321394720901) (lf 107214061338670) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308953267) (lf 900822190524940316) (lf 16308953267) (lf 16308953267)) (node (lf 1108004270018969750) (lf 860288693024784392) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056439) (lf 7969759141945038684196) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 138549404860500) (lf 5838675991) (lf 5838675991)) (node (lf 16711622839) (lf 1080966172666970156) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 105015709335608) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 103365502009386) (lf 3309861) (lf 3309861))) (node (node (lf 8117288054694580748428) (lf 7600923328666862616592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 7600923349557583544374) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943791) (lf 882780300735184904) (lf 16040943791) (lf 16040943791)) (node (lf 3277145) (lf 9002920942854914785348) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208302727) (lf 13423370264) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 138551887888408) (lf 102816082649227) (lf 102816082649227)) (node (lf 47834460741651) (lf 136352864600148) (lf 47834460741651) (lf 47834460741651)) (node (lf 8389615707) (lf 7231862348601457147924) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706443) (lf 864793393975787578) (lf 13892706443) (lf 13892706443)) (node (lf 12685090965) (lf 109961632448540) (lf 12685090965) (lf 12685090965)) (node (lf 51133398278219) (lf 882810539720867852) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050817) (lf 108862657576996) (lf 17249050817) (lf 17249050817))) (node (node (lf 84626873552489231146975240) (lf 783705503086870544) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 136352864600108) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 13556768842) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 7231970454783723536440) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 1080943082922999824) (lf 1319063) (lf 1319063)) (node (lf 125357547602052) (lf 1135007169977679926) (lf 125357547602052) (lf 125357547602052)) (node (lf 7718199347) (lf 6051198665889813790732) (lf 7718199347) (lf 7718199347)) (node (lf 3211625) (lf 111063962566726) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 990907373722501202) (lf 155659)) (node (lf 303139) (lf 1116978477548142616) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 9298086856935755857978) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980582645) (lf 7969741114352389636108) (lf 16980582645) (lf 16980582645))) (node (node (lf 13490069641) (lf 1134996726765027356) (lf 13490069641) (lf 13490069641)) (node (lf 11142328850567594852366) (lf 783712100156801052) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 9298122896727891165262) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020088513050675216444) (lf 9002857866071852417044) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5570453523) (lf 981891934036115520) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 9298122869240100470812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 990873288258060308) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 7305757421183091310630) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 8043483056850111528976) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 7084369475098456277038) (lf 12953559227) (lf 12953559227)) (node (lf 1108016365720617126) (lf 76974940848136) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408193) (lf 120958627840056) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 95663149137944) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 1135017070146060352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 7231970430594467725324) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 136350381572140) (lf 1155085) (lf 1155085)) (node (lf 1581201) (lf 7895990175650529263644) (lf 1581201) (lf 1581201)) (node (lf 103367511432038389123694614) (lf 9298276023513268551766) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056879) (lf 8117540251321749930004) (lf 1056879) (lf 1056879))) (node (node (lf 83418980732527781374738436) (lf 963883583041880142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023607) (lf 927841584031383596) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248755873) (lf 990896932791222314) (lf 17248755873) (lf 17248755873)) (node (lf 3490077) (lf 118758396592166) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 9150368766067990708240) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 927837186387722286) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 93467615510536) (lf 1957999) (lf 1957999)) (node (lf 3490125) (lf 9002983988851651575868) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 1080953530431176720) (lf 11074117765) (lf 11074117765)) (node (lf 1515685) (lf 105558753935384) (lf 1515685) (lf 1515685)) (node (lf 131405532684431) (lf 9150666030031676768320) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303956283609) (lf 8117513225325939146764) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771571798154) (lf 1116988376039227438) (lf 85771571798154) (lf 85771571798154)) (node (lf 133603213631667) (lf 8855274910680699322396) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106603545) (lf 945860934235734024) (lf 48934106603545) (lf 48934106603545)) (node (lf 1958079) (lf 7969822192339821985828) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 1080981571400237142) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 927847081589604396) (lf 16711688377) (lf 16711688377)) (node (lf 1876131) (lf 882810542942093372) (lf 1876131) (lf 1876131)) (node (lf 3260711) (lf 115460130095146) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 9298023783451228373008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 9298023804341949300790) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 909801898499457032) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 115461874925636) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 85764860043292) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 1080977167783411736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222074355730) (lf 1117010368754810966) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 738671709728833556) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187857) (lf 102265520816186) (lf 1187857) (lf 1187857)) (node (lf 16443187349) (lf 1117002669220626460) (lf 16443187349) (lf 16443187349)) (node (lf 104576584825608357357895706) (lf 972882532268441612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105585) (lf 945846088681275428) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210760) (lf 109960826650640) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029082) (lf 981897974504865836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 990910678095855704) (lf 7852564517) (lf 7852564517)) (node (lf 3326259) (lf 846777891995222072) (lf 3326259) (lf 3326259))) (node (node (lf 1269903) (lf 8855401004873196158992) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 9150566945342316298294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443662515) (lf 8117234002149041668108) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 120959567364166) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1098993765584797778) (lf 1204357)) (node (lf 1351843) (lf 105557411594264) (lf 1351843) (lf 1351843)) (node (lf 118760746303624) (lf 9298122885732774887482) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023543) (lf 6789167508031340363788) (lf 2023543) (lf 2023543))) (node (node (lf 2885902347) (lf 102265520603180) (lf 2885902347) (lf 2885902347)) (node (lf 16040452267) (lf 109961632120860) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610181) (lf 1080981565829988436) (lf 64327403610181) (lf 64327403610181)) (node (lf 141304224719069) (lf 882786897804951572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 1135014321366990912) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9150666010240467468316) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 1098983322371915796) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 9002857875967457067046) (lf 3195157) (lf 3195157))) (node (node (lf 33537050976269) (lf 819734300642869264) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 8043618181331607306286) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621357445551800420) (lf 7748299118475156291592) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522881) (lf 7453367414664683094076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 89619861700624) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 927841584031383576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241738821) (lf 8855365002464456196160) (lf 6241738821) (lf 6241738821)) (node (lf 66528440393833) (lf 103363488743436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946263563) (lf 837765199141748782) (lf 1946263563) (lf 1946263563)) (node (lf 131954281660560) (lf 7084369465202851627036) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415303) (lf 105015306608690) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007711) (lf 990873288862040084) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046451145187332) (lf 1135020368882270286) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1405189058732695606) (lf 1116992771199516716) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 17181671584) (lf 990896933328093234) (lf 17181671584) (lf 17181671584)) (node (lf 3440927) (lf 134151559610406) (lf 3440927) (lf 3440927))) (node (node (lf 121506840682645) (lf 9150404794865009737744) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806208975238779568160) (lf 1116988373153251374) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584210991) (lf 6936804508817045258248) (lf 7584210991) (lf 7584210991)) (node (lf 3342675) (lf 134153036005436) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7231862348606289805445) (lf 1134996725959720976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166211170440) (lf 1116998268757737496) (lf 101166211170440) (lf 101166211170440)) (node (lf 130855776862350) (lf 963883583377424462) (lf 130855776862350) (lf 130855776862350)) (node (lf 1153058410315284664) (lf 972854492306014220) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154255887) (lf 878307492667850806) (lf 3154255887) (lf 3154255887)) (node (lf 12416606357) (lf 7600923335263932383260) (lf 12416606357) (lf 12416606357)) (node (lf 1549287205854937112) (lf 9127583752) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 8658067569) (lf 7231970443788607258660) (lf 8658067569) (lf 8658067569))) (node (node (lf 13745439023113) (lf 1117012567442522202) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 1080969471201902636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892515) (lf 13154902084) (lf 1892515) (lf 1892515)) (node (lf 3375405) (lf 134151828045866) (lf 3375405) (lf 3375405))) (node (node (lf 778273) (lf 981894679593959440) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 981894682144096310) (lf 1728707) (lf 1728707)) (node (lf 1657395039200723048) (lf 115457848393736) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539291) (lf 118760409858116) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 131948912214040) (lf 33538124898341) (lf 33538124898341)) (node (lf 981902380672499858) (lf 1135026966287581274) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 7748380189865518874644) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956877) (lf 1080966176089964602) (lf 9731956877) (lf 9731956877)) (node (lf 16443023509) (lf 8043708243428550230044) (lf 16443023509) (lf 16443023509)) (node (lf 138003542139083) (lf 12818939916) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 118758262374436) (lf 3187075) (lf 3187075))) (node (node (lf 1946378251) (lf 981863889643962384) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026797) (lf 117653516222508) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369543845) (lf 14764728412) (lf 15369543845) (lf 15369543845)) (node (lf 3211577) (lf 7969876246530466807864) (lf 3211577) (lf 3211577))) (node (node (lf 855771900466610318) (lf 9298239956233342550032) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 127008023060679) (lf 900825491073138746) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846315699) (lf 6125057699778824273932) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 8117513259410799607882) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 14496366680) (lf 1204359)) (node (lf 1351717) (lf 117653515894808) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 9298239979323086733370) (lf 7181295691) (lf 7181295691)) (node (lf 7986667575) (lf 9002776796880513089548) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 113254932512803) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 981870486713892892) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 1135026961187029076) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609606975708) (lf 7748542319452104507412) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161240211) (lf 119860190535770) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 927837185984806956) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 11006369828) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 107763280150566) (lf 3375385) (lf 3375385))) (node (node (lf 85837127537679366701088780) (lf 927820693310373904) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 9150449847353957941294) (lf 16980091037) (lf 16980091037)) (node (lf 1925227) (lf 6272631650169745866760) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 108864268189756) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 878301992559493136) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 1135007169977434136) (lf 12282290311) (lf 12282290311)) (node (lf 761869) (lf 1080969471202066496) (lf 761869) (lf 761869)) (node (lf 66528306077753) (lf 882782499758440460) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 24740957888517) (lf 109964250431534) (lf 24740957888517) (lf 24740957888517)) (node (lf 11289920813158002606098) (lf 8855256896282189807644) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116066455) (lf 1564767) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 1098959680724336660) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 131952334995540) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 927843783054671916) (lf 1515703) (lf 1515703)) (node (lf 942183) (lf 1098983324385181746) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 7231952432688632627242) (lf 3178789) (lf 3178789))) (node (node (lf 121506572181645) (lf 837748701165731856) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 900822192269770806) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 8117414143935113560072) (lf 16175194343) (lf 16175194343)) (node (lf 3424599) (lf 7748542345840383574084) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 95668450738200) (lf 4764803079) (lf 4764803079)) (node (lf 32438747488267) (lf 117661166649368) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583948817) (lf 1135020369217814606) (lf 7583948817) (lf 7583948817)) (node (lf 1153058410180837560) (lf 9003001976861882023948) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9731956871) (lf 963877534855512118) (lf 9731956871) (lf 9731956871)) (node (lf 16443220147) (lf 8855301932278463594524) (lf 16443220147) (lf 16443220147)) (node (lf 136903762043081) (lf 860280996711710732) (lf 136903762043081) (lf 136903762043081)) (node (lf 8657969217) (lf 7969876235535350530084) (lf 8657969217) (lf 8657969217))) (node (node (lf 48929945329673) (lf 1135043456478969976) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648923) (lf 13422460972) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 990900782491205702) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 107764085456946) (lf 3506477) (lf 3506477))) (node (node (lf 778263) (lf 7896134284241535614992) (lf 778263) (lf 778263)) (node (lf 125357748953282) (lf 9150512902146787754038) (lf 125357748953282) (lf 125357748953282)) (node (lf 8255348851) (lf 120955406614536) (lf 8255348851) (lf 8255348851)) (node (lf 3195235) (lf 9003002007648207601732) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1188959098322862084) (lf 109961632047132) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11068316684945203691532) (lf 1080981565829988376) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933972369477) (lf 963883575726997582) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846119099) (lf 7231889370199221420052) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715085) (lf 1135009371618508858) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476094877844) (lf 963856087936303132) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 990912328639266970) (lf 860285395295158292) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3285391) (lf 1098968476817358884) (lf 3285391) (lf 3285391))) (node (node (lf 10537361555) (lf 702640709660016656) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 138546787287084) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 134153237332072) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 9002893914660080746552) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 819740897712504856) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 9150449853951027707962) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727597867123) (lf 7231862344203410636812) (lf 68727597867123) (lf 68727597867123)) (node (lf 3195253) (lf 9002983996548232970314) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 8117540285406610391122) (lf 286725)) (node (lf 1319069) (lf 963856087935844376) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 1117002671233892410) (lf 119310502125765) (lf 119310502125765)) (node (lf 13724936101522781798484) (lf 9002749775282748817420) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13490004103) (lf 963877533110681628) (lf 13490004103) (lf 13490004103)) (node (lf 25841409253391) (lf 1117024657037197336) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 8043744299713359953998) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227619388) (lf 101165002326036) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1812111379) (lf 107215269298240) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 8043744272225569259548) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 945860935041040404) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 6936804525309719674918) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 7600761199080276983824) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 1117024657037197356) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 6936606350433440595976) (lf 16577781959) (lf 16577781959)) (node (lf 3277117) (lf 9002956965054864048184) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597579) (lf 3383707) (lf 16375513192) (lf 1597579)) (node (lf 10773348923200854310916) (lf 819750793317302296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982089117834) (lf 981894682815184960) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880279) (lf 7748461250260765179916) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 117658683621420) (lf 13624369291) (lf 13624369291)) (node (lf 1974447) (lf 900815593455075356) (lf 1974447) (lf 1974447)) (node (lf 48934106587207) (lf 9150566962934502342742) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609204125884) (lf 945837292588253204) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 15944596496389) (lf 138551888207996) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 837769590141796396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 846770194809847850) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 115459861659686) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 1134986279256424464) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 1080973873409556526) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 91268592222216) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 9002956967253887303740) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 927848735286345744) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 1135009369000722456) (lf 12416508069) (lf 12416508069)) (node (lf 131405532717255) (lf 9150548936441364922432) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445145505848) (lf 111060070252556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 702640716170477700) (lf 963865988708352046) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824083) (lf 7600896313666168111132) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 860290892048072712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056431) (lf 93469494558756) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 138551552344148) (lf 5838921751) (lf 5838921751)) (node (lf 1581241) (lf 1116994970222805036) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 12819300408) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 107763548586026) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615939732) (lf 7896071233846752313360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 864791189650931766) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 107761266884616) (lf 16040911055) (lf 16040911055)) (node (lf 3293529) (lf 7969939303522319876164) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355786375) (lf 136352529055768) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 113255335444504) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222141603906) (lf 138551887888468) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615675) (lf 7748371182666264117268) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222791) (lf 109963645575226) (lf 11745222791) (lf 11745222791)) (node (lf 16443220153) (lf 963880281889751068) (lf 16443220153) (lf 16443220153)) (node (lf 50033349713947) (lf 891817738975625228) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018097) (lf 111061680865316) (lf 17249018097) (lf 17249018097))) (node (node (lf 84628054144109948558278664) (lf 819734300642705424) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 138001260109995) (lf 138551887888428) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 14094426194) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 7305757431078695960632) (lf 3522863) (lf 3522863))) (node (node (lf 1319055) (lf 1116971880478834704) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 8043744286519220420662) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 6124985642184786214924) (lf 16577896691) (lf 16577896691)) (node (lf 3260777) (lf 115462009143366) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 120960372670546) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1134992876326060056) (lf 319523) (lf 319523)) (node (lf 118760746303684) (lf 1080966172667183162) (lf 118760746303684) (lf 118760746303684)) (node (lf 16712114405) (lf 91268860657676) (lf 16712114405) (lf 16712114405))) (node (node (lf 900799099506311300) (lf 1135014318951071772) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 819740897712635932) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076869) (lf 9150666037728258162766) (lf 51133264076869) (lf 51133264076869)) (node (lf 14020102025498824769596) (lf 7748515297854340235284) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 8855419025868775440412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 105013293416468) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 7748479278952925855782) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 8855139796094808195088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 7896026214343152943150) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642343) (lf 9002641686692668473352) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 9003002001051137835064) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1116988373152940056) (lf 1368103) (lf 1368103)) (node (lf 614469) (lf 927847081992372288) (lf 614469) (lf 614469)) (node (lf 16577650871) (lf 7969840193544191967244) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559947) (lf 138549404860460) (lf 15944059559947) (lf 15944059559947)) (node (lf 1974465) (lf 8855220867485170778140) (lf 1974465) (lf 1974465)) (node (lf 119311441748167) (lf 9150666044325327929434) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 972858890352525332) (lf 1056863) (lf 1056863))) (node (node (lf 10182981046451145187346) (lf 981897981551394894) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279136281) (lf 100061195714604) (lf 66524279136281) (lf 66524279136281)) (node (lf 17181671640) (lf 12819185706) (lf 17181671640) (lf 17181671640)) (node (lf 3522845) (lf 9002983976757023670310) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230797) (lf 9297942718657935556624) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 9150512897748741242926) (lf 1564855) (lf 1564855)) (node (lf 7584211051) (lf 7748434226463977652232) (lf 7584211051) (lf 7584211051)) (node (lf 3162451) (lf 120958896275516) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221601413) (lf 1080971122617221136) (lf 13221601413) (lf 13221601413)) (node (lf 1351817) (lf 963875879145439256) (lf 1351817) (lf 1351817)) (node (lf 130855776895174) (lf 9298239982621621616704) (lf 130855776895174) (lf 130855776895174)) (node (lf 136905641107641) (lf 115458116829196) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85771370446980) (lf 1116999921649516590) (lf 85771370446980) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 9150422815860589019164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882073) (lf 990896930509520904) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058960071049406) (lf 828752498369429540) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14429642887) (lf 1117010368419266646) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 105558753935404) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 12819333180) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 118758665027626) (lf 3309863) (lf 3309863))) (node (node (lf 270363) (lf 927851484065415184) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 927851486615552054) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 111059801817096) (lf 1974385) (lf 1974385)) (node (lf 3440987) (lf 9002956971651933814852) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355901063) (lf 89620667007004) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981793255562) (lf 1117005965339246616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361377491) (lf 1135024767264325718) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 90169885884436) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973577) (lf 107214866645050) (lf 1140973577) (lf 1140973577)) (node (lf 12684927125) (lf 1135017067730141212) (lf 12684927125) (lf 12684927125)) (node (lf 121510733439179) (lf 990896930777956364) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952513) (lf 115459727441956) (lf 17248952513) (lf 17248952513))) (node (node (lf 84628054252200188107194376) (lf 927820693310210064) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150619963546) (lf 1080977167783411756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 14496292952) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 103366441533496) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 9298122862643030704144) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 9298140897932261146678) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577880275) (lf 666609717644263436) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 13288407110) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 134154512400466) (lf 1335429)) (node (lf 1368227) (lf 13422133272) (lf 1368227) (lf 1368227)) (node (lf 118760746287240) (lf 8855419042361449857082) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121147479) (lf 6936741460621285212172) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033517067) (lf 105564055535660) (lf 5033517067) (lf 5033517067)) (node (lf 11745419407) (lf 927827290380140572) (lf 11745419407) (lf 11745419407)) (node (lf 48933972254741) (lf 1117010363385823316) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224719037) (lf 107762072190996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013723795) (lf 113263121031246) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9298239962830412316700) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 882810541331480612) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277077) (lf 7748515307749944885286) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 837748699420786704) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 8855274920576303972398) (lf 12953559197) (lf 12953559197)) (node (lf 1621361843598311524) (lf 7969660047360073564168) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3547567) (lf 8117450201319434911804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 100061195714584) (lf 12282355879) (lf 12282355879)) (node (lf 5033730061) (lf 9150512907644345892928) (lf 5033730061) (lf 5033730061)) (node (lf 66528440295513) (lf 7748515293456293724172) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 24740957921293) (lf 878304193596047406) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 900819991501651996) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 105015709261880) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 120956211920916) (lf 974959) (lf 974959))) (node (node (lf 10537312403) (lf 117660831105108) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058262908952) (lf 1135007169977434156) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 17181638816) (lf 105015306682418) (lf 17181638816) (lf 17181638816)) (node (lf 3473695) (lf 6936777505910978658346) (lf 3473695) (lf 3473695))) (node (node (lf 103914654638221) (lf 9297978747454954586128) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601592) (lf 1135002771931168814) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960527) (lf 7969822176946659196936) (lf 7449960527) (lf 7449960527)) (node (lf 3375445) (lf 891820485338775620) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 1134986279256612880) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1135012667535654936) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 981897981886939214) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9445854497302812229816) (lf 118756651761676) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5301739535) (lf 109964250497078) (lf 5301739535) (lf 5301739535)) (node (lf 16443187379) (lf 864776895999770652) (lf 16443187379) (lf 16443187379)) (node (lf 12691900403601495457816) (lf 1098983321566609416) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 8658067521) (lf 7969840206738331500580) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759301641) (lf 1135026965952036954) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 1116998268757737516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 13154115652) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 6936804531906789441586) (lf 3391789) (lf 3391789))) (node (node (lf 221207) (lf 1117002668415320080) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 1080973873946427446) (lf 1613893) (lf 1613893)) (node (lf 17181843694) (lf 9002956938666584981512) (lf 17181843694) (lf 17181843694)) (node (lf 3318163) (lf 9002983993249698086980) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 837759151358033948) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 136347495596056) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089988771729391762) (lf 1117024662405972080) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 7969741118750436147220) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956873) (lf 1080971125435793466) (lf 9731956873) (lf 9731956873)) (node (lf 846777896962130068) (lf 8855364982673246896156) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 121510733373595) (lf 9396019212) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 9002983975657512042532) (lf 3195139) (lf 3195139))) (node (node (lf 3959660571) (lf 1080943082922508304) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 119852807913516) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155788124324) (lf 1098999268176199772) (lf 134155788124324) (lf 134155788124324)) (node (lf 3277113) (lf 8117450199120411656248) (lf 3277113) (lf 3277113))) (node (node (lf 2214830105) (lf 9298275985030361579536) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 7600923351756606799930) (lf 127008023109831) (lf 127008023109831)) (node (lf 16309182643) (lf 6272631652368769122316) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 115462277578826) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1098997064119681112) (lf 1335431)) (node (lf 1315075282931302404) (lf 119852807585816) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99740291233317385788735498) (lf 9298276008120105762874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130803) (lf 6936777489418304241676) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624254603) (lf 113260637044780) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 1080949679992438812) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 1117024657037197396) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153060609606975676) (lf 111060607123476) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161436819) (lf 119860190797914) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 95663149137964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 12819136548) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 9002893904764476096550) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 79170474704912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 9298023799943902789678) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7181262891) (lf 6789140484234552836104) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 8117477222917199183932) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 837759150552727568) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 864793387331960856) (lf 15503646887) (lf 15503646887)) (node (lf 6241689613) (lf 1116998268757901376) (lf 6241689613) (lf 6241689613)) (node (lf 66528305946681) (lf 107761535320076) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3020136461) (lf 927837191689322542) (lf 3020136461) (lf 3020136461)) (node (lf 11289920815357025861650) (lf 9150404801462079504412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108004270019068102) (lf 860264503768612872) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105591) (lf 134150351650836) (lf 2105591) (lf 2105591))) (node (node (lf 1677910035) (lf 131948912214083) (lf 1677910035) (lf 1677910035)) (node (lf 16711622839) (lf 102260219002924) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 882810542673657912) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 7969822195638356869162) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730837) (lf 9150422809263519252496) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559225) (lf 7896044233139708969014) (lf 12953559225) (lf 12953559225)) (node (lf 16175194319) (lf 103363220307976) (lf 16175194319) (lf 16175194319)) (node (lf 3490135) (lf 7969903274725300846660) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 107214597963800) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 119860189937688) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 925713) (lf 117661166649428) (lf 925713) (lf 925713)) (node (lf 2056315) (lf 9396092940) (lf 2056315) (lf 2056315))) (node (node (lf 11745239183) (lf 981891933365026870) (lf 11745239183) (lf 11745239183)) (node (lf 12013838485) (lf 9150449837458353291292) (lf 12013838485) (lf 12013838485)) (node (lf 16711885001) (lf 860285394758287372) (lf 16711885001) (lf 16711885001)) (node (lf 17249050873) (lf 8117450188125295378468) (lf 17249050873) (lf 17249050873))) (node (node (lf 48932092846101) (lf 1135043458626453624) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393267) (lf 117661166649388) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 13289119814) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 108863597101106) (lf 3359023) (lf 3359023))) (node (node (lf 516111) (lf 9150512881256066826256) (lf 516111) (lf 516111)) (node (lf 109964384813188) (lf 9298086854736732602422) (lf 109964384813188) (lf 109964384813188)) (node (lf 7852679251) (lf 9003001974662858768392) (lf 7852679251) (lf 7852679251)) (node (lf 3309923) (lf 13154189380) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1188963496369373188) (lf 109961632309276) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1351112876580225060) (lf 1117010363385823256) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 64327403610195) (lf 981897974504915022) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298289549712696230074) (lf 93468420816916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715081) (lf 1135014320964337722) (lf 10805715081) (lf 10805715081)) (node (lf 1098981675118133396) (lf 981870486714220572) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1126020867820241050) (lf 860288693830090772) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293443) (lf 134151425392676) (lf 3293443) (lf 3293443))) (node (node (lf 10537361547) (lf 6420169578360718196752) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 1080981565829988396) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 16376127604) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 108863999754296) (lf 3391803) (lf 3391803))) (node (node (lf 4362346521) (lf 864776894657298456) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 9298023806540972556346) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528306159701) (lf 7305649320498383061004) (lf 66528306159701) (lf 66528306159701)) (node (lf 3277173) (lf 120959835799626) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 118761349382226) (lf 90119)) (node (lf 1319057) (lf 981870486713761816) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 1135017069743407162) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712114419) (lf 6272640659568023879692) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731907717) (lf 1080971123422527516) (lf 9731907717) (lf 9731907717)) (node (lf 11142112669538808283150) (lf 1135039055815114776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158341) (lf 8855401038958056620110) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658288700) (lf 9002839851673342902292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422724115) (lf 963875884313002048) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 8855401011470265925660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605909) (lf 972882532805312532) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293449) (lf 101166210285606) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 702640712344371216) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227884572) (lf 1135039055815114796) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16577781927) (lf 7231754255613330292744) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 972878681561825336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 1351813) (lf 864786790262095896) (lf 1351813) (lf 1351813)) (node (lf 1053955576127045770) (lf 1080973874617516096) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880247) (lf 8117396131735627300876) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 119857706909740) (lf 13624500363) (lf 13624500363)) (node (lf 12953444497) (lf 7600842270470639566876) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038939215151126) (lf 9298140915524447191126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056891) (lf 115458653700116) (lf 1056891) (lf 1056891))) (node (node (lf 46731190542357) (lf 138551888470140) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 864791188308672556) (lf 1515577) (lf 1515577)) (node (lf 17248788697) (lf 882810541734133802) (lf 17248788697) (lf 17248788697)) (node (lf 3440925) (lf 9002956955159259398182) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186389) (lf 6862972500923845558288) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 1117002670428586030) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 7231889363602151653384) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 972880880585080892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221568645) (lf 89619862028304) (lf 13221568645) (lf 13221568645)) (node (lf 1515687) (lf 109964048203800) (lf 1515687) (lf 1515687)) (node (lf 113813078204559) (lf 9298122889031309770816) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775554777) (lf 9002920912068589207564) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 702640716170477700) (lf 1080959579020197934) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308986035) (lf 837755298235498524) (lf 16308986035) (lf 16308986035)) (node (lf 1777753) (lf 882810539452432392) (lf 1777753) (lf 1777753)) (node (lf 2023663) (lf 97867541135396) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 981902377450422358) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 1135009369000722476) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 12348809272) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 108863060230186) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939724) (lf 8855301925681393827856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 8043645207327418089526) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 9002893888271801679880) (lf 16040911023) (lf 16040911023)) (node (lf 3342681) (lf 8117513256112264724548) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11208351879) (lf 138549404860440) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 963883575726948376) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438002440724053245970) (lf 981902379933450326) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255266875) (lf 7969732111551181389844) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892706439) (lf 109964250529850) (lf 13892706439) (lf 13892706439)) (node (lf 12416491669) (lf 981894680399265820) (lf 12416491669) (lf 12416491669)) (node (lf 67626072694811) (lf 909832137485139980) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 7969939285930133831716) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107210772) (lf 837748699420622864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7010609527555859234970) (lf 113255335444524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 14093639762) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 7453331383668640809016) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 1134986279256752144) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 8855401025763917086774) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846332147) (lf 7231790286609372577804) (lf 16846332147) (lf 16846332147)) (node (lf 3309929) (lf 972886378143219782) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 9003002015344788996178) (lf 1106053)) (node (lf 352291) (lf 100059182366744) (lf 352291) (lf 352291)) (node (lf 110514207752328) (lf 1135009369000935482) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980549861) (lf 9002758782482003574796) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885787659) (lf 95668450738220) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 837755296490553372) (lf 11745452199) (lf 11745452199)) (node (lf 64327672078421) (lf 9298276019115222040654) (lf 64327672078421) (lf 64327672078421)) (node (lf 139105067245789) (lf 7969876226739257507860) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10403094675) (lf 1116999922857476160) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 9150566931048665137180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 12819005460) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490065) (lf 7969840207837843128358) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 9150287701274697891856) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9150404811357684154414) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642341) (lf 6051198663690790535176) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473729) (lf 12348883000) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 10939293740) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109418018) (lf 837769590141796376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 761931) (lf 7896134310629814681664) (lf 761931) (lf 761931)) (node (lf 9150697582724241866934) (lf 8117414146134136815628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140957195) (lf 819750800632234030) (lf 1140957195) (lf 1140957195)) (node (lf 1974417) (lf 9150368772665060474908) (lf 1974417) (lf 1974417)) (node (lf 135804250415315) (lf 9298276025712291807322) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 118757188632596) (lf 1007735) (lf 1007735))) (node (node (lf 10182981044251920580612) (lf 1080977173353726030) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 963870381587218476) (lf 66524816023577) (lf 66524816023577)) (node (lf 14765719712) (lf 1098983323848310826) (lf 14765719712) (lf 14765719712)) (node (lf 3359007) (lf 120957419880486) (lf 3359007) (lf 3359007))) (node (node (lf 88521223348365) (lf 7084369458605781860368) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 963865983540953134) (lf 1564847) (lf 1564847)) (node (lf 7584211047) (lf 97865662087176) (lf 7584211047) (lf 7584211047)) (node (lf 3195219) (lf 12617318460) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221666949) (lf 1116999919636250640) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 981890277923356696) (lf 12416491657) (lf 12416491657)) (node (lf 113813011087502) (lf 9298276011418640646208) (lf 113813011087502) (lf 113813011087502)) (node (lf 141303956054201) (lf 9002956940865608237068) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85771571798148) (lf 1135002774548742190) (lf 85771571798148) (lf 85771571798148)) (node (lf 12685090995) (lf 9297996768450533867548) (lf 12685090995) (lf 12685090995)) (node (lf 66526426865689) (lf 105012488110088) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105473) (lf 101166076067876) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 1135024766928781398) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 963875879145439276) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 12617244732) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 120957688315946) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 109960827142160) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 109963377279030) (lf 1630403) (lf 1630403)) (node (lf 7584211049) (lf 9002920909869565952008) (lf 7584211049) (lf 7584211049)) (node (lf 3473755) (lf 8117540277710028996676) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13356032135) (lf 85766403620892) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 1135020364117164056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 1080983770759037018) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 9002749779680795328532) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140957193) (lf 963872585778118714) (lf 1140957193) (lf 1140957193)) (node (lf 16443220133) (lf 927827290783072284) (lf 16443220133) (lf 16443220133)) (node (lf 138003542139091) (lf 990868890211549196) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105537) (lf 9002956954059747770404) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 79170474541072) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1117005965339246636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 120959097700444) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 9002857885863061717048) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 9150666024534118629430) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243)) (node (lf 3408241) (lf 134153707094086) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 120960775323736) (lf 1597573)) (node (lf 1400995) (lf 113254932512792) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 7969759128750899150860) (lf 8121147447) (lf 8121147447))) (node (node (lf 9597722763) (lf 13423108140) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 85767544471580) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610133) (lf 1135024762163740756) (lf 64327403610133) (lf 64327403610133)) (node (lf 141304224522429) (lf 9002893894868871446548) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161207443) (lf 13423370324) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 9298275991627431346204) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 909832139095752740) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 7969876236634862157862) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569869) (lf 864770297587662864) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980123837) (lf 900825490267832366) (lf 16980123837) (lf 16980123837)) (node (lf 1621361844068098150) (lf 81372987424776) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178821) (lf 107764756545596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 878297594512916496) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 981884780365135896) (lf 11745419399) (lf 11745419399)) (node (lf 761925) (lf 9298086860234290741312) (lf 761925) (lf 761925)) (node (lf 66528440295481) (lf 7969876222341210996748) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946296333) (lf 864786796906020910) (lf 1946296333) (lf 1946296333)) (node (lf 32439284424723) (lf 819740899725983772) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804250415255) (lf 105015977697340) (lf 135804250415255) (lf 135804250415255)) (node (lf 974943) (lf 9003001981259928535060) (lf 974943) (lf 974943))) (node (node (lf 10537312389) (lf 119859854393428) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058732695576) (lf 864793387331960876) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 843877) (lf 12819251250) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 97867943788586) (lf 3490079) (lf 3490079))) (node (node (lf 121506840682637) (lf 7084387473004291375120) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 9150666020136072118318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449731119) (lf 101164197019656) (lf 7449731119) (lf 7449731119)) (node (lf 3359063) (lf 108864805060676) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006706695) (lf 1135014318145765392) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 113263120072728) (lf 32438747504683) (lf 32438747504683)) (node (lf 925775) (lf 1080977173689270350) (lf 925775) (lf 925775)) (node (lf 1121531563521802424) (lf 9002983962463372509196) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5301985295) (lf 927848737836482614) (lf 5301985295) (lf 5301985295)) (node (lf 12685041829) (lf 7896071240443822080028) (lf 12685041829) (lf 12685041829)) (node (lf 14564384969) (lf 860268902083624972) (lf 14564384969) (lf 14564384969)) (node (lf 8658034801) (lf 103365099356196) (lf 8658034801) (lf 8658034801))) (node (node (lf 31338296188949) (lf 1117024662070427760) (lf 31338296188949) (lf 31338296188949)) (node (lf 94905178124558541550600218) (lf 1135012667535654956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 1098986074036666436) (lf 1925315) (lf 1925315)) (node (lf 3440941) (lf 101167015591986) (lf 3440941) (lf 3440941))) (node (node (lf 221199) (lf 1135017066924834832) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 1117002670965456950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990771) (lf 118756383326216) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 990899677141106756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271621) (lf 864780749122306076) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538124898317) (lf 138546787287064) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970752647314) (lf 1135039060915486832) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 91269397528596) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520417976457) (lf 1116994973108994106) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675520901284) (lf 9150512887853136592924) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 138003407855819) (lf 1098983321835044876) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 120957285662756) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 1116971880478343184) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 131948912214060) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 1564776) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 882806689014251576) (lf 3309881) (lf 3309881))) (node (node (lf 2214830097) (lf 85764859985944) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 7896071256936496496698) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224480056519836713138) (lf 6567779557548658819084) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539313) (lf 9002956974950468698186) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 134154915053656) (lf 1597575)) (node (lf 1315106069726666786) (lf 131948911886360) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 129207314800843) (lf 927851487286640704) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130791) (lf 97865930522636) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476787339) (lf 113254932701228) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1116978477548273692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1135039055815114836) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345000124) (lf 9002920916466635718676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7748434236364146507923) (lf 131954818441328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 981880382318559276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 11006631972) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490073) (lf 7969885243834116915238) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 963849490866208784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 927851486078681134) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 7231862342004387381256) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 909830485801779260) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 109963645501464) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495245658788495372) (lf 1135012667535818816) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 66527500640313) (lf 9002893890470824935436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 80999653353768227677749252) (lf 927848737299611694) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 9297978754052024352796) (lf 12550856883) (lf 12550856883)) (node (lf 972895731106496662) (lf 860268901815189512) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105583) (lf 6936723459416915230756) (lf 2105583) (lf 2105583))) (node (node (lf 1677910023) (lf 131954482479188) (lf 1677910023) (lf 1677910023)) (node (lf 12953526455) (lf 963872580610506796) (lf 12953526455) (lf 12953526455)) (node (lf 942115) (lf 945860937456959544) (lf 942115) (lf 942115)) (node (lf 3227941) (lf 101166478721066) (lf 3227941) (lf 3227941))) (node (node (lf 121508719730829) (lf 9297996761853464100880) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559201) (lf 9150422830154240180278) (lf 12953559201) (lf 12953559201)) (node (lf 16175194287) (lf 7748515291257270468616) (lf 16175194287) (lf 16175194287)) (node (lf 3539287) (lf 8117477227315245695044) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597689991) (lf 102265520603160) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 131954818023448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 119860189937748) (lf 1728595) (lf 1728595)) (node (lf 8389615731) (lf 134149814779916) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892722831) (lf 1135007172595253302) (lf 13892722831) (lf 13892722831)) (node (lf 16443138213) (lf 9298023790048298139676) (lf 16443138213) (lf 16443138213)) (node (lf 136354006221000) (lf 860288693293219852) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050865) (lf 107763145932836) (lf 17249050865) (lf 17249050865))) (node (node (lf 31338296188937) (lf 702640708586242064) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399583387) (lf 119860189937708) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 13288333382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 11946229810) (lf 3408175) (lf 3408175))) (node (node (lf 86441664369572614215221262) (lf 963849490866536464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 1080963973643927606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852679219) (lf 9127657480) (lf 7852679219) (lf 7852679219)) (node (lf 3342691) (lf 1098986069003403332) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188963496839159814) (lf 109964250284060) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1351112876580225036) (lf 1135024762163740696) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 48933972369429) (lf 1080977167783460942) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072701) (lf 97866467393556) (lf 2072701) (lf 2072701))) (node (node (lf 720655664502898824) (lf 109964049014848) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098981675520786580) (lf 1080949679992766492) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1126020867820175514) (lf 882810540257738772) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326211) (lf 6936741474914936373286) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 6862891436130552741904) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 1117010363385823276) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 16375513183) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 111063023042616) (lf 3440955) (lf 3440955))) (node (node (lf 4362346513) (lf 109961631989784) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 109963645714490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727597867093) (lf 7969732107153134878732) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309941) (lf 9003002010946742485066) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p33211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cce39c81de8e5f1ccc0ef46ff8e5e077a006c6ff00191bf637e800c8df31be400646f58dea0032378c6f10019442e02787a086a30e8c1a8435587460d521abc3a306ad13a629084e8894f148c25344ab8a4612aa254c523095111a61e58468a1fb085c88550ef875643f21f0c3cd07c11b8e1d486e2a04f0f3481343e3879a0f8a774c3ab1dd143661e990eea18f167486350a587a24292853c3d1214d11e62fa8478a1330f4484c50958746425284dc3d12135423e1e3908ea0e3013483843df879a0f7a82ec3ab20b90a7e1d7829e84d3085c134426d842e09b2135c21704d50f6e1e683da88570f44215442587a21092211c3d108450c7e1d6831e86470eb41914325875a0c92238c3d308e10dbe1d5836e86d30eac1b4436787560d9a120c215048109be10b826ea06f027c81b503d842e40f2239c3d308e510061e78400863b0eb418e4321875a0c82166c219059909c610b827088070f3c20143ff879e0ffa1fdc3cf07f50ff61e783fc884f0f44213442987a210a223bc3d308ed0f0e1d483c2a0670f448194fc5879e3f1283bc21721b13c761d690769cf3013c3bc471d90161c72398c73103bd39c67388e791e5a125478e5113807e0f5a888c1311bba0f5a3dec7d70f791dbe405876ea21f180c1eb879d0ffd44360838fa49e4f064c7064e739ce63c9a885c291013e09b2884c7170ffd441e2c386529f8b01bc2c484029e2f0864338866b05993c5607280e100550f5e1e283d69ceb39d423e849709263a3273ace750916121c7474e759d42127c7e2447587a611d2738ce711e2e127c73a4e71892e124c7384e73a20e39cc24f8f14a20f122c2438e70a20b07e41ba910382ea06727e3c48b1f8d440624f848b1f911cb63ca872ca1ff05e4334846109d143f633883689dbb09941b44e699cd23b6473184851db90f8602383e09e1f39d478781931c1543ee2dd85b90abd20264058808a1f330ec6218461189143de74b8fd508fe3f3287aceb71fb6122480750f38d7a1b0c34d4fa5878a00fc0978ddd07ad11d62fa84749f332d1456e8acd06e62a7a793ce791e4e122478e4e8b9d163e942448f9888eb047423a50eb94a6290c1b98a20968b43ac5aa8375168943c6024906086d70eac1b543e380a20f8a877c11308ed43b6166802b04c6061c1b645838b0e160c36642bb84220aea875c37906fe2fea874c3d3022611d2774c67106d539a67748e65090239a2774c49b09123ba2849c6df21251b8e37183c2a1cf0f4c23a50e58af6016c2ca90e380fa43863f387078faa1c1a7dccfb908863f0a86fc0d305190db61d5836ca1bb0eac338836ca1b705fc0e350d98b4e029c13750d78aca165286ac5c70b86157a869c6eb0a6943465058977016a2882867c56507ad433621d843908623efa865c6c30d761962864c6d30d0d431e107809504bd1e763ea879ca18b042401e848b20da430e833812e8e2f1f5438b4ddd8f3e1c663c387189ba3374424e84851ba937466e8848b1bb943062a6854f0cf942fe06f8450a17b0ea43778209078542ee3778532a17316cc1d380d305151fbe40b88190fdd42de36a83b6a1631bbc85850b582c2056c74050b382b6125c097476790221d9a858c2090a6942be06f80fea15b15ac7f04479823a11e2185c3a5061542ae3828798a1530f3c03480e90805429e04e8424a14b06040be8424a147410c015817b03e542863c4875d904a1d7284fc1e703e203fa392c8190e494276336866b0abd033e2cf85ca8197032c00880cea1370274213505581d2415284cc09d0851425e024905900554256334817906a9424e2dc86cc83970eac33d86cc839307240f081caa123127c08381308447159c111508f8afe01741f5508d8442422e03d90898e7a1c164098704a10f063c270867f0a3d196e105873b0445195e32d86bd0cad421636f869aa10706ec06650818416088a83fc7b7104a1c6a839c5490a8e41ca83cc04320f108961058273044941f61af81f281ef06d407b80c4a0f706d40d581f2a0f303e406450778c5a053c19050758e760882839c4ed08ed41c62ad854707c541be2458109026141b62b58224a0d718b40a784c0a0d304c4833c7410e2b1fac38a43df809a0f7a832c71f0fae2032831c66f09f9418604d80c4a0bf0f442d380a7084d417633c8368a0b7026c147826ca0b3043c08681f2a0af1d9c40887f8800b15f400287b18b2a1d1e3d88746a0ab172422846a58b9211521eec3cd07b91a8e35186bb0d49414e036802aa0a31d343d2c7d50f491ea640887a88f430f341f146f38de61e82002c005000215f4118504b8f421ec640887e08ef30f34825474f90221d3a380c7010ef11bee37d87b0a09f15ec1f447e38b2a1bde37b87e28ed31bec3b447a38dee1e8a826c3cd07c11d264098748a09715bc1f150498dae190a823c8110e8d41162be8594a08705240a6802aa083052c0a3802aa07f060427e41dd83ba075c33283570d121dec412881487730e841dc503d813e0a44138503b8106021c0155039816a03c281bc215053209a281ac1e303d2071a819c17d030210a2818cf7f086a3de2817c1a9036607ca816c1e503d6071a110c20b044140ae36086bb02fe0daa814c06700d607ca813c04d07c536068138d81005e00cc6f14d81a04e363c01c8d80a04f00c401b803d1b05405e72a843d202d) (ReplayFast.packedGroup 6 0x59a5c5c7410fd61802513cb8b065a289a920c39b152148fe2f48610a47b0eac1d6923b823a17d416652398cfe0e7291bc32d14a92f26625832d17911d963b2882296670eac1d792348e7f2d541948b32825f04bc88486028e171c2c39f5235813609a2919c12f20ce088a918c57b00b60faa917c56f07c148b601e812f2457419c84052298af6435a913c3af07520aca912c4ad21d1488e2b7922188160f8290fc6c10d92194a90ec5df0c05486e2f490d8a3eb13348fa5219874619943ed52178eda1e228bbc5f322ed48563328688a42700f410e5211816e07dc0cf520f8ade0f7a906c6eb2249482e10390d2a41307a4280520780fa4224840505383e64784829520587ca103a901c18b0cf613f2900c0d901b600aa8ffc825222f445c1dd40b3816605cc0cf51fd82ea19941aa50bb841242ea8fdc2050a6147e61038534a3ef186c0a2830ca2d70e1412b916aa3eb050c30a84a6a3e71dbc3bf51f18a2e45028f7c77d0fbd47b615a85f905f945061be9140a3d7410401582c10641425e04d8217212d47a619681410c2e0c328f3d1e71f1e18f481251e78c7218fc7c851e5829e13128f1c6150c85478608d811703e5477e7fc8e55086a3f4a80bd0171f9d477658980bd1709476e0bf838f0381476636a86630a1645828ebc3ab02fe07ca8eac51b0a65474e0bf836ca3a3275463a845b18b1473e11a829ea33b09b42e0919ca39b17240748452a35f05148d751cb86e6095c89f51c986ae47141dc51c786ae47163be878aa2fb0e4c8be51c384ae0dcc13f87530eb21d743c7828b0d560ee28e0c789077546a633491a8a37f010c06251bd80b208ca8ddc5a504dd46e63318688a28f451c0d151aba35606728dbc045011946d60a3831c83bb095c0ee51b387a60f4427d51a984ae42e48d48356a36305fc0e251af8c360c2a864c815219146b6396819ea3571cac3c151a98efa1d7a8a0c1750cca45040cf51a78e5a1a1a8a1c143228546961029166a2a7454c1dd51a3808a41b401551a1808e0f728cfc71d0f1a0eea8cec5a708a1466e2c28400a3330a8c13651978302146c0e3519583160daa8c9c4d708e1464636285d4a31f049c0cd518d84960f0a8c5c3b92313067c8c3c72b0f2145668ac83d68bdf17bc31750a382f605f481d413f8186428a09ec13f027a0aec3b486f8a2d305d48b4518582f605f4015516986fa45a28c1c14102d546060c081c6a2ff17a4874517d82fe43728bdc6bd0d861a828bcc6250d9945de2f786cca2eb16dc14551738b2a45c637b873ca2df19bc28c86a0a0eb1bc483a516d82ea0dd40cf5135870644d28b5c17522d319941ab51678dd614ca8b2c56f2099458e36a916187721a248afc7fd0f15457612b8356a2671b84899515b809a0f728acc7450f3d455e334841909d545561db9153a1be05aa8a8d0410645453e33d8500a29b049c0b3514b8c36051425451498092031a8a3c7270e3a059a8a2c7c90e45450e3928730a2831a24396c72d104144fe0bc866906ad44f60bc84ea85930b2418e513b84da0dba89cc5bf0ba944de0a1816aa26b1b541dc5133840a14742995131830213fa897c589080144b60f580fea25705dc28791298cc613aa893c787103d44961038532a18b1fb43ae877b218a0a2a0eec6650d12077440a875d0515448e0c5867b09fd4486093819ca23f0fb422986c7098544760fc911b8db60ee288cc2570515445e3878790a22b0ee4887c28121ff1d643c750f7813a03323fbc7930fed43b605e8280a1bf1c7c3c850cf837e14ca862c1d706ad42de2db828ca1671bec3cd50938cc613a2848c7fd0d1142360a18166a0db017c03081f2a0b7140c29947378dfa1cda827c569221d40e62de85d49dbb0fb4261482d843243b232dc5690cb520ae019908c905339d487b4827806242ca412c1f72071206629090fe902f0ebc76e4813806a433a408c66d2125202e1d390de90070e8485b47f5841643123ebc3c7209d1f5601e906c844b15ac11242238416088a07bc04301ed1f4601f90908f2b085c82d42b984220ae210ec20b04390eee1d083ba85170e9c145425d841e097212fc20f04bd09861078260883b0f2420e43e7878e0f9a1f5c3c707d50c361d2830c84670834119422f841a08ba118c20d04610a361d3828c850f0e9c143430f874a0c3a184c3a506110c1e1d2830686a70e8c1a94289874e0a2210fc20b043d0af610882bc876f0e841db43b587420ed21d9c3a10765119e1e5846687d30f1c1f4446587961192235c3cb08d513ae29084ea8e671e5439947938f2a1e4a3b2c7950ec91c863ca872083bf1f5c0ef472b8fae1caa3d5c7d70f551e1e3eb87d08e1f1f5c387471f8fae1c7a006c78700191d163c387448e131e1c384476b8f0e1daa37ec7d50df91f163ea87c48e1b1f5438647f38fea1fca3b0c7f50ec11d663fa87588f77202c3dd47fd9032205a3e5c8190f951df640c877c8eab20643aa47db904a1f6a37fc8250dfd1f2641287c88f6f20943db477b904a1dea3b6c8250ed91fae3f587fc8f871fac3e147858fd61e123bac7eb0ee91c2e401870a8ee7204c3b947d990221f62378c8110de11eb640887ac8d7320a435c4823905a1ae23efc8270d711f7641586b88fb7208c35c45418fb615023ecc7d90a811ce63ef85408e6f1f742a041df8e6e077a39ac73503bd)) (q (ReplayFast.packedGroup 6 0x126c24a849f19d233b46758cf70bd20ae41728cde8573332418190810e76411c3b387a905760ae429e853b045e08cc12d805500b2017465e8ce5081212b41fe847108821384276841d19cd2cce1d583a91aa22ccc67d849b093e34cc6b48d3a966735445998ccd1a02126c6864d019aa22ccc6668d0d1ade127c9258d7a999b33242be8ccd1a0234240df8d0719fa340c1728d129a0715b402083c5199208342ef84872102341439d87d90b36167492a8d029a0f33242be856d00820c0c840873b208e1d9c11980090576177c6954d01999215f42b68041075a12642468d131a0e0b9467e830321021cec8238767045e08cc933800900ba32fc15c8d0104ae10245944ccd8ada010424d8495093e420439d90471a5606fc6ba8d6b05ca33242be8d4124ce0c0c66682330086015402e8d5b01f210240464d2b87560ea41ce8d7d0d3235c267cc1f923152cce59983ab075233e424d849f1a5634bc6b4c1bf249104c61d583a90e861d0438b87eb026248e43024d278ada349a6b2c3031a89355e9158130860b042c1824d0f8ada010411043058bc611a20c8cd4d19e6347416881911aa50a160ad807c83230bd417e8d371aa20644687400b80160af20c8c0410ada42043a087850e761d9c3a78cc9020e122424d8d5704e60d3c15c90c7057a14f42eb825d04be0a1404983050692064430843058a8a35c46b092551ac90646193867f070e049c0c88cbb0609355e5998d2c9aa315b493e4d4b8f26203a39cc2bd0ed61ce268cc6d9073f190c407879307750c1666483ab073e0ea418281df0f2228f45218d158db20eea67fc383168d332e2768424998f01245a2c11302711b262a285550c210b466658d1d05be0b7468c8ccb247a1b2468a8d131ad242ac24482d11a92093467f8cd48d930b7468c923d07561b0436483a90bf2331c6878d65007e127c08485dd0496351416b8d4d0ca62d146bb4d3da08e08c25a2c63b168a180c884813099ff05647d24cc78bf20eac36086c907520b7416b82d119fe352c69e824d1aa2194c663863b02b243aa68ccd190ac615a46a84d19999634542b28d7b0aca0b7c68c4d159a2a0b7c6ab4ccb84364a3c665527d808249f2948c01300420322945c043011a49ee00c80c8a4c3010c93052738026008406350ab820242aa671c013004203325e2c32d065e2f12665cccb1aed2896195832f1449332e91e8ce30082332c170928b0222175c16982230e861d043ce87eb24e601241eb813903764a42939cce919ee337c2438d3f8c76180a665cce30082086c91e8ccb1a0a335c69f84871a260b54111873d0dee499c9548cbea4cf3324116807304a534fe02083c51a7e32fc93d88129a7f0104664857d07ae1e6437b92a69a4f01048ac82229997338c02082230e861e74665849f07ad332e02082230e861e7491e8ccb1a4e33a2665c0411992088c91e92671ad20b5469f92731996016490352738e7a1bdc9544d2789120f5a671cce324e6088c10f803d19fe2ccc16c8d26a4e7338c39e86f724e6331c954ccc90afa4a9e2c985cd075e0ea407c82b2a4e71cf437b87430e0e33242be83af075201640199272a54b1cec3a1873d0de61c1c37b9274a54749643f4529f80b64a7a950c07b21c2164a94fc44307d14a762bd8592a4eb016c2bd9274a53717a4873529997820cb461452978aaa09c2855c10907560eb491e82cd0bd635a2690c03507ae42ac03d4cc99a42090c6645295806a1e7c3cc87090dee01f419690d6a5270cb41978b26a52335f424c8d70a4ff0eac1d683af24c709ac93182689abb1c1c93f4cc999923574947d28f0ace159468a528f9aa215b468c4d5d9aba3482693cd2704e6352a946c10b0de14a2e1d583ad2513044416652878286478c942d06502cd4a0e20784dea50313b4238510d893e4432914c0412452420293fc05b00f9481e01e8159240d48a639e86f7245149f68ac9080a4ef016c0ac807ca4cf12248ac4d5d9aee35741248cd09abb499c93b8d5ca4f71e7c93cc745044549de68e857b00b600cc111873b0e861cf437987070dee49d63eb807b08b6164a939c07b0b2603ac2e682b2a4df169c05382709993348493383ad075e33242a185610a8a151c2b9856f0482015400c801b00c633446be83ab075a0b3469b8d5d1aee177c10883ab075e09c4939926f1a5949ce39d8d1d24e300cc111526f8af60f1c37987d90fae167422084271ac149b68b88592a4d7439c00987a0a3831db48e04cc9999234823d7c6f70f5d345e2b18d16a4d30fac29d8466a2e7159c8b982229ab315ac8404d31a1120882694c52501ae077a4b2c965065625a268bc5df248d33660ad8a609993499c1d586cb03e20eb41d7845307c61e840078011002600b40278047009a09042a6854f04e2109c1668cd90862340c6ac8d291992345c69883c7041e09d4047805b020e1bf49094cd999e2335c6728cdd19ce32f466c8cdb078e0844083805b012a088c37ec6fd0e85499e1d683af24cb16240378240a46700f40ac9232a4c7153400c8240a4c3023492fc019018d49763a29080a4b701240dd90f6a4b31d1410f525782c201f21f3c57b07cd49562769098a4a712b4928c0650801493e2b7924d808e1e82925c1bf07560ea4924c6990739491e31c84970c0548e60c79238a48b15bc813524386fa2cda3b8c7710e3e) (ReplayFast.packedGroup 6 0x33dc3a3c7470b254c5e36c81fd262d4c8e03684b508014c8605e8deea4bf003c92f531f8356031298ec4cd226d4c6e04c81ab01994be600892f8a6332d8c1978b48a62f47a490b83b6a62b2de41978b4ca6270cac50753118d7e1b1c3068652a61f00c46cf530d86be09ba985c1bf01954c26870807aa60f18ec80f514783ea451a982c23506454c0e30b8644a6030b4c0e052ff82fe0daa97ec4351c654bee04d80c8a5f3006404652f79fc2400c21a8e5ea5eb0db48e9818701994bce01a92f180b233dc977d28f00f54bb602180c8a5d708040e052e98bbe041c15e52b1820e4ac2973c0a304d90c16108830499bf178c66f51ff83fe47fa943c4cd250d34fe2b18d3ea14307fc85044e180721382914c56524514b96369868ca19f081486752e389264b6a920c397248134a61d38d28a2af05e48ab52cb82964b2a970c37f223947f60198d0899cb010467251d586fa47f28cbc20523a944d60fc9134902f08148cb48138cf2205a1e2c3c510254b7e02690f6a5bb12541eb52db8ad20f5a96cc4ed08512cce2b28b328617185c18552d78a36469296ac2050a5d4b4e03683fca5a307a40f181c2a59f16041ff52cd80d207ca965c23b064542861d990a110154b2610080db03e54b1e0838d56846315f411852c585a60b3c0e252c381be07ca960c1fd02cd4afe0fc81ff03fa257a95ec5c10abd4aee2f58610a573029427a8428a56f026c13752b58d7e1b1434d52b384060f0a8b6c1f922d90f8e2b983e2a563177c15d4d57807a355a957c1b921e14ab61ac8320a557478c3dbc7b710091e963d28742a4ef00c493b52a9a4da4202953c03d21014a7e2458602a51f411c381527d80b216543a38230a4f3026c13652678e121e9a830c2a320c11ce62f18738a49700840088138a493016441552478566091c14f49e582160af2221c44324791fee58080b513c91f8e2be85928df71f8c3fd430587920c1408586fa89c700e4110430589c60c1291ec05d0afe0fa237dc6fb0df148e61de839ca467457c342522b86420c8c161823d0abd479606b9174a3171b6c1da5171a2be1a1a8b0cd31010144be089847288f30f4c23c512d86020aea884c06507f943ae370851d23f542ae33d818b06d9421e36a866322c141a6037912e9ca30e447744dcfa3c2439a6bec1e1225935d62b192469ae301741184d6f84ea36aa270c27909c10656023804f032a365a6b5c6e50ca235a636385d49ab713748694d418c72134269dc66f09f134262b382208fab10c46e744e1832641a41104195808e00b40088d09032a138238ac6eb0ba9138602880471b4506566ef856b0916177408481951bb6088c39d87430e821eb438b87eb08d241bc8438604832b082c24585dd0212065483787110e2a1eb43a084690faa138427182751b9a36ac699c5a7085134260238de099bb45c4110441b809a011c028804f005a0044007856f07b2106c684848b1bc2003c008802d1a12122c72f800f002200b4684848b1dfa003c008802d1a12122c2a2856119ba08843a187070e1a03bc040807b000e34ca66ec109005a004413c82751f663d4c137834d06b23d842f18cdd057934ce0938075017d342675c8d970a8a150c6f784311a111d2e3a58769057934be0c085009a133af47368e9d0bba49c421484270e761d0c27084410de61eb43838d2b1d321004251846b01de002403d47ff8dc21a723fcc28f04d9106e0168011001e1fe43ff8d97083637ba67bc57d00b208c220dc5450ac2150c1e58ebd1cda17741058cf71d32016c20d87030e7601ec05c8220883715ec37987d91a56106c22084271d3933de2ee84010946088c218873b1d3a1eb421484e108c91ffe2a2802d002233dc3ff8da31b16342493c87b29a131774084846909c210a42188dcc8fff15843ff8d089a5715ec02d83e89a2715ec94f47ff9a56344c3ff4d2b8ac234ac2ee92470c0618c469787b30e3241bc05e8b5a9a5f177408484670946137c7794d2ba1021d0c689cb5b0e2e02f48374d098bba042470190810e761d0c3a087ad0e2e1fac2338469104e41bc3028603094613840c7867f0a1e18c428f84df1ca1341e2be91bc99ef33dc72f4d038af6165267bc1090ac2150c77e8de124663e4467b8d031ec134163a486f49a073bf45ad82cf04f23eca67bc109005a003c2f190810e761d0c39e86f30f5a1c1c37b84670946100493a8fee8ff33ae467b9025203615142b08543005a3be46ef8e5d1a061774084802d0022003c23384690946138420084291fda400402d80910ff1340e92e87b28ff3082c2ee810907961bc400687f90f663406233860319f7128c31884de99ef29640ad8dde99db1b0c35e8ceb8c1e1a72674c62d23c9339e1fd840300ca1052672c0390066361a66fc10b057a06441104cdd8322420266dc7490e79335e2f48ccd89da436265ec56d1667010484047a98db20ae61db8d4b0c8504c60988d5283231d9c39d4131832234741688cc9075a01042b68b3319ba335c08382b919b604c466f830321021cec8238767057614ec2eb85e3046633a402a805900ba32f467287a919d612540ae8a348f530eac1d78409095a1004873854d004209c2098c131093e1ea2098c1310f530b9467b413185a23374083856d0082177c098908085730ae46a8453da26a107637f87888573041c2b680410912))) (q (q (ReplayFast.packedGroup 6 0x2a4aa49c37f06ea2842a48c4931a4d2e4e1468b92957b2af48d78b089f3b28540938b5a9f2b07f40fc89fe9f273e5421b842f1f253e567ce842d1f29521e2859486833b19940ba819d0d11523e55e832914155236a3382cc961f1e1c395948b15ee2b348ab8b0ea917305c0cf4bbf8a1e46e2521ca4306522efa60ecc1d06ee0e0c5664c1d962e0dd460e5489a902272aa43c6d506ee455c8939214a90b147c299548380ba08ca832c14320ca478a890c51522415206a40898106fa26da64dc5170a1a144c64d548186ee0e0c4bf547f83fa07d44c0547d82720bd2a3dc6af28f31ff43415477a8ce00aaa3ac11d08ed506628c869aa6870afca0c836a93674d0c29a49af808602324b2c9b312ca0cbc19689ae936727244bb8329136551ce0f08532a8e31b6436b89c6a8df081429a4d319a6201f2a36c0150046031aa35c3f100e127962ef89e493f727f419589fa945f28f41958a2e90bb234c195885ca60305fc980836aa8d3050499854678d964d5e08a9356a667061c99954658db60edaa31c041007a3a3aa30c5530ab2172aa2fc6d9076d515e1e79456860f0504183545d895a103aa2dc5810805516621a8e94a8af0f449f2945581be113aa29c3a72865514606d8070a89f016c4154bef94720cac5284bc997de2f22a26c03321160872a25cc2718ea0cbc52f4be78c2a185c5f35449a59647aaa23c4cf099a3172a22ca5914b6132453054438b4209c2a20c58107f550c62a19430a87f007400c800f04764104038543d824e30eaa1dcc4d15b60df45fc5439828634a21aac355183150de0c692c2a86b0cbc62c4bd1828605045e853a9a5264ea2a19c61527e53c7e2be8f1ea86315142e54c1782ee05d460b53e58aa24f92a10c6cb0d8a1afca10542f8b3e109a9dec1f9277950b630b93f2a857026404b81f2a853013406254278d96502c9ce907ca84b16841365423814607caa10c5830481507e16b836ea83b0694066541b857e3944a0cc1e90641505e0078019019950560249413819a008409c5411858e4ca29ffc32d27fd503e2679408a8070cbca01540d865e133c9f8540b8b4209aaa04c32f0db2501e1bf81270a264ceaa02c7bd0f21500e1bf81270a124ceaa00cc21024e2b429ffc6d103ea133c09385ff27dd4bfe1c782c725fd4ff630485f691a7218419688d299cf339c20653fb9132225c2af53f9803a0ffa6a5c1f90706200c6a593c8a7ef05bc1b746a18a3a0e6c35053f58a9e15542e553f38a4a455c33493d4a67707d499d83b6a7e3049c0fe83830a2a200c99dc78d0f221c74395933aa7df050430b9284a7db09541b753eb83c613029f4c1751a5146561639194a5cf0da4973836aa673061c136472fa6721cba9f0d3e106491cb628a872ca7cf1b2c36286bf0d8e4f6419191eb0b064f962ab85caa7c713748fc53e183d20dba9efc45f23e94f760939284a7b705fc1c782bf06d54f6610a8219063d4f5e2d09278a6774cec0b353d58f961f7a9e9c6cb035204dc90081f2a7a314548ea837d02ea46aa9e7c033211647f295ec5c525794f36163836aa7972a741c18b86a7931b442ff8642a5fb3e8497e8f96a78f3a9c23d8e94a78b005c01280cc966b0ca459a53c38d964f0682c8138a77f062c1ce53bd8a261b5c2ff83830d1a457c1db53bb96c628542678b5aa76f0cec11a93b6a773012409c53b785860c7a9dac6bf0d8e0d243038652829b130425e814d07fd4ece5a4832916514a4e1e983cf09791cfe949873ea76308641e985f50abd015e02b807aa75f06b406653ad85860c829d5c32b260513a6334817909d14ea682184c2a74f003c12053a5830211da9d1c0bd22d94e861bb8665273f17fc34341498986052425e539d813e09b29cdd0e70a014e6659c8b5922ae2d7a396c687033b1cb40ce539782864552398c77d0e610d4e3328352a72b0e0419788029aaf04246ab53598da217fc9ac5393817a0e14093938ca723049c0d0531186924c429c7c33b270d4a16942864286b30d64135538d8a2e0684396868ca71702dc549538989ae434a9c3c2bf1e394e160a78324a707051425353818bfe4a1a9bfc6bf0d8e0d1c32943418682194a9bec05b2462499e933807aa6f71184253537998ea133c6304bef865e0ca45f7537784024b0a9bac33b05fd05260a48476a6e70afc7285371857e39440f48324a6df050418546f580f61c1437a536d8c2a12a29b5c14102cd4da628c84fea6cf3f14207430d8ede0c329b2c80322be46e29b1c57b22e54d8602d930925394d7e82c8150a6bb0d8c0f9535b8c2e0cb432253598a221a328b0c03322c14d5e08c81f2a6ab037c9aa5065a0ca05aa9aac099013a4b0c991844ea06340c471453538316060c23b5351806647f402d908aa69f010401c8e3c99b7336c840534d829e0c8a9a5c4d90cb134f669e873aa693006c0465347806600e46c5534586522cc26b8c57f1ae14d0e0f184c2a683078c29a533f83f20e0c401533da3c211da675c177235a46e20d1c35905f506860d081cd0345073e15a91ae82db1b1435f8cea82d305b40e78168a67707540ce53398ede0c2a413c107104d4cde1ac839ca66b309c5ea832914bd4cce0c1903aa6631b648aa532f871e03328aac1fd22a94c7e04c931ea65b011c046532b9dbe10e4701532983160dba993cee51dbe10cc77b53258afa) (ReplayFast.packedGroup 6 0xabc1519457055e0a8c35081eb03ca07bc06f80f328c205c41cd902d038204d49e941718d4207ac0f281ef01b2036c06f80f501e6300436282a3284a40ec157943127ea50bc06882ab0d7e47e426b853326d2516c2818171298216749fa84712862103c1f187a1221600b456c8aa308ae2d2a551c0bd1b1638647018e4d1c8a390472e8def00b6083c11183cb0212025437e4a9b865a2f0a2cecadb0dae2a8a0b8c4c702e10d5639f9313144105c6281945b0b561b1c20783e302e2094c116942106420ad42ce8371154e07e41aa80bd15350d560fc83550db20ee467c878902ee05d43ae8b92954f47bc36d90f90e722a9c22b8af6954f0e8419794b88e7338a42188f7e8b3b1b1435f85ab0d3a17e42ce81f90e72443c54dca9b223a1e443c487870eba0a3458d8b1f22ae2c6254dcc1716da2d0c5be8a1f16421e0c0ba94388e7307e47cc949306fe0dd436c832f167a2cfc09392868b3b0e848f786db0b3a443c54a8a8f15362a64a198a9e8b3b1b6c1d08f99259e2a54a5b8a8e82e350c43d0801307aa4fd423885ab064e0cec1668b2f06e22ef436d83b50f1a1e443c4878b0f761dec3aa8aa703f22c3c0fc87ab0e560e840b8859d02ea441439c8b75024e287239cc7870a42455c0ef8a1702822caa2cecb3d164a2cfc5a08a110c2e05049bd417183f21b6c05e93a321da526c67c843f04fe387c726820b0ace16340b883c90b3a1ce2553caa715e7115c54a4aa788ae2bcc56291cb154d2ef68f781f907661e4439591dd07421b645f38bbd16da2d0c9f98b82977b02f49d18cf902ee3052597c6c50d7e16ac34e85f9264244640fc83b30f1a1e443c488090ef64cc436d8b2f161f2c3c05e8b8d88ae2dba597c64323c6185c5f28b8d177a472c5975331a66247768ee8b0ea6631b645f38642a23347bc36d83b50f1a1e24404875d26622abc54f911915994cc632191e30c2e2ae28f7d1ef16254c867cc94990db24c840fc949306fe0dd459e94a516494c8636c83a1259e2a545478a9b285a2a32967c37321f3115c562503b87220db2600d2cf05460abc9fa942f05561b1435f86c723f214cc9b484c709be140c262947508ee39440098c01183e115c6134c01a8620f6ca178f9518024f9ca10943d2812094c88d821b0f221e243c587870ef61d549cc90ed292930067ca83270676502436d88d3286e1e443c494b50f0e1dec9cc80bd29291a8687c80fd01f2093404580870492094403982af05561afc36386a123f214cc1ee93c3098e137c28c934d2642514c1b8869905f6086415a9467207630045a48ad1017a37bc72f8e3d093e3082600c6bf0a66140c6008a1516522d8c98c9468982f2e0c84a8b4298034cc405e83550db233e40bb817518010d560fc8c17291633e439186a70db61dec1aa53318d9627ec81880a503e604ec4ff933115d5514e36286bf0d3a0bd4304948ca6431b1c87c82510492022c35f91f909be4d3407e80870d424f0c1ee80f9049a0aac362839105ea0864a33933320760db4053948f2642514aa51c32d27dd4c865238ad128024c82a47d43d28a640c44fd80bd1c6550f6a1e837f28a74c64818543da06227ee4fd948ea7fb1e043b091e4a21f38cc7a182751dad43e688782af05461afc10391f909ae1a8407f8533282e1464a2394bf27f92b666198c4921f250f420c8e9a954716aca518aa315822b64a298ad6a98330d422b8c4aa977115c52453fda9761a649fe943128b6409c20753fd8b8242642278405267a4af49fe82cf05ae0b0ca108252a97f1b2ca5ed1e108e547be36c83a1161a2ab454e8b071596148433491cb0c2a47baa5dd447282e1b1435f869d02da182492292bd28b6103aa5cca01140e50cc50254b7953650cc54c5499a9322a741b98aca93f70cbc4fd5447802a008c066510fa21e4ce2a22c25723c94cf61148574a673081c07f520fa88a511c63184cb18d51a8636286bf0d41443e15193d701f602ac15782ab01d61afc363913323f214cca0a84df098e140c28c84a3282e443c34c860f0c12483c99e9339259e1314674813b03d24374a5c8c2918422fcc5a48a4715a22f041bc8127296d52e6a0486db286e3e5c6de8e891f363ebc01f937ca86f3e547cc943707764c64195837f156950de3c887890f0e1dec9cc837f29294ce62e09339286d443e89994170d7e14cc28c850323f2131c26f941501561b14363869d06e20e44a1b93f5259e4cf42628ce90276443c5e08c29148e2b44a0094b7865a451a887d3f50d8a1afc34e839106e23e54a5a8327221e4c6299ec6cb2679443e7ca86c50d7e1a741c88371291a502417d911b0436443a98cd3191429502663a8c6115d2297ca048b60a96b0ecc3c887890e562c3c3bd86d9292a33e48b68177180150de36585c10b8a42649aa844f019a4c8c0099436a9673a8c2438e90a87b2944a1e8adaa7fb1b1436393fc91a71b6c1dd485d90ba0cbc46943098c2e0c22a58c49f1a4152be0888138a95b095c14454ab8d7e1b1c1a4949ea95308541098252a6730e4499c94a904324af2a54c391058e4ce2a53c207215d529609393eea94721dc95e8ad2a31f07d48c747f38fe6174aa50c6db0ba5527e3058652a93b15f48b9549b8db6174c3fb911aa9330dfc1ba8b42a4570cec9ec922aa67343bc99c8ee8a92f078c0f780fea92b2b9c5618aa52396)) (q (ReplayFast.packedGroup 6 0x1374629551b81be114aa8cc04f2099545e82c93b8aa2b14842918c66aa271b1c22284c4aa07148426b8c5ea4bb0054013813887cf0f9c6bc5073895a13b496c855508e135fe37085d49a3f011c2094c85809603123e3d25d0f4d134664284d718a911961c1916287cf11941f38d7f0a46442c6888c7d1ada18e424b84d10f8e1d143d083e3005a088c68f4c7d87c60f6c81392211a3e41cc67a80ef19a511966aa84391aaa35fc2b18c7d08ca00d40208cd3049a347a63ecc7d085a358a63ec437082e359c6b9950309da155486c8c7d1a21494e2049252aa231b848fc550fa2660abc065550d81f24a2aa85c6e10a594cf601e822287cf4cf46bf83e71af1357e3a292709a8316f4691c6e50ba91f9631086508b2314ec2c847c5813a41e21f3c5731a3e1f142b087e51ada348c66992710e761bcc8ad83e7080a357a691c7e51ada102c8ad47e58c7235043e387c30e8a1f94a858d2319a5542e01990809a4709242ca857d1a45542600d81389a833504247847d092e35cc6b38cc71a2141ce291840b080a334c6af803326f935062918d408f8b542c67a85731a3e1f146af83e70f4e1d14a8447c599ea15cc68f8523080e10146698d6d01de18e421d84311ae6358ca8487430e0e1f1400084d102b611f46888d67022641caa85ccf5087610c46b98d6307ba1514008841b25b2359aa84c0390445541e20491b6aa0b02740645273809249cc09c50b389ae42c263ec49f0a4a14842918c5f18fa32441f684d70819119624383d721661192a81cd7319ea358c92a8d6688cb148429185dd08c9540604e802aa9ff03bc94a54fd812e027422843e78a4a148c1f354fb865e4a12a7cc6eb0a5953de3759038a9eb178c15d5295805e01ea3cbc57d00b21e5c94a904723791cbe0828103020e1cbaa79c519217553c61d686230d9934ce0538d32a9cf01bca7354ef8c42194aa76c6eb0b7a14cc0f28452a9d7005401180c8a9d340a4120538b81724e2aa73c58907fd46ee31484c2a3570d848dd516982ea46ac8b445ed8be217b4366504ba0964a72a72c5e70bca1b32a71c6630a0e1a0aa70c1ff29bf0e041dc54dd826a04dc78a54db86d6047c33d867508e142de06b90b6a0ff049c265816720fe129aa6cc7250f160ecaa6bc61f0c3a157aa6ac6e9068e5332a69c615099a191276ec3ed1dba07bc22954d18286185436c83bb0f1a1c743dd8809258247d42458642a6db050c266936ca99f135c1f68412a9730acc07485c9297153361ca92b2a1bf437c46944e78b6e0e9c290878d0f221e243dd8d290fb6139c25354cb804610a2040c02721cd01fe25c806d08010006040800100fd53261c791d2a98f1b9c26e852ca98b161436654c38b6216cc5cf54c18ae64132a5fc215053d52e682a94b7a0ee0a7aa5ac06907f952ae0ff83b8a94b45c41dc47658a4a0e9c2db87650519419e01e908120ce04a27ebcfd7090a3f22a4ac5e908e13bbe7778fdea7f3154c9fc5493912e2264015548f8cca04caa46c5eb0599522e0fb8385016a33aa8e4c04f07b90d5e1cb81d1868a42f2099c37304ae1b6c2d98133051607440eb91c882671d7c3ae877d0f120d5c0e6911a825b1b9c29a40038266000c096547f8416016437ec6fd043951de5698bf506fa30daa3ac37716294b3e2b692ce998f06ec663546983f651fa9b4c66f26d14eb631393aca76f189c9db536f865a4dbaa08c6752821465633d9194a5c700d497153e38dce4f8a97fc67525fd4d36316934ca0a70f3c829413d828204f2a33cf79087238a2a30c1bb2829252e4a5895108c224fa816c59f08453f0677c902d1cb93916722843108723f02722ce3d085a3912a2bc8291cea125423d8ea8a8a7115c628543d82d6437c1d94e35891638d2777d01309123aea737d43d1dde39baa1ec487093e3992a1cc2571cf950de22b8c1ea867049ca16c41908c23a6aa10c2bf21dd50262b3805b182d4f9e093933aa7a73b3c71482751e7d4f0e01792eea7473d3472a82751de54e6606e80fea01f11fc248900e9d47125c247847d1d453d06a4c8b529c5b38b476a82751e81413e24c904e8e6f017439b51599a1e15b40209158a6f715a477d533185fe52bc17b53218ace4092989c42d1b994b3e2b28ef8a50f10b477251ef8ace15b47ee51dd885a3c8a6dfc6f3088536b66d6849f09123e126d6cf7b09163dc26ccc5dd0bbe36b26c9cdbf1b22364c2438d989b7f36fc24f84891ba936fe6e3848b1b7d3bbe2448eee8c0b177c30251cb8bba181288eced91cc6122c77051198316394287cc567249143b630790ec82db1b1435f869d02da43b630490fa8d430dd4350508b8b824264a2a503b865628ca816c2751ea135be6c58d6f1b453e6602c8c1685370a6ca124f739cce05647654c178066422c8404305812a0c12067c445019d305674781591ee5300676f8f4504e63e5a5f3c2731f512f0e5e18fd31fc211f47e54bc3978611ec24990149787407c2439006977b0864a3b4b9380b601647904b418bea51d20cac1951ba52cfe01e8d90965f3edc91e8f1a964b0bd434c82fa963f08a458dc60f0ae92c661d193f295472a8c5688b4906f22fca56cc6c50d7e1a740b68ad8961f1cfc5094ad98c124af20b8d4ab02e12a9e22b8b5895472a8c1bf837516712a8e549837315851a860ba8cf88b3b084c113802a82e3) (q (ReplayFast.packedGroup 6 0xf9c225863117ca18442f285e90bce175c95d81490bf21adc35985210d5a148c4f4919713a214440e585bd160e11743418d671a72262440d810b23f2202423584c7140a190c3d9832d0ed653d20e5d1970d6e1ab429186cd03960ea41d681e715922b5c55c853527420cac2638c7d903620249e449d187ce112c3188be50c2217942f485e70bae4aec290852313a21b346648cb91966042c23587b30ed60aec15e830306fa32d41728cb693a327a41f3844b0c622f9430885e90bce05244e8853503c214042228d1f2a252fde1958d4a93a327a42de8be507ce112c31886110bd205242fc86b303b2074c35685232a2a2744a0694fb06e20df48ca8bf693a30f9c2fc8c7d13a127a61f3844b0c622f943088555029214842918cbb2a721e84a948011009a011c2028429294e11344f485bd08ba328a65dc3e7089618c45f286110aaa355421c842d19ea42646b14be587ce15142b78be5232e54c46aa90991af12f968d383e70ade0524290852317ca2c14a988d55084213b421c953d019a33d25f2cbe5234e0f9c81c856f08960524291952114fe54c465d8127084213b48dd93692a7a344429480df278154861f3856f0bf21acc0ec81d30d5a148ca8a953109da13d427989d1281a049ca7d8d1106e20df4170836b17ed274635981d903a61ab42918a4d07062744396551587ce17e435b86b303b2074c0ed86ad0a4642c426391cb14f611741558970a397049ca7d928506e20c9c85e4be587ce112c0a485f90d6614840ec81d30d5a148c65391cb188229e49ff94fb17ca0dc4908c3392179472ea068a78a34f0f9c2b78d729953179c2f4903e96ff1e847224a7d831619ec1b5482190421e4c1dc49d19ace12246aa444b82920f9c2fc86b30a4207640e986ad0a46112c4e890b10a5a51bc8fc8a7d16fe54a43058ca696ff140c0a483e70bf21acc0ec86ad0a4614646548b7f140a29344b88383234e48425bfc14907ce1acc0ec81d30d5a148c5bf8d0b9312117481c8b069953148c4f6845d207232a25bfc5f929f60e0c1c28b4e94fb329453e8c45161214644238caa93a3148429184dd194a29f48cb8b090a26049c4e885190a66342c0f0917f20c527462918b0914fa17e43568cab27262dfa225c1490896465c4e8951298d719bc28c86cd03ce14ca4e8c3e70bf21acc0ec81d30d5a148c6358ae50c9a296c0939515239631b428c89d0aa2b53ec1b88383217a308aa89d19707ce17e435981d903a61ab429190b10a5a14646118ae514b631b4423c38329f5112ea8a81498a4205240f2844b108e14d426b84d918e1347e68f840c908f05240f28535098e135c22583e70bf21adc29081d30d5a29744238643101e1e4c1dd9521055a3092225c14903e207941f3844b29ca14d48cb84d709b214cc28c86112a620f9ca9c80e301be13b49b4d53d1aaa031c6bcc43919e9112e0a481ef0d8e112c26184d90d8e05240f7844b098a0f9c2f4844903d64da4a98861098fb0f9c2b78c7d1af153b62a5855d0c2135cea9f8d728293548c0a483e709ae1364a9c94ed28da544c22984b32a7e32eca9d551388420f441f395392a7e5504308854b1ae613b4a89554187a20f9c2ae85e92a27544c821953d9ace355424484391a22012467a54fb8a2a469c89054edaa7a0f9ca91814909ae465c26385f90d6e074c0ed86ad0a3253cc299912503c2418c25694ed2a8211745748a5f29f6309aaa0c98312d62704a7dc12729f554f6a91814909ae1364a9e85190a6644940f09063095a53b463a845d13a954fe21b8d54aa7b0524a91919707ce135c26c85f90d5a2bac5308c7927262d8aa9dc6cd09e635caa91c14909ae0f9c0a484c70a4213646388a5d2a46211e1938847065e309410482db0785548e2908c7107ce17e435b86b303a6076c35692850c86049c4038ae70ffa0814899853318e6140c34141a9835204e248dc251294d211e193832d1e3a2f4a0a4c3e7108e548c36381490bd24d0426041498d8e4a4c0a483ed088a246ca9892bcaa47211c290845307da17548fc95229237148448d55398ade0f6a86ccd551ada125423d8d1121b2359a423c84708a2114c1f69537aa6e0f6c8dd553787ce15bc8ddcd551ada11ec2468d6709da35ca423d1bb108e54c4276852c908f0f9c8dd85e90d8e4a4c2e085c5108e157aa98c3e70ade51b66b1842d1aa946ee36395312a59211e36380150f4247e4a37853528da078c26184451c89189642488472376189436392bd08da1302312c6730d9a1144312841f0abd54d60ec86ad2a49276622e89d89dbb1afc35e8edca377153c2a983f5237554ce22e8ca89a3f347c3d04185830a00aa8ddd2bd089a114c20f81ef2376157aa98c6c5088a482690484c0aa5f07ac2238500aa5b12fc25e81ef0d8e114aa95c201215d4fae096862127d50ede8c383b6a997532c2af5529a162148c2908c4128de2c141c195290e4a1e2c89a55298a42148c53c81d903a64484648552787de17142295525870602dc67c5523aa4631baa90c5250a42548462a80df2a4711744e955218a4231baa8fc44d089e1b1ca39c1ef0989453e0c5914ea397472c33bc6e10ced472e2918c6c8cef1464a3993688ce719cc33b855e99df15ac241868123952746290852309be1b9c2999125040a319c4e88ae5084202dc2898cef2292342aa8ec5230a4a) (ReplayFast.packedGroup 6 0x2042358c53120f131c26b84dd19162bc463d8a671912472c4238c2e88d70f9c4e88a6908d6201e51b856f0a5e14b40f086e7247e241a235ca6915720204292852308d6277c578446b87ce27442b78a690f420044040846b0a6a201c35e86bb0aaa17a4213920888d727441f3856f14d21e8402385031cf22ae451b90b1010217e4359852503b2074c356820708d628044b68a4914de0e0c05b82b894d327441f3856f0a42149404087a1008e39e42358a6893a32744040946d214e06224e8c9d113d315140408a712a61277e51b90b101020f9c2fc86b30a4a07640e986ad0a4627a24e8cab9146e42c404083e70d6614940ec81d30d5a148c4e88a79185e277c5784ab98a364b524efcc8b18f617e44ef4a7987ce17942f485e70aaa020426081e90a0229c684d818893a3274451bc6e10a3214b24e8c5230d5a074c0ec85250d660f9c04089d10c221b9c29684ed28d927a663d8c2f1916277e4238a6693a3201c10281e1216217e4410861127d631ec6178c8b14ce211c578490789fa1aec29648218a32418a403c5350a5e04b43498610831335e46aa4185831206123b5c0432a01175e09384cf250911ae6888d6d02b6334a225c8210d090e7e16f836a857346b43434081873e02041f386e70dc20ae42938d730ade184215cc44b0572020437786e10dce0e7c1f386110ade54c46b9851b237611ac1f3444b8572020437086e7073e0f9c76e86112a72112c63191bb2a61112e1f3839f01021b8437382b90c223b74a9c86ef089635cc1f385f90d66074c35685030a3654c4a9b8c6518422b8c1c1876a88970f9c1cf80810dc21b9c15c86111dba1bbc1f395392a6235cc276906b2a6e2f3c1958c208573020437782b908961484403890709ae175a403c0810dde0ae42258521120e1bbc76e85d794ba0cbc61242b98a42148c4038c670896020440386ef0dc218c41f385f90bae131c15c82d51a8d175e1f385d70ade351c4a3c2510829201e04086ef08960f9c2fc86b70a421ab440384c709ae190c4078793184a074c35683ba900f02041cf83e70a423b742eb856f21b2317a2ebc0810dc2112c318839f0c220f9a225c0810896148429186e71949112e04085210dce112c76e8c7088cb081c297444b81021b9c29084d718e10e7e04086bf0d7a0f9c2fc85210bd617a423286e70dc21bbc2eb84c70572112c1f68c710bae0f9c2fc80810bd6119437386e10dde131c15c8521073e0c9c78e86258c4a0cbc1958a368c4b293c1968bc6873f020437086e707ce175c2fc85eb08ca1bbc26382b90d7a1afc2f4844b07da14841cf8c2485731adc29081d30d5a148c6538c41194a201c48382b88baf020437786e708ca175c31248078a42148c1b8838306ee2c148158c108ed71a1c8af945e8c4b148c2908ca5188229e448385230a4218942678c908c4b0f9c1cfc5f90d6e074c356839e8baf020437086e708ca0f9c2f486bf0d7a112c1f684c120d6078c297850307ce17e435b86b30a421ab462f8c7118e62f4c52e832d099e190ca3c880688cb020435d86bf07ce17a423284fd03c207ac229852f1ae61014a9c44658102149c232808107ce1a4c28185e90d7e076435685230dd61bbc28d8625089a114c06f876b0bae310c583952513d5175e1f3852308ba175c4ef476baa6627b2312c08107ce1a4c37386ef08ca17a435f86bb2a5e114428d83e70bd211ac2ebd1bb1ada359c73c847f1a2111ae2918c97192a30e457d8a7107060cbc6a782e51a8d119604083e70d26140c2f486bf0d761af435981d308960fb4a9784510a4e1bbc28d953715c631942328c20889751cc2294149a42600f408390c28103112c0a4850301020f9c2fc86b70d66148435685231922146464b9039192611743418c5d13be206c9f191f9101229c464a84c70c860cbc1558c38889711ac26b844b0102117481c8c6088d714d40f181e5223e51bc858844b0292140c040852115c6317c61085192a6a3192225c14901021484225853523f2078c0f281e713c21894a9884ed139e0fb4a96444b8102540c26c84d7098e0524281808107ce17e435b86b30d5a465c28c8ae3139e29646318c6508960cbc1558c208897190c40387fd0d0e0e145ad4149829214b426b83e7039754e46b94149a24a02040a4852313bd0526040852308ba40e464940818a42148c0a481cb226602045828519224a342a040c1490896072c23583e70bf2020436285d70a6642ec0f08947236613f42f490e7004e4af42b7876a928f1adc29081d303b61ab4291890727ba29e22ebc081039605241f385210a46146434c8949128e2b62040c1cb089605241f385d7064e020428c8699217a241a040c5d70292112c0e5863107ce14b429990bb03c207940f3845108a6539426f83d107de10143b589070cde107c27e80810abd241e290852318820cbc53c476b87ce15c458d45d78bae072c1f385710ade2c6a2ebc1cb02920f9c29085230bae42eca798699217a0bac53c81271a21175e0e5814907ce148429185d71882242448385190cee31ac20f85330bca157c0f2858508a5175e35b844b0d5a0f9c2fc8149039611ac321880f0f26074c1dd446b8a42148c26384cf0a5a146453c41cb8a46072c0a48521194e465c585844b07ce17e435b81d303b61ab453f84cf024e4a146888327065e0bc485e8c468397))))) (q (q (q (ReplayFast.packedGroup 6 0x4d02863c623063d41d60bf83668123082c01c809120e9200692c88008a631aec2984ff9802e00940644435879a0f4421a8fd49fe3079429a4fbd879a0f3c2064eb18e9e431a64ac2bf063e0c743618c949caf0d34371490f921e0f442168ff892270e2c85e490f879a3f4a21ace57086a3fea485c3cd07a20f4c7de84871fe124262bf9482920b0f341e98e751faa240e758848920112406361869c90f32384674894e90c30f3c1e894549083243c42089130052005c1e783d107a61b8469d890b120247e426b890528aa44cc43081391212240ca198878921f4dec48782b29ab7131ca2b490fa4264e2c481490d86f60772420c90f1ab624341e783d11081356e48684571205243e9e68879120a4da448582050cfe156c2a483d107a6484c481841912024e246ad8909121e184423085ff1fed2106a2a845d10814f360c793c5879a0f449e28e44a4270f3c1e892129a77146469d537b85464dea371c3d107a6239c8a7891c8733080c1cc86e2a6f70a849bd487390e633a444253c7868e42f269dc3d107a634ea9c5c4591081334e05b8cd2a70b0afc17b537b854a21049aa890308b624329b4c51b23654d7e31084d925254d562e483cf07a203a422a530783d2078c0e2500ba016122475952cf879e0f442de8454a50b3eb47a7cef704e63d3a92bc32f29a146ce0c091b2a43714442828954a4134824441521586f6228a909c5bd08994826904817f11da228c90990bb1209484e1e683d106e63e4a904d20903a22412904d1b3126e44cc4a2850b24111a9607486a4a413251445183811f5924d615f884691b323646748934a3df0a94136417b82f604d40e251cb8be211c28ddc5ff099e4fba3dbc615065e47d43db86428347068c17f44f78d9a13dc03c51ad8c1a195a8d3c3772429358621a8d60a33f16143109250a307081c096511f86fe264286cc60d0ae9306ea1d90d915960e0c60d50d986ea51d2861c1bb25a9418e9438ede823b047483550078dce51ba773cedb1dce12247334ef18bd211da768c6c70d7e1962766d1ef259e3b7a748cef10c763bd26bcd307203535ce74b848f1d2135b66b68eaf09263af26b6c495093e407a6b3c26d04d2358e2d2836a9abb1bdc3f14d55960a39726a7ce93092e3f7a6a5d2bb05e9351e06f80d9084d0af62ef82bc9a7b3b3431c8ed0949731ac5254d398b7a516a20dc3dd08360f6a688c6e709b247e23f7c6830fde174a107c5df041d1ece31693848e3313b45a0453f80b2495a006c47f0019119e2c482471e3a09021f5d38b133104ae2d184f3085102b605385a704d901e62f68476801b056c08483cb006e016c25284670a7e14ec1f587a70e321c24006812b015a01e2233c15b021200dc02d84a508ce34443d94003816e000a688c7190e1204ac05b80789a1735743a14cf58de634aa675c4ed08ed334e0ba837d033d32ee2878cea99730ca48c14cb7a48a070265ac24b05f132ce3bc82fc995345dc166435182ea0d42097c5dd021204ba653c35b05993296103809d217e1afc36585c526aa47e2651c2010389325e5e48a84992b07a41b54c918daa05dc2878cf8991713748584c6b98d60aac22e896e991319d49e64c838a0642ea63dc0590aca3482635c2ad14e5319e1348c5d813e508a629c60b0cad310e3118658988313bc2384b0f961e397a617cb4119d1304620591a082d305a45f2c1fd233d2f4e1e68e44979f10ec71e4bc7821653d258dc567043d2c3e21c8fe0960b10e47ee4af19cba18ec72f4ad98f4a48f2564d35f03e529e636184c494ef380c1398e1894e32d0490d82f686ab0d545874a698aca15a48124a678aca4dea385c03904421c2c05f4a6588624002519ce5508623fe24f4c9e90992133c53f49e9992e133453b49df96de115c5c249d1842e52fa483c3af0dd616fc36648478c460c823e5c2c106391ed68c281c08e6f3d1476f82751c790d561d883548d6f10e421b8e588d6703e44d742bb85763abc7e98489200d0aee9e3849508fe3f2a107c57d060616543f090470ece08cc00482ba811f083c04786f080a30144a6046ad841a1cda234c1090916177423444d19a7a0882235c20521a50f9e34286b10ba50a9e0c082050a3607120edc507103107663e487b483971f2c3dc4189872a0742040c46b0a461484040852509a20624153808107ce072c1029133232e060465486bb09fe18442a2909b102e0bc40e141cb831211ac1f381cb0dc219bc29981e109fa35cc2f4856f0f4254e400981d389ae439a0e5c18908d602041f385f90d6e1acc29281d903a6076c3568523120e072a153c46b01021364a8e418988d602041f385f90d6e1acc29281d903a6076c35685230a361464483818909b2314a0c4c3e70a461ab40ed81d303b2149435986b70bf20204235851b0a32241c570846b0a3614644e883e70a461ab40ed81d303b2149435986b70bf202044839539098e06244f492bb054e29945378a6d1492352c5fb83271e3a28ca153c3e70a32148c35681db03a6076429286b30d6e17e4040846b0a36241ca9c818913d218441538c51108e53ec1b8919528ed0a9e6418c8f186e0cbc2eb418988d60f9c29186ad03b6074c0ec85250d661adc2fc8081120e54e429383a913d21844a7282a701960622153c2a705624fd24e8c3e70a461ab40ed81d303b2149435986b70bf2) (ReplayFast.packedGroup 6 0x1a1c37192cf055e20dc06b88448dc719840688327055200942ab83cf07a21f3441b884d11ba24d415f86e30f9f07a422a86c522751f36154866110c221a437193e311751b8e36a82a903ae0f4c1e8914f01ae24b44958935057e07a48638929045a141c23090930f9e1f4c3b0879305120ee412a837106cd1a1e154802511a2215c06b8935057e24cc0f490c726821b1414d836e8cc30f3c1e888b101a6035c41d945511ad197e31183228a930c9c48988408a83188c329451d855e248221ac6610cbe15020eac461094e075484944199232118437142a9886a213c2ad80290a920f3400b83cf07a20f4c154851d2426248c3088419229e4da447e88e90bfe3ee421687cd091204e474f4419855214742ad85491246184434388490dd6213c1e883d30a3e51bc20c8873087222047fb885d1c8d22061e883d3090e2222439c3cd07a20f4c7dd8fc30bfe25542308d3b124d106649182a90a3a156c2a486112426213c1e6842d083217fc7f04849804a0f3400b83d1219a212490691a5085a031c71c485d891206ec74f4849879a0f441e98fbf1fe6121c7ff441992aa106449948058c2e0cac32147cd87a20f4c2168ff68a3b4f141e983d1086a1f3447a914f0552213c2ad85490a3a252c899861112b217fc80a451d8f9a1474424892e8a3b4f143e683d307a210d447a914f12a20aa425f855b0a92106428e894b100a43ac48586111ff514769e282a90f9a0f4c1e8843511ea453c4a88505109e156c2a48ff30a3a18444ac85ff200521261e783d107a6547a402c4d712411f365e98025002e033421a87cd1ff20f3c1e89455004a155c402919922f9201622b88e88f9b0aa4427855b0a920f341e886110f9a17fc801842d1fc11f360128017079e0f445e9845712665154064468792ba1444470888c872710b47fe42b198fa4d62154c2a9128a10d447693c50726063c28e920885530f4401283cd002e1a1c15488410562032472242a9886a23b446c884f0da21a1c90989290552116442442a98742484c49483d307a2453c49b850b0cc6148415488c30b6e1f6c40a929323711f267cb842d1f411a1e49f83cf07a2115c4a044358f9a10d49e6884f0da2220c9b489370a161a1c3e48805079a228c1bd8f96900b0f341e881bf1c891f261e68fd88d0f220c9b489370a161994216913d0f92205490a91b8886b213c49187cd086a4f149b4855b0a92184434385110bfe1b4433283cd079e0f441e986150c2e233446d817911923ee4a8f892a8d0f1a1c0c488408d0f144436884bf07624e8440d880910ba4f2221ac7cd0a22213c2ff855b0a92248c3088029079a005c1e98805086a46cc09c90f4886b21cc40283cf07a633a43e68511109e17fc3688665279a156c2a489230c220e8c25f8025002e4da444285230d0e1f6c44080cd086922062d58527110217544434873900a213c9e6936910e5232621691290f92205434148058f9a144442785ff0ab61524491861120460f4c3e6884f0bfe156c2a489230c2212fc1e6851f17a606fc0dd89051d16149c1bb884106724aca343c5ff0da2199425f8805102a478c9d08687064e21041b890bc90f307eca51486991924fac45f47cd92460f3c1e9887919d2253c9e6888d109e2514470893112aa206423087cd0f7647d4434493192464f349b4888c91c3140c8d9921a90f34f34491888d128a4da490d8923279a22349b48955109e0e8c4a28d2f11c23a6c499820510f212fc8ab87cd0f7623e44a7893112b24e24493493187461b5c4984e9b8a4221e425f83cf07a20f4c9aa921311a2256474d86d70fba1ef447c951f129d34be1e883d30cba19a469789549d3716dc2d989332426256227cc4f903c2390e35d85329a77135c4a7495d8a2e144c4a249578c2a4f5440c495383fa234a4a6c6d9065e4f9a46cc84f079e0f4c46c49419252515422e884891030f3c1e885ab0b62113444049318b624fca491c025079a005c1e89133019a391247cc4612705236630a861711b123762d885b3108a4d5441b48c98b6216dc46448cd879e0f4c30a861711b921960938dee909f255c90989311282156c2a483d107a6213c906920b2286248c26b894d10ca4da489989530c2210642308ff70872222624f8e4303763a6a432c957109e482c4a0892309ae25344329213126200a400b83d107a6222409c8127119a34eca168952919b255c4918865111207d4427920d07a20f4c4ae851f229e23e41be81751199450ea2b895326d24f12466c957242624c415488cd01ae0e9c90585251282135c432894d22864482a2bc957109e482c909893112820f341e883d308323eec491846128ad213e4ab921312621164427545789ae25324abc957079e0f44a2b945508ae24c2a2bc95708ba213a9a0c3cf07a24d0245ac3a3074e22d243cc3cf07a6185443c438d871a41d2a1dc22d216d46c61c791b09293148c2908948a8670cbc99f5423857e0be2881c37d220524ae1e783d311ae33a449553ef8c2e4dbc15e864290f3185c43c4873879e0f4c30a861710e523764a48ce911b932461c18c90a683037c22a44bfa68212fa5e9c3d117a54d069a088630996245a9a0c4c71f7912fe25f84c71f7a2462949c381114512fe26392930d7a0f3c1e99341097d4fae2d9892ea7bb198c36a8686a38b47148ea538b816a33e292cc4bf0d7a)) (q (ReplayFast.packedGroup 6 0xbdc09085f91086229c01288930cca05d439688a084b744d43c487910f1a07e436a8251064e0e342ae82190426152c2ac8553042e0cec1a4889110b222ac0a086170fa6133445293fb299e227429285b71a5248640b783671125058e0e888ad10d2225436a821302c60c9c1da878d06760d244488859115607f43e984cf1141058e43f889303a222b443488950daa20bc1c682190426085410b82f505ee048442c94ed03fa431c1dc88910f1a0ca40a0871d1eaa3b247828f3902c60adc12d803328fd21fe10c821720e921a644a8219042e21a41c1836702fe21b21a1c219042a0d0c863486990d222521e1c25711550cfe10c8215067e0c7c18e86bd03c60f0a43ac203230121ce36a94e090e320fc41e837510611fdea5087f7231521a61bb889290c7218c43683751125218e1b9837f10e921860ff88d290b72254488837b11c520d68738820871b0e3415188351089213e1bb94aa908b15642a594eb0046109c00a8b7e906b03a42e489d08397072c40c438d802e213ca238845071a20d415990cf0d7e1aec10381bf0a5e03cc463855d004e152c2ac855308ae22f445c845109ae532c873903e909f0e3441a82b3118e115c45e88b90116529a41ac84f11721bac42d8861098e482c41a8459207222f2430c38d116e07f44478213042e4e8c26b84dd1182231492b88ca90bb511c887484590ba211410b888f042653ac887485d90ba0abc463485d908a223c10b8213221e0e342e682b3288e22e489993e3119e2304a7688cb0bfe3eca42bc2171e85213e15794ea908b223c1c688b706e60e044598841119d1a7e337869e9087143c9ee438d911e2114421838c87334dbc8f991d4871b0e34457885b108a232c1968399109b0d147b64845855620d410a838d115e08640118015108a535443880c5016a38341818e1e908b084c155834b0046085c00a94d5018a4f4a421c8cb071a22bc42d8397072a233c4218870871b0cfc10c82150f662314863831f063a184c35e86c703c607bc1e1838d072e233a1c6c8cb073221141c688b30cca1b4415688c71092216c291838d11660e8c40d88150f761f6c9b685b107ca114c45e48498da61a121ccc34506e20e34459821904260bdc17a8399119e0df443894d529d90e661cc925c908b211443885f90432084c1ca8848908b17e410c8213108a233c1cb8849868a0bda422c18f108a17e410c821324ba0d1c17d4845919617fc460438d8432085c1c6887107160d9c0f083690d760f0c42d821503d21b0c19288af1082233c1a388cb10874ffc460402583160092420c219042e0e44877468d8b860a7a345c68d0d4e1a2a41dc339299920a612b85b3218a174a3e9c61702821c743b7880902ce4dbc321812123d91f3e2e4942e8f9b15b47cc46ad895a41a2325c36b06ce155e2d292788aa3191c32586cc8a7b06ec28ec09d229112fe24d84891f0110662be85670b290f4e30f858a87a339d44148d5b12050f3e36a91710769057e6cc8db10bc63752014c57f0d59009610c82170cf60dba00fc45d08ae25b200bc51d02be00a400f8025002e524a1e6cd7d03810aa60fe90df2581057e3e682a909ba00942ab83cd26f609b442083cf07a2057c154801707a6210c45d94d5018a21fc05a935f1c4a384c48b825708310f361e887cf02be147429e81fd11a61e343c5871d0ffa1f3c36d815f055212fc1e683d326be246448b8143258236b409385f90c1621fc493936929c624721e8c34905510f3e3e985510f9e0f3c1e8945508ae245241bc62302c91f4e07c8bd28f9f14744909213122a0abc22c88428f9b12fc48746518dca19422a4c61b11f1057e0af853d90c614762a482a882bf057c29e82a927c6147229ec15f05520aac420832910c24f8c373853d0052007c01280170b9a239c46a82a327ca22eca78865d0266524a3b9c6230d0d057e0af83cd079e10340af84dd05511cce12186e385be431a2a8c3cf079a103a0b2c6dd293d057e0af935510862454152845b1241057e25f801f002e023429e83cf07a622d42a88ce902be239c42188bb12321f340fd80d30a46050c37f87330e361f4c0b2812105520f341e989171b26049c305887f124e4da40ed891c8cc31dcc39e415f91761984116815502be0f3c1e9855119d214f445a88e71086246406985230f9a077c3b18029003e009400b86e3050d1f360bc8175123a4da443f466185521544311801f002e023419390c704a60b7c329855b8dd21b941594551908622ec29e866110822354154801f0aa20904014855b059a00942ab8271002e239ca6a887f018a226412b80b51c220c0c70346e384ae524a330c32911a914f6154853d0a9313747de453d8a920ca446a8327055224d437381e320b60afc19382a90c46506c49a81e90a9219848638235079e0f4c67486870a7a00942ab826d06ce0dbc1c7865d111a1b5415486230dce0afc8638235126a07a40fe80250aae09b432983670bf20dc4a52453d87a60f448a789491cae249c0fe813b0a791a1e37384dd0cb114f61d081770a7919862a481fd06520c9c154866126aa1b8c06a868711ad1b8e2a4832903fa198437182a310751b8e2a4832903fa198419382a90d0f0afc11a90c68cc30c9c15486610c461b8ca0d86868dc7034415480250aae0f3c1e880d301aa22fc49a82bf0f9d1a1e33080d1064e) (ReplayFast.packedGroup 6 0x23e447d8ea909323a3247dc48109063a5a47cd4b31d6d23de267914c8683188c1a048a38676228a47ac427084a168c27e48f391e623d40b0815b1cc123d66ce815d1b1d23ce7b98da091e31b449cf42b982ea199415c48ef824e133ca5143b783f20dd41db910491db41548ce48eb91960ffa37dc5630df6180a3f2c6e709b21f92474c0ad2245239e0c9870b84f21c2a471c03322e52386077940891bf15a488648dd8bbe0c0c95890571a7d236e644855e919b11ec8ac4797804209ba1e2c797078922a60ae8fa4894b129484746058ad61812429c059050912ae3de84aa883b0e8406a887303fe1072398c73122b9212e007927a89a7016c269474b87ba0f6c007854307fd178e30d91af107a12a42f1874b1ae1211606a917490831464892483d8c364e0a419ce5f04ea3d4a1cfc2ef073d1f0630686070abd134e252815b0212134c3e086f30f5a49a2097c159025d20c616682db21550cfe16682cf215507761c6833f004a0774429839b108220f441982570046005406282171c320cfc0ee8853004a20cc1cd80bd10611ac614586b122b9077619f8845071a0a0c1598845109620cc369838d0b6600941b8838b107a320c0ee4845a9ee211219fc845115253dc19f48a9855a11741c68283004a22a4a7582b30716233232ac6210ca92366266939691af0ef415948d58dce114422681e50a6a137426c840091a307dc28b8cd2919f095c9fe916a919b0e3410b88f30172095c70c48cb80da4b32464c50f2915231e0c5867b240611d41b548c58d764642461c0e70055230606192ea917f1b541c0936490030e3ca1146fd8ad6200469f4599813250722cbc6c70d7e194a105c20b0df914de2cc85370b2d0a1601882848f6f1604a62476b899e11843db41cb8396152200bc0170ed522f600b94ca8ce7005c3394185802e06123dac0170f6904fe00b813e9177005c8c248b9802e535a45bc01729b922d600b91509167005c5de48b1802e43b20b6c01702d922be00b922a8b3b005c2ce48ad802e4cca453c0172145229600b943e9147005ca2448a1802e4af244ec0172401226600b91ea9127005c84b4891802e4352447c0172345223600b90fa905b005c416488b802e4272444c0172081221e00b90428057005c015455f802e157a442c383267e17868af868a827b178409e48839e0209d4706488183fa50f242bc38510ad21fe0ff83ba909f1b5442748778daa469a233c06f08cd20be149882e90e30cf449a48698be23102431c119194d217e2b68a668f97051c3e5485d8722508242dc01705060e3478a419d86fa067242bc0bd271904f6108813c8cb7010432d484da116546a421c3b113f520e60fa9120906b0e3c980482f8b42509a3d9c6d527411bfe2f48dce8abb125c80744eb81ce51aa1e1c329262d0c360fe9394856f1b649d5425b861a1e32013c1792351009601391330049009e12d80270426085c42e886c84b7086410b802521de009c0e8886310ed009e0138219042e0094877838d0046005412d82b7106621c441e80c504ae02f470a42b784b6086410b802521de0adc44a886303f2086410b802521de224c0ba82af115220fc36d911b114e1e44334850d0f0e13ac2188cf8856f0094a23825b0432085c8778213056e238c431910e856f085c1c6825706f23d0a12dc3b10556009c10c8217004a43bc1c68023002a20cc41e80c5056d009e0e8882f01d6086410b802521de084c0118015018a009c8878892804f009c41c882f106a05dc290838d03ee034c10c8217004a43bc1d3825b0dfe077c1e187890ec61e0c44894ab0766425435583031015096e10c8215109a22443d98842804f20e441780eb0046005401380c50aba20d412d8891109b050442c455d804a086410b90ef11e2224c28c80b51c5e144c475425b907220d40ba8027071a20bc0fb80d301d60e9c10c8023042a00540628891016e38747048ce10606096a013c839105e07dc10c8217004a43bc1c682150f66009c2ae83c30a4634944778257114915762ae8835108722940a18858906b07dc1c680d3016a470a2aec0250432085c87788ef0286217a013c0250432085c877855d004e20d21e1c38d01a60e9c10c82150dfe077c3c4876329560ecc35586d9064e0a2c86383c311ed20d60b78175106a23c241fc6e122dd20e60758219042e009487788e3071a008c00a80c5112a0ade12b82b6905f0744417837506f22252417c219042e009487781d110c6238a19fc38d05060aca15bc219042a085c1bc8eff1e6a385405a883f067e20e4181884c804b0e3401282b704ae20bc42b42b790b6210c15b851111d5219e21b8f9690b7009442d882f0432084c0118215042e00548878ed71e223eb40dd94eb20f203ac6de87cd19663e5a42dc82f004a084c10b885c9087210c10c821706ce05fca234843905e00941098217221d20be15b802503a2086410b8381070a216c83a8876856f00940e88219042e244415b837306fe23ec83a888a856f07444888213056e0c9c19d834911be219c4ad81fd0db2517c3c687d3099e250a15bc219042e0e3401282b704ae23ec1b3817f004e084c00a947c856f07444888219042a085c77f8f351e720c0c46f834312b60cbc433425b883a0eca0b1c6e70a6500960e882190426225445686d510d2058c43681f9226a1e2c3fe825b05ea))) (q (q (ReplayFast.packedGroup 6 0x18542738b74a3330f949b648f783ea23da8c8ca2306ee28425c0ca9907062e028c2c135026e00aa8c0c6d90daa2e228a9c14322a545f6511838313ed45e63ae90b6a2eb2d941c18a92a2e31b641da516f9442049c54f515f809a30d2876c8bb21d945762dc85bb0f82165a8abd20308ea3ef22c1ccc90b0545460d589349f4b1edc7d24b5f96ca2d245498c9116bd45360268fb8a293158c4a15143830a13ea89ec021014a2542564c8bb159144ee15f864a9ed70afc1b34f6588ea0f42761cf651b663b24a048f6a9c5b19ec9cd4e179c5a3b0c70b82731bfd3b0e13b82791d851d9606b87649f3f10c47cf4f819afa3e027d5cd7d213e42bc7d54951a0da2542350c6d90d4144a6a728610a24f00fc6f15057a0ae4872314c6290b15389e21b84391c4d448605488bb030e0e727a6cf4d1b45447e36086cb0ba93c067808ec08e8f15f43a38d069e9b3d346d5488391063b026b4c6bd1ad1444e2a68402a21f0e7415f836ea21b194c9118658a1f7159c87d5107928a05fc5eb510583560d6c1ce50fb80664d8253bd10f14ee09dc13c8ec4a1db24741ce50eb8a86153c308504d8a8a4132097c031025d3d361398dbc97cf2f9c7a650dfa3ba3c6a86ac39d059e3ef279fcf3f04e63db2780cf0104e63c42867d34d09bd422e2d2826a95832ff48458ac106f62b7a79bce7d1e6e3d1446f8f5280530f1c01450cd9c0610c477249219f52248477950c584f238a2851c2691b32319a84ec2d71f793fa66eb901b1de650247f450978a8a0f6a849c14f0c5a0afc192508b86e60e045674bfd86fe0e141bc8bfc97af2f5c615837b17e541f636f869c97af0e041b98c0694632f5c5308a310656291a82dd4e522ee0bf25ebd29906520cbc5eb5045a86a295a821ca63148e27fc6488a5ca083189c190477182821dc48f4500fa83e0e727ffc0a326193f6e7ed839c9ffb028c13746458dae19127fdc36f0cea3a5a75bce151d6d166602485989ff30afc1ce4ff781364cbc91a49e5859e0b8c08f411d823a3c720c8cf5b1fc23f2c6ac819113c93efe3618fbe9fe741f46334fdb859e0dba7e1d1070ca6188c120413f818204fa1b0c5a506c13efe2d486269f7b19ec9944fbb85ae0dbc0c381830b393ee6a1580cc9f63026c1c782689b3300646cc4fab9196100a1b0c36104d50d0637483409f4b232c2004f8d8a8618ba7c0c20103853dce2c194e897ef185c5fb4e7b8d2239ea7acd27f03ca4e742a694e89eab1b0c1ae83209e8f0cf43e0865291d7150c4754f4391960ff279dcd2903e53ce62a790e69e6b188c19e81649e2b126c47c4f0591f2127c87a4effa2f218a42af4bcb9796313a754d28f00f93a7e02592fa9d374a042d44e978cf2157a6d0c54d1b4131f663e8d9702ba375a6bcd1e71af13a36244849f1c9d3a2e2f68dce9be3379c6f884871bd139ee34b86cc9cc3516474e4e5786be06ac1ce4e47987629cc1948bde9c7338e424d849d1ef538e67ba849f1f1938be24c8e829c3b127c24e8fce9c2b125424b84911fb5189e31586270abd384e0c284fe9c2309bc2aa82cc8b47168c3664e07899e4f226eec7eb1a7d37563e082fa9b6335b47e94da18aaa18ba6cecdc528123eda6ccc02102a112de25b81509a5f0e1452a44bb80da12ea5fccadb06f22fe25c7cd2f171e3ec431e8fa6971f18ec31f8faa945b2e3c1948a2c85d30ba47b64d5f9172194a6adc0bd0172260a69dc0b515a134be7b78f6b0c723da24dbc9b706f6272a107c63b0ac6083a694c40f096a1052692c4af0c5d33861b6867911b5334e63e8f88996739ec0ac8f3a994f417c7224bd397a61b0c0b24ca38ce22f4a64bc09b0c9609a25e5d237179525769328f6492b325744ac4c7d82c205647574c419f123a142488f8a986b02649d742e985d23eba5f7c2291146157c36186c70b5109161228fa897b708b466481f3111253a25e9c60b0dba1a725e4c26511b7009411488da977b22ec6514b978d861aec329494594ce25145684a6787020dfc57649fb836e06b40f949d1896e0c6c0a8495b92b60e041bf8b0292bb0e0488f495b987e0e1456a495993020e144e5495595d20dfc613495182a207ca4a7c49f1aa1252e94e8d5f0fd1252602680c8928b0e14615494380b215f49504941972e28a41978ba6927f50ac0644937822200aa49ac0fb01e607ca499ce030ace3972498d33705f524be08a8150925b2f245f78c96925730d41948bda925315ac953414d8c420532493c32f14ad248e7718e4104ea3d1a490c2791ca924760c38919830600aa48bc6f70a6d12ee25d919a922b4b24a0b4911913a03fa487c5b32959242e8558b40920b46e489390928eef17fc28a868a8e03224429fc85b053d0cd614780ac85d33a246de8f9b00b649dc38187090e0a1bcc3f4873d0fae4cf476b82e907c63e5a174c56508ae4a72127c563208909167d782e90a7e1f9c3f487070e0209147b6890f02c20cd41218f1100b20c0c1428f5905ba3a22122c24f05ce36f47448245050914fe29f824b1ed914fe174853f1f66158c2ca857d120914fe17482f305be3a247ac815d12161ddc383853f121f09346de453f806214fc482490b866a0c0c482c2431e210ba631f86391eda0ba47d9490381fa07ca47ed34d08e915a62b49112848b01641228f108fa3127c3e88ddd25b523ee0d281f291f3) (ReplayFast.packedGroup 6 0x24fa71fceef22023a942438e928f2f16941b28797195138d633985009be337c47468e351c7d1bee2ee86fa9c5b42ac8ca905f1c594e5613580ad04d21554010939aa6971b7c0b685d49c5b062c53e82c51c59438e02c857d21c548de20f8626a29f48ec33d8b409d034e747f94d399f7a02b48a74d2f8c424d2a5dccbb9272a27f25dcc37f1a5d04be31d8563025d29161968bb8878b3a0412982ad246e291437582af118a175481c8d69223e329c5e78e45202640b400880190042465c28c84ed02723eec9d78d3914624fac55183eb063e0b7c1e883c49a732f3c88f86eb082a14a469c5237948a1bac15781dd0baa40e42dd9237055a032ca37915d27d7137c9a68a30a46f0abc20a84d7081e212c2014d5b97ae2d2459c837716c925164a2923693c3261c4f0850f13cd0fae6ad83ea948b094c1578a44a7cf081461ec4df0a692f865f0832918794f962cb8d22a7b3397472f8e0d041e387a69dcd3b13814f561778252966b288c59a8b56a79b27dc1948a8ca76730ac531832917b1112e36a844aa72b0e045064e8786ca4e52740c2af03ba45746914e39a76628526eccd95093e3762717ce391d0238bc74353c593aa0cbc4b553bf816a210e4218ab313fa0cb456e4a5998c629641978c20a75702842144bcb870a0dfc5e5522b932e268c19789609a7335a45e78e4520724a4c91584f51a713eee7dd839c9e772a4405b8996936f26dc1c093aa85f30be49ab859c9a7334e40508f3aa75f42ac9498e44a6bb24bc9ae5315a62a28629d5c9cb06e626fa9d0c37b07022fd29cfcf791f1610cc7bf4d398baa103c4658d389c573bb42448e6c878b38ac7188e09078a3612522d4671d1e012ca824a3d948a29541bd8a3ca1c7438c2c95399a856031a944c2f725120bfa964c00f08013a3e7478f78983b3074964425b84b6254a330ca1516ba132c5ad4337866e19848405397817a02e44c353958b4a19f29c6c20727314e2e2668afaa2731bac89c537ba9ce4dea9c4c3c106c21b32133c267053d4cde2e486a501d252da7bdd3371d02125c7bd53838c4e0c8a9bdd34d07f64b4c2c28322a6d302e497953658b924d9225dc31f09760c725f3cbe71de54d96074829e948b0e041b98a44a6bf1b343db862ea6ab003ca8453418c4e0c7a99bc493092a3a1a47ec8fd24753cfe79f8ecea18b3db48628ecea4c70f041df836124c6502c81b86cd06363fca999d35705994cbe04d80cca6530a4ca1252b3914242fa376c6ed25654c5e37492b29233380c0c98e6c86d30da41b5826312314c3628f818b15814c0621c8f96a5934b245fd837d189d0016002949c9c2b38546b952a984f23972860d0c108012f3e35b8bcea23b010c124853e900717fc4014bcf979e3f62809c5d5207250ba737ce6f22393aee2b3857d2551276622b89d8988b11f424b8e64987330e4809847f1d7530e623e84971d49294e448829e845f15f41174a4d949a294c26484cd1495294e52984cb187929366228a4d099e30e296dc56b20493e7e7cf8e30a59f34e42ea48bd8b4622f41f79292a59b4d5c416495b92b62dec5a68383152d4b2660e8adca18343043db52bd8b92516a958cd3320a94a9e05e827e93a307a44e852a1a0aa3f1294cc44f2a36170495c4185830a140292ec0250372497294bd21f26ae0be2888c67309f93f3610c88ba9f8f53241664fbf8d8e3efa7a0c03f22212fe6a4c8bf91e8123e67e388f9093a3f32621c6e7188539867308deea527168c2114ceba5b21554675528f8b4610a293fc6dd0ca549ee9fa94e48b47167c2d1526989da11ca66ec4190ace337292bcb5d142a13345b15215a42a02b26f3c0411bcd48de8ba8b48a2330afc88c5233a1ce0f42915d42f243b04ac366521b86c64a5c1665215a39a417a7fcc2ff1ff20bea80ecfd11d5a127c80e51278076449a6f3c039007a379a909ca1f16fa132c5bb520d8d8e1b142fb88a09b433684366520b9142114a904c6c508a548060fa81270a2a067246cc6d911b147ae31388b493a3078c0e048ef80d62742292c1f511dd1076292841c825f122c09748d9865e23623b5c6d90ed522fe28588bea3771b448dd47b5804a1ed28e1c1fd23d541fe0fa907e9c3b125c70e4f5985323d623e8c03f0fa1201636c8804906317ac41846758cea470a164c147059121063708840a3e713b42a284290042151c23b51ed8112021404581dd0055160e11685828fdf1b4c3f745d783ea53ea1e4c1f50bad02461e48090a3770cb48dd51eb89925342397c3a50e5d47760c194daa0ff050c83f516986fe4e2a4a6c4cf12993f561be916891334f6444c416d804a05b27e7d3bf221d3ade83e8b5497032e045a74e8f885a3dfa70ac48d1d6d35ce7478e151ae53a3e7e78fd5093a3a3a8d4d1a91f153ade2498eb690c70bec43182fea083410410a831c9f9b121478a8fcca35310dc7bc48b5a7b222d2713cc7914c60cbc6154e219c4e46a421d8e20a3870b1c1b451b3804a22728d4ce271ee9461e16283668343461c0d048038daa48cc40150f5910e13027e3d0f51e0a3f1c47c48ab910e12b40384895a3c201e242cc85911560cbc44a51a7a7fe2c9a77fceff0d9946468c88a12a3470294212519b8182030c015517da2fa284a8b7d16f16f141f654f8383171133fe1ba8cfe96eb19c483e44e783fa1b641dd814329a2)) (q (ReplayFast.packedGroup 6 0x3ac10394a72672449426b86bb24d63f6c27f8e810a8a15543d08471222e06545c994c519364eba182c2fd01e603ec0268ff7009a104c075912509ae1afc3d0951b0ac215142a3909b1b9e445c182842f1b990c16a898b931f3253141824d9d85fa54547c08d7d292e367410391250d763f6c84b8e80832b06546c55515a2b636760758d9d086e445aa89cda51e623b04a048f20aa132a9c5b04f179ada35447364b6da94618e4a4f8f991e652c665908b3116da2d0c5c38b830c2e16dc2858b188d3b1b8478b869c91d323a47de537d92463f049be8d6e9b430d847f98d992652368413653cb92463f046b794091d81384609f888701363f6a182cda31dee39b47728ec51dda3b1c01883049b3b3f746ce8ede958b4f2c5a943799c220de4562837315a50de61bc837f17e9444e060813f110e51426a3c0db01be444c6a35503806245228bbc4b11b9d3a1e8bb8e870d99490e9218b56aa032e4c03d46f5878e016c37a4f298af615fc79454fb9c1a15f472e52efa5de341aa7ac5a31a8d48de91b8fbea6134c242ca4d2d84ee34b29fcd0af27f224428d9c1bd236640baa75c6bf0d8a1a72a70c6af0c813d967b282faa9bf3ff414f539d81d625149cdd39b1dad358e9ce8d6318cd537655189450ce21ffaa6dc7b70801514ea298c60a4d703646a388f50a8a1554935503d8dc21a742d286712079535e055915b026224d2a68c47505f5533e31d8efc985f30bc78e539b9b7a3ebca048f9a97ef2d6c5948b4916c62a4c5fb8b6499f33084571939b19f1532e10a806f0055531688b94c5204a127475c54c5a946531424e8d97182e39b2a62cefd1bc250247f751179bb63bdc7f5940920413dd696f911691434ed498888a09d073dd425f8e82a9833d6c7f08fdd1e36083c7bc4ffb814a109a708cb4b152a0dd459d436385b63fea051c0a326ae0d8c708505da94637845c9882b1df9313622b8c4c94d329a47ee85631fc119d682e8674a97f09cc7a24ee995463ba44a251a389ea468aa5bc01922255106834829f26ca5102a59cd7d213e3d0aa56d06904a541f683e838106fe2c5aa52cef92947159c2b18efc8ceb19d42af54a192423e7c31c8fb2a5b74b6c840549f9de618e477e530183e64d5c72d47a38b0a100a389c7a30e252d469808e32966f11645b341b7819606dc49f4b27969e2c9c5a881cb166d524e3e9878ca917435428f4e8d81960124746548991ea13eaa01c96108b2285a9fdc0b5162d4fbe4ce897b132626944d193ff12c14afe95f89fca07740ec5244f71890a3dc20cec5170339160e2c18240a22f10142274e6588f639924c5c50713151a0e36886829c6b43ac91f8e3481e307fc88b80f09a97352c17f52a38dae1b4c58b521b8142482a03ec707001201f28e1c567254616528bac249082933860279330841702bc03a820a95370d0c6704915922a212a495ca9b1255134e23f84d29e0b1b647824e15898e38520d4c02527f5043e08781a89cb7028c90d4d799cb6140c6bc5121865e470a1fac5c507e934be3738d2e9eb31b54a6f426781c2099a2d0c1eb1eb10a762d0829c926f086449b491f83ba0abc48f493b83ba0abc49d44e7865e139a2f1c1450bc5419600c912097df084c5f74f47865a4fba3e9c32d0fa522ae00788aa99c3188c7a34bdb842a2f6a5e4cbc919c122a624a88a89e2b13348324f05899e500a533ca6722e9396e1ea8f049af30f5478a45af864e35e22d6c5ad0b5e1f625e5d32928d52e6e5e5884295370cbc54d4a2d945a2e6a725c24d081d37ae6f58e5b0916392a380c2c70e01520e017937ca78733dc02c80ef2785520611c829ea8ff4c140f791cea8fb08d429f5479848e4d941595477a6521b32a3ac251081d51ce82a82b2a8db02dc4ce546b8f2e1b32958d2b126c90fbe1f782b2a8b708d4159469f8dc2146434f429d853a4e72a2cc54d0c5d515e11a934ca6cf09249b354498c76093a275c0850476052c27548af8c4e22ba9d3d3a704a550fe363853ea87b103ca1ad26504a5401e26e9006a83f5224a4089bf06ea26423fbc6b50fed42a6226844f0d7e507a1f7d0a91f8a0a7a0bec3ef0b8a1132054c17d01514aae228844f0b8a1002643c9db099a27764ee845d08b232324eec9f108ae27724edc9db08ba116464349db93d6115c4ed5259899a18540a192ab095112f692c84bca00b3aac80c848b20094d260d881a720d942b6009934890bf42b442f8edea85b18a422945ef8b0a17baa13c205038150962ef8b8aa84716049284b8b9716087a00bc629002e113a7a1d2c31e8550863709124a83f0794299541d93b2278c22c8c7ea80b13244b853fd826e221c81753fb916e39ba564c13715914a861698a7ca43b149c90e50f9a542103a6c7c035007e363a300c6390c0139ce81793549cdf07ac0f281c086fb02dc4fa837d137938fe6138c7707062ba2461c445081d18a607188c287eb0fd43144d939ce638fc6c990f91cdd366e6fa80ef1b351f563ea8d8c879f0ddc1e753f581de3e629f9c639293913462be84d0a39719bc8e550ad90be42b29f5c9d708ba31da9d7caff08ae2bba9cdcc6515c6143c62f538ba80a4db2282c5110a26141458851958a22144c5764701858a1c02485c2d3121623e2580d38b160144069fa905aa0a34144484490b921648ea777cb7116960ddc59d4e8d835e) (q (ReplayFast.packedGroup 6 0x104c1e6821901e6030c06089fb26ae43d467c419183220f748ad8d7d1181065604a91f90d7a1194193824b06760d241a28053059e091c28f8195292e4ce4a53833f08260f7c1fe895b146611e623c8bb9099e19ee83e8c4f070a2b7223cceb7099e45f21fecd811f3e1beca508ed7293a3c421efcd470e32130219fcd9d032106568fc86bb08ca0864a0b81950826105402692df1b7e061425c892e832b47e435f8465040e4e740c892df07be457c85f88ea812b014c1a283490676092c1518247059e081c0ca83cd059e0654153820704320c9c07580f3018603049ab919b00aa02544658e5b035a05fc16685550a8e10a43d0885f12164c9c6a88c171b89025610c820726ae466c02a80c3054e0abc0759451109a444c98390a708f2149c88084df059a103c1a687a11cae1584a18946b067e3d3460b95131d8a39b47718eed1dca083404a810900621bd219fc2af098e03ac7a0833f073241741fe85ff17190ff622b8b7087330abc1fe8b84867f0cfc7758efb091639aa19fc21f182e1cec6d48eb11b950656167833f2672529c06c80db032a0ffc2a6826d14ee0e64a6e84d70b0316044ad4399859e29dca53933901b2036c1ff854d084e35f4a4b8399080a4bf21ccc207059e0ad4157867b1e861d2c85584ad07310656a538207043203ac27f939d09ae103c23a895b0b022b041628e2d1222147ca89819500b253122c0d17d1d6e2e048908a91234e2d5a27fc0eb27350c1615780eb13be0ff422b83051e822d2c50b894d15290cfe10382cf01d603cca0b833f0b02251426b8405125e11d449a930112b6242c9868d92867f0abc1678581067e13fc202885f059e03ac7888dbd1f323b5a1ccc0eb1b262dec50c8b2d167a2de41cc8a9689ff03ac65280cd009a217c78884ff1dae1f346de433fa82e0ffc2a69279282e0ffc2a6909b0a9e338c167833f0cf6101428f8f928cf70b3c3a594530a3e242a1ffc3ff09ae100a2c0d417040e4e7426b840f125e45321b0c8f1061b1abc9e440cf8b02033a029c24704960d241868053082a064642f80eb09fe3c5c6b68d511de6368c77c949f19b1014e125830d03220a8c17e80530aea0d8442094a72672036433d43618d2205c473d839107361a5ca239417246a05c41a4833b10820d84a8d90bf09664d7c2bbc55521310d861a490a70b523bfc26f87a328e9014e125830d03220a8c17e834506920cec2bb8053040e149ca53933901b20d84a4591970cf7109472243619afa525c10b83611d0220bc488854d0aaa1b3469289e48aef06fc293839d01f6368428f84d71a72062c25894d6861b064412382a304960d141a4833b0cf6544417e8b3b292e0abc28182fd01d6081c8fc94a726721b3c35e86bb01b215dc260830d23b6146c633842510ca4e8c6b78fc116da29246588c4b191a32b4a438c189493115c2e78bad191e24346044865855e277c5198f411632133c22b8a16861b35f4157850306e20c9c28f8fdb09da095437d8a33061a28045248457162621945424a4994da2bdc432c0bd10c9280664e845719010c36157830d099e28045048a5118722a1a500c45714de28049de8a48861b0abc708845714e6327c61d8aff188a0c32708cc2d15de0ed4622d0ff254d30e62ff88848ed73e646eb46fb855e277c5198f41099e27dc5098a1f277a288a2bbd497294e47e435e8d9d08264ce406c86bb040e35f46c0832701d63eac2a1854d0a9e15dc3d0826d00263f6c873851b0ed64e8c6b78fc116da45cc77e8eed188a1bea3b5c207292e529c8fc86bd1b3a104c7d5854f0a861e8400990e7055e03ac4ef876b1e8206545b68c389b3b1d2c261920f01d63fa259dc0f301f6013461a81bf288e505c6718dbf02a2384435d91f88cf7064412382a304960bf41a2834906763674202867b072205c473d951b167536fe0268c3512692cee20284c70a0603ac10384d71082428c72b8d81267203642128dbf03970abc7a08b270396115c5be8b21170a139c50f41cb96d62cec59581cb16d13d065bb845716cd395e8388f8d204d19ee26382fd064e03ac10384d70a4e36846c09497294e4ce433d80d9232e476c13484250ed636fe49193cb1ade3f04a8094090e0636fc772476b855e277c1fe845716e22dac5a58a1716ce2da42ff876a8cf70e7428f8fbd1a7219ec740882f0bda51643664da181e606fc6d0948a9b3b0d24075915b07ba0f6c26f8d810022529c2a284a30e9609b49be82af2a110ff61578b7716a62cc450f8b870c2e07f42ff8d18860b10ec7068e031b1624cc7cc4191a8420c1412382a304960bf41a2833b07fa06447c08d9d082a35f4a4b8207224a135c35d8fab1fb615347404d9d880a119267cc06d02a1064607d80f305fa03ac23284d7080a217c0c8818f20f601b40a8810123c223e427f84371e823ad227fcf1b1dbe3e646e2419181f60e74a0b8ce3069a054449a8fb9031600b423988f9032210dc6a88ef68323064476f43fd860a092c17e83fd09fe014c6be9497040e1194a5993f9095a279227fc3fd060a529c3a543fd860a092c17e83450692456c05582af06e2449423286cf0d7e13fc0b7931b0356395c00790d507fa42fc84c854d080212b447c8cf887fb0ff425688f928a513fe49a8471896a137a182d421048e0a8c12582fd068a3674a3a83051f0235f4a4b8413055e) (ReplayFast.packedGroup 6 0x52e0a5831c853f0b9c17690bd05ce0a7c126897b05650a7e024829f019117de5f18329187d16fe51e9190853f077445b809b0b7e1b1414f45bf8136077445b85bf053f090c14f45bf813600640d78b2d034a077445b81f305ba0b9c17986c70d7e0a5c2df94cd063e2b2411484b10bee1db2596c6c103ce51842994b19995e0cb45f647b18f62341a57ed2b71ffa0702309c6131dcd0a76226829d089d2bce147825295cf3f2c7f0848b1d292a860f481ed1fe52a7e0458414953b05c482d4a9995924f0254bc0252146255c48e935d1acd20a678882791c19174e22b837886f7020436b85b306f619942e98637105124362d9890c951b07d49f447ed951a098c15f86c70d8a4f822e9c6650dae48643f688150ba618ec3424a958abe224413349579b323172324c64909bd19a62ee929e8a430e8c28486690a42255a549c60b069249fa548c3490cad2a3e004807520cd2a36010801104c614fa2b4c49f0ad12a2e233906894a74cf40ac8a5294f3064c0494a53a1120002524d29d08b634aa4fbc1bb217527960238065080e023203ec07d0e85277e19e88468d9f093412586ce9367092c126897b84860f161f183c4920703d4481492f9a561e948fe490b9122510a480c6bd12011bd602c86f4886710cc7c948eb87b60f742a192c88ea34adc3a84433a64e52fc7a7827308663d2244ac60b09bd21be11b82b290db0acc435c29504a51db610982b30486294a3a8cfff03851d268bb81f28d532e5c34d463fa4a252b231ecd3d0c7e18f477d46519966369a30cc1eb02fe537a309c613092a3992309ced908fe398a2decd1f07b5148e48586508953137434391ad1171097655190dd1289096e0dd9516839f13bc44a409393ee2a4c04983b1039e2a2c4758a990b7a322c12d8613153d096e37785d481272a4c548874911d62a6412d85f90e362a7c12e897b0dce16f404988610baa2a72049c8eb1532096c2fc8a910e362a7c26e89df01261d240fe81430f1a1c743dd9137095201cc1f2841281271d240e78a8b11d62a6412d85f90e362a7c12e897b01a607f41d381430a4621bc43586a90d6a186430d887f0f1a1e443c4871d03be1d74405828b012624bc0fe8143258244dc082807500ee34148de474991d62a6412d85f90e362a7c19393cd0c461a1c549471b83fa133430a832f1a3119d637394f1075a4f8c85f91252a3613cc83490c1192a0d74863425b91d62a6412d8a9f152e073c545912115220ab4309ca9d0b6626ca12ed3e31525096e1a48a930463137432b41cf91d62a641508a91039e448454b41cf953e0d245498a9f09ba2794151897b05422a440fe88eb1532050c43686870cae310c309861f151a46b430587c104622a5c550807309961b540b58a4922aa1c6c13283710eda073c33a4231953e2a44141814310da182c3e08a970b36132c7c38db500ea29241a682651e7a09743a887490dee08c412d853694932a845488a8f073a0ddc7b449e595260a845488327065e4f343b98a9e93bf23ac54c892f89962a5a475c92f153a1bac54984d723f225ec2de865111d524be2de8a9315e6194626b83ed1dba3fc422945bd95261afc4fb8651152e16f44bd91f909ae24bc54c45bd8b7a23ae22c8a948ca31b1c4368a9f11d613742dc85bb0f821942475ca9d153e4f8c4bd85bd08b62a522dec90b13ee16f454e8a9911d6277c54f492fa24224ba4efc5ab152e44844d948eb8b7a1724475490b87da242a4d9c6150a461b5c54890bb0a062a5c0e8837124820e2c5508a8f0bfe199490c90c8925f0aac548490b8d7e1b1c26b89b291d74f8c64582b2918346aca3b48659bce449a417d1c522691e8e2b58b8a8e6f405c39b8fd28e630e8c06987308e6f10f472a46fb8a3647ea37ac0331a611b3e12183c48d3f06f496a469d93aa02d45754697896a33e22c0c2e3254114067948f1f1fcd13fe0e58aec885f1a9422a81eb03ca07bc53c8f7287fb0e941d08bc087eb0fd433943c3936a272c4fa83c312f10e6678893691f2d0c1603d90e11a0501561a480548397145c2858ae680ab015402982e3292e35f40e38055054635f402982e705a60b8c0e58a772496359a0e5c05500a60b8c1a2833b24964d541fe81cb060a391409587fe860b529c72284270a9a0c144a383ff081d0c169dd8bf683970ff4281924b0546091c6be949705c60d1417382d306760c9c02791c922162d142a2826d06ce0c14a75951119da131c202951b098a1a7c0e543059afa147ca5384270a021aec8fc84c707320c121fed355068a0b9c171833b0d462f3c8e4910b0a86529c23283ff09ae160427f41c78402071c09a813723650c967df832480ab014c2cc834505ce0b4c19d83fd004a012419380eb040e0a8c0798935192e192c82c941521860304899919b0376131c44380551196449426f840f0d7e1e84a1685610a8a426c27f83991e9a3d3c60b842f1dc90e661cc84571ddd0ff6171805287bf142c64d8afc879b39140568736867f4f8c8ad4195832a3b4a04ac09b2339014e1258053012a0cfca8882cf05460d141a4833b098e1a8c28188410d3a4ce4a53801300420b1481e842514ee39141ee84d703950cfe04a8053059e0cec103869d01e64d5a0cacf091f3236e20c8c20107990256125833b0692014c1678095040e11948fc86bd032a0a9c5a082470322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ede09887b68aa304c42a844f7826213da03cc13100f1319e0988c66995304c46544c45826252f2604c131285517b609885ec91b704c4a72488f826253a2438c13125851bfe09886fe902304c4829474982624782366c131111d1a56098906c8c9704c44084607826241622adc1310d9907ce09881f28aaf04c474543fb939e2d6c05a8ae286bf04c43a44217826206948c281af119501c6098809b11b601c4579825324f209a42a6835f0d2a0904035821702fe245210bd2790a9a505410b8d1f05e90d7e93c854d013609a42ab932906be0e2c1c7821729e221c42ad81e303de192a10bc131048253a407d925e80e34914604841500e105369d08c0b06e630da038c24305be012c177814d1d3e026c10b82a301e609a46b381e900e1053646d8c0905be181c1778e9f01360a8c079927904d2359c8ce854d26a605341fd4c098262026c99488db0aa2155c1518e9e873f05fc1cf48db813643ac36492b704da2bcc11382ef11b605fc8304bc585da46323cfc49b0f3d09c60988c5d04e12b065608bc497cb07f465c4be1a15620fc40b8bc581262cb667f924294db07d49b544d18ace134251ac32f28bd0156098808b00a924ae304860f0abd237e60d845d283d237624984951d7904a60838193025121e6932906b1f890d8e1b1839c85fb32d417e429da39a02b414e47b1809a54123cfc4991d791e5609880548d2b00943118c95270a4d0c11e860d0c0e3a5a325c1312052092412381f301fe48d444987950aae4f5c04d854d0a8a15545ed94e901860c5418d864b0d9a1a5437089308d2b1a5437386108e13397c7d982791df91b3e0988c448bbb0ad49fb41098bba122c0848d008d4f1a9c34246cba72e51b404946c18c7a3a4476543ab87562f1451a832b14950eae5f08a74823b0474a6541e78c763af2098c3ab03ce0f740984595aa32151c91243ad97ca4b021d5d11f0262011c026909f244d07c6495903b14d9079e360813103ce14d420581f10262332411683a987c6094a0f8c6c10262079c29a86cb0baa102c0f8824b244e03ac99c90270ac234746648f9919a10b462658caa83833024a3492be82630b440e08ccf049a35940988b2d19e107066a981c1087233ca0e0c2d10382354c126824b19860bb465f8cc905de0b5c66a8cc1093e2372168ce6b0d9e0b4403992270156427a168c1c11cd61b3c913824b1aa60b441d48cf11a6a350c59682ef1a1a35ec0ac88de875303ac1258cc900b200d40f6807b0e061c24823879f1a0e332417782ed075221e46a443a98ad218ec67e41ed80b200d42b2857d261107060f381ed075a0ea46bb8e6b049a092c367922701d60eac2ca8cc519860d543d8921f01560bcc0e08a79197d1ec66a982d10f6116560758cc90afa354c2b283ad075200d402c807b0e121fa42ca863106aa35123d8ccc90afa15941d683a919a2351469b83550c621ec21d5cd5319920eac1688cd11a6e00d41d7c05925dd0eae1d583af1a9a34b49378d609cd733cc6b2c4391aa534de6648d651a6d33ce6798b2d0261399608381289cb717a49124b019602132c2678b089caf18ec6814e4f9cda09cc73e428580b20a1431c90e1049d38b67938f109c2312b47084e1d80964cba708d269004241ca5f1c25725d115765f1855d093a12148044deb83f234526f4cd731c3a385424d9018860b016c18241b7986a24d40db4dcb9a6629f483b4dbf93c2264428489ee8fa3365c6d78de10fa237126dcc04b019936d612a90aa9b5328545148a5714c627fc4678a3e99b3502c66c4da78182069444489349b4316cc1464d9d82ee463a353c6a729c1364e910854324a533ae8f987a10022004c6754c81866a3f0203ec03d125201f49164a95854e464a455c01911550d0e1a18c808797008c54a421187960842550c1eb1541242e10b890a9abb07c4a7a4d3d965a3a32698c385254d1e5e35d879691272cb44494c8d8dc23232432c3d510c934960c191869a3f046472d42678b86099a062c049018a23ee0d78b2d11f50be617c82fe8bc7178c8fb4d09875e4b32682c01120c92fbe1138bee99f30eac9ae470184321c0200bc043002d33b6845939499b30ea49c4413f840204fa455c01d115532ce2b594248ee30cb43b846018ac618023cbc6c50f2d0da60128368995f07ac94c4bb9977245f2656d0512479315e22e845918ad323e37382072909323633794189903188c4514c4b869245724e9c66313a5311662e826c987310a490d8422872710dc1c94c0983ea07dc0fc896896cf37ac5b38ebd090a393a5b3c483093a37a2486c74d19ed139e369890c811b011c205808c87f32d9c50c8b4d163a2de42738b7282fb171422683f9217e05f44d7817d0a860f847224bed8dd64b3a5f1c55d20092eb68658ed10b512e3617d81a324752e2e2b387c708852e0623a887986063d8237ac0432a0908ce0198d090e7a1bdc2b3857d22b2435c11984cf0de908ce2be80590066342439d904704661cf437b87430e0e159c86b807b0fc61bd436b887896db159c0198059279e342439e845d1ab91d3602c856700661d3482387070fc201ec22e87e2967703bc41543f587ea3bfa48ec0ef229101c6038891c963307ac0f281c2950717a48bb4a3da0d24d94a5a944092f74e1c834831e84230844946476d9f8a0c7a14fd273053e430a173cb191505) (ReplayFast.packedGroup 6 0x74a112c1bf03760264813854521321584838804d0ef20f8c8ad841b152a0c44112803d0062368a188ce9d1cda3ae46cb83111d31089684c804d044a400c77e8de1204a3fbc188c4ef1a2508960c79099044a41bc38886f306223b9477c8da31a263b8a188c48b1aad089625692fb1dda3e8c1888f4b0f4a0892256c0eb1dda3f9480894091ba50c467fa8fe52022344c6e9410f8f2a0bfa04cc0990a36043a0e9c2ff05fa33cc18882cc821f032c0268099186a02641f1804d0ef2043467180fb22b624d40878cab09ae0544189831505f5043e026877907c63b62086c139021e49cc08689348133456c04c804d0836409c2a3854b095a1ec4425929103a6450a256c18101e603ec060835f207e4824a444099809a511c06580cd282e4b7c07980fb0132384c8a185f106bd111666081b5127d072e0e5850d09fd072e0e58c72883710148ad8405095a23ac1ee800f00220f6c20d874b0a8610042598e4d086211147fa48eb895a23ac76e843b1c993b76202841a91d712b4202841b201912b620284ad11d53b663ca82529d6f1afc2284445888a34326dfc29704a5289e4b2845903e119ee33d8eb693c300dc0188d84931727846df8515131528965138a24990f321c00fc01f14d611644ba4d479f7e0c7a651c45d08ae26125fdd37b11492f6e1b2826e948b0e4465141a18a2e068489a403b807600d40208d828ddb013404e806f0b12085496f80c9027e22ec07d8d4705462f6a071c3e318220bfc88585430a8a151c46282a504a6038c944824123a600648f740e385fe35a488585452392102c027938505ee1bb415781dd054a094c451826b062a34f453b91a51a0202840718739148748ac517c459142f2dbc50b832f169515c62b88cc4945b07fc0fd8a128edb3c7420185850ed9289e517832f148928965218bfa91ab167459247f3835a030c0608889126908ee34786930ab5052e11d814a8fe328b45128a268d6305d412b86b08d6b09443ca46a7a3b60e3c89d46418c9a1e52073c45101ce23521f3c6d307ce20243538641103a1ad43f943e78da61fc440d83e69da70e5c9084ecb8cae29d203ec56300f935d631c803d125245cc3a0853b0fd635d2762c05f00c2347a55dc2af157628241948ada878b0f141294eb1a14a23d222ac05f08a9399e733849f1de92ebe5d79260967f00cc59f4eab93f643da751c2fb071e32a24d7c483090a3af207bd2f9008626bc98f80f70d29097e0ba817304bd0c6e18d81f29d43026c8df45cb8546172a748c4b319fd385614882689bd34adc923413f81e604fa446c2af03ba22326b9c77900264a6a5c8d51b17212246141838d11213326149940a8e6316a4664408181021cc2397c0810e5d350604092188e6b020439a41df8102077a35cc0810d71208e04088228fbf02043ef47dd81021f723edc0810fb51aa636e86a89a57102c8e44ce980c246da5e9c34917a51e7e70a8d731bd21e7c7554bb58502354421f4bb383c2459a5d8c653172e188c7e34baf8ce646da0e1c51b030208140e148fb865a32b2339c06100be23ea2cac1b9282913c6202859489df1e94938442f89e20d7a1faccc907ea13cc33984ef0b1210ba32ac4d90dce19525d5c0df027e54aa217cce9085d2e866bd8f1a973323148424b91a39a0aca58ec6c502561142554c1bd217928ae2fc87e4935328ac74689a908ba11645d88d41175528ae5548b1d17323a344d481ff17661b645c88aa917420eec3c688090f761c7451585cd1756148c5d784cd0e364db4a6991370ac6412c6954b999d1a11644d44b9195522ecc515832f16392aa65548e8d05652aa65d88bb30dae2aa258ec2ad17312aa63778e8d13520d14a6681d115520e5c1c58b1d03ee2ed45c880b523e13a361518e8d27c62e82746cea1174228ac7488bb3065e0abc5d886db03fa03ac22b83bb1d1a1e3426681430e3a1eec960816b26da00c47454ea197422ecc5158e91065e0abc5d886db03fa0eec3c6880929a6115c7464e978da647c2748c2ab05462e62746ce8d0a460a8c5d54e8d85462eba745cd2b00b6499a743c4d723f13a064148df29cf70a5c1594da794be295c22d896a8abb369c2ae8ea31d7939ce1aa93bf12c939ae11192da8b8f0acc2e394809b9f0acc19d947e898b4be4129407980f213126d3c55d200a3af42418ea09a1749c40198d0a9af710e470641318262369a0dbc131036d35de0989332952f04c454b4a8382622a0a1fac13107e9359e0989376953304c454c4d6582624f024abc13112ad358e098913c953b04c454e425b8262096a6b0c131269131760988c5c839f04c40e749038262240a6a9c13124c5230609888c080a704c402941c78262071a6a6c13129b510be098842e9a9304c46b140a38262028a6a2c1311d0d350e09893009a6f04c48514bcb82622f2a69ac131273134b609893fc959304c45644d1f826239ca68ec13122013436098921c9a0304c481749fb826227ea49fc131127d1e5e098879685f304c417c4cff82624d7a67ec131251d33ce0989356827f04c409f48bd826222f2678c1311b9d3356098907a8b4704c42d14cd182624a4a667c13124f533260988efe998b04c4894495182622542661c1311f4933060989150997f04c473d4cb982623ee265ac1311ee532ae0989028922b04c448a4935826224d2465c1311195)) (q (ReplayFast.packedGroup 6 0x1b9c37d8b8314564f72186c32f11e2133c1864361868e0ce48998b870daa07f41dc878b0ffa1e3440484c709b22e141978360868f0ce48998511170d0ce60498509170e0ce45a98ac5226a1e443958b77281a2e143738b611d0e268428a80930a964e4219cc509170e024c19c90bd06e20e2c5a18175068e2cc42f187830e5620e45bb434781260ce485e838b168605d42848b870cca0dc40fa8347170a19545bb82ab0bf20bc4093883927a226843968e850e460c0c35582a10eba202c59043478a122e1c3f28092867314245c3809306720d1c5988b850fcb4ffc5bb45e38bc63c72284c5090c161f92284cb77170a024c09384cf0a122cc41968a6d0e3a1e346f5835716a514263708b851cae024c14d8ed316a63b742848ed917053b76a4c894c853719c49b9937110ba156c0c3829a9db3053c04986e11cae19bc88c855b168616ac0b889a10676515c1918b21045a202c3b1872b0a26024c0ba854b231d29b61968a6c9caf024c316862116622e140a0832d06ae2d4c6f5878d0e3a23dc5bb45e3856a0afc8ea8b42821746bc41e810b0bc5385670a863b1bbe056475c4e159d7a05646f048b9854226a232cc8b90cb121d64ba897912c2259c2738962838b42f4101818110ea043c0e240ed81da236248ad0e708ea4772366c099081d193e28b933f07064622087d0c30376469448a81bb035e42ec29986bf021e025c04d9246821f0264327810f035e06e401281a5026a1b3410b9282922b03e417587948c9f193c0dd81af0a65043e0dd8915018246940dd90bb021d24560dc8025034a012444389152309354e35e8532821f06ec0d780491a7a4bec0f7810f0a652ff636482fc965b092c53b45afa3ce16bc7c44899a5962262475cbfd165921962b18e56839f1aec0e74117851e354a03fc11700fd154e00888ea806f219401b423f8aa608fa24ec6db0939027e04f8e14967f010459f4a3583fa28d2550c1e11541028e0f580a29dab0bb41778ebc8be7474c0bf85f306cd082e05c820a9a0b181c94b4023804634123a8c75115f935266a481f29d670dc47744e35a9da38d248ec02f123925ee15f897a9ac702846b141cf8d8a073a0e3c1c725d53a960a68eee950707bc54140a383c2028a741c2bf06390d761ae839c9c1323e4746435d86ba0bea6b0cd6126a912067048eb31d2612047524e099fae126c80544b9a4da4cf203fc4b91e7201fa282c54b134602f44c743df8a0a0f7c5814dfb86e20742482d087039a24126f4c397278d379e0ad8e849b6309547de4d9f9ade4f4c0ac84449b1f0a841204d6d9d7638226abc3bd21a934d604d942899cb362c6d182791b7923ae010809b0a7d12567c484951d0919ce0218ea1255e19cc4754cc383fe07ec5284cc18772446c24e4cbfa2422c2a658c6d10bfe0ae22a0c5151fa90c4e3738540847f150c2a6823f26810a66189829903e5325e2b6944e990f3dec7c44c359b6235b474a84971fc100ee01d8ce51b3e00bc6fd4bf9914250b2446c56f0bd6223201bcde71bf600dc73146b18eba1dec3584bdb8026003c19d8150971f31946108ae31922317a54ccd9903e504769a6811d27512a5621194b7084929c618b8252935f16945ed493f9b4645646e249078db21b5c5a947a5932e11745a9419d8da6067225ec5f90f2906ce8d0808b0f4a06cc20590c3019506ce8d0840b04a249342b78657171e15cc2a287a5080e022c25e8a77053a27746b488c529f2241c869826d0366492a477d21514ed23ae01290f1013606940d789370056325c14886068f4b093412880470ef20bfa280c7790cad12f68d084070816011c126825104921de417f8b8f0cae022c01282f72662044428090c3040a205ca3790d314e21afc25e942d190d14062808fa723863b52388cfaf0de34aa477c445580ca115203ec15b092e01f22f8c7350ec20a2a00ec00f003a006ca0b89108b97078c0f790351ac90fbea3c83ee8a9702dc05c80928a43174c5fc450d819a366465c44ff963a330a27dc72f0de112fe8858e8483633a0c25f8f70834f069c0d881f289f332640bb916889df01046c744ad807e00f4987449d8db21b5465844459bde39b413a8e7c8623307c22c89c083a713e427d417b8d7e14ca08dc0c111123352071c11b2749026602681d301c60c44222825122b602640bd81ef260e078c012833b09ae212c54c417b888a0c4407181d3009a1de404c90270a8e0cec0bd849d1a7a0bf224ec2d3059a08148d8417b840a05ea222c0f901c601343bc87948623038c026877904a21e54071804d03a611140f783bd037e06d48138545071e469429986bf1bd1038e0e9804d06221de424e93e501c51276188804d204e30441f1877903a60bfc0d780990a8e127497d90bb0a661af435d86bf23a6373c944449d81f2074c06080fb062200941f1804d0ef20bfc0d291851956094a188c3e303a601340dc81b5088a07bc8138c110ef2151c1c782fb19e60b3417d8225862a094a0e9c3e3009a4cbc06580f901f6456c04c84d7217614cca1086bb0ef2074c98d941719c632e4887815083a703e43ca9330821f1afc923410d935e405424e8ea6818f1b5c290409981320894294851f009a043481385450a8641c43bc83e30836031c985884d1972338c157810f0b9632fa087c8ef1db1031e02687ff0ce2043c0638d35012e) (ReplayFast.packedGroup 6 0x2f7c37c87691e8d0d5e05989e3187621cc3c8872b027a234457f420381da29cc09e8aff061a0e1405989e3016a07dc0e8838b054230344d481750cca45ac06980810f061cac387819902a62092076cc9f193a29cc0768357187503b664f86e1061a1b641b9852d061a1b6409e8aff06fe02cc4f194ab0f220cbc1d081f7098e318426b8c93028603b40ef817704050dce09e8aff0166278c281851909f104f68998c9f027a02cc5398c61200e32741b98c9318760cbc05986d513c607fc49c893d10fe11a63c687930e3a1eec4048679263a016c21a43738a465072101c0b313c607fc68a878d10121eec38e86d923ea050c9b6871b29a6059c2b184690f5e4a7209ecb7714e60a848998c9f0166278c4d480d3074e02e410181fb0dde37ec2998535232e318428184dd1932135c64e8c930da2050c8dc881b103e20743dd87ab03be1d648fa84e5176902ce1558b7706e630ec53981fd0166318489993e3193e32747ac88bf0f1a32643dd851b232e193c35d8c9327be40fa059c6750fae2bfc0598c93027a31840458a7327c6544464e8c9f267e1e343dd9199082504f653980b31926050c57f81f518c2131c186837f076622043c6871d1012059c09293e3193a1b64075871b0cf2534c2b1936081672bfc63084d70c9e4f8c29195110a06147c63f8c9f070629cc0fa8c9d28661e4439580b30f121d743c6876f1d1a16dc24e893d23ca42dc12a822d121230341db882f151a3504092813c92133274630808b14e642ac7de82b526de2f7c9a6883b85ca1e5233ac6750faf0aac61d467587620dca324c4b30c910dce1b98e468c9f135c23245fb816e193a1b9ca73064e3a341558c3b067a07f41978c9d0cea0dcc57f85fb18fe1f5c79a8c9e8faf3d644678789181a1d7415f90b7045a431a1b9ca73065e32740fe832709d244cc6068c9f06e6095c7ac87890eba1dec1438353045a0ad4863467594e60aac61d832f193a07f419e8e8d064e075c06b8c7f0bf62bfc2749133181a327c1b982570cca471c7ac45fb867a0aac61d8623259629cc0fe8e8d12763cd44508c9f1eb21e243bd916b181a4e1c33a45b5a622224221ac6d50742534c9b6871b0c2a158c94e857b0bf61f8437b86f30fb210d43eb85b5104520e64d189612242267a406cf9d012520066fc8d6d1c611f967298dff1d76382a3e3c1271d111ef667b90470fc2093e31c824e8e5b291c4178a3e8e470fec5c7471f803e1e944ec89db2242277237dc0651a991b3636684128d6742741ce46598dd2196231bc0f91d4115e631b857922e51aae08790f08cf307f49c58d148aff0b0408f45719d8a46da25cc93105fd10f65e791a31c8909d636286bb0ae1031649092b717cd018e94d94d080c31aac0319321204a19e40308e5f007203147f7857b04923ccc5c587c7200648f413a91b71d7a115c25c4275855e0a8c0568f5304ea115c19e40c5818a106c37d40c5961e018e03086790d6501860308ebd007a018c79980651fde1bec33c857f204a4c843e3917319f6423a030cec520461c7c7f08061087a397a030c05f00c2006407c80c48e3f34ac37dc24d1dfa1bec72f8039204a09442d78249293a3cca37dd0250cf203e41248f330afa093477e8baf1d7a094401e86fb204919e633c86ab849a3bf233cd0250cf215f41248f328cf319e47f0804104a21aac7f784090df716bc8b946ab84923ccc33c8fe10082086c42f805d0f8e1f5c355873d0dee115c3f146ab8cf22ccc7f0467984a23e44045840b13ca407c2d78fef204a4c8468187e10de6411c1248f33211e129448484a317024052310c2af297629422f1cf6b15810f7e64d83de8a13081c488434798ea0cbc6134339910e24d2186cb6103b60c345be8a1f16ee0ce45a9834909961a1c26e8623268a3e2219ec1db27c62d8219cc1db19162d820edcb85143e2ddc1868b7d22422d4c30a81db024e132c0fa8143067241fc0b384610e3e2e0c4068e0729e62e1a19cca1f16ee0c345be912116a6076c28981f5031e0c9c19c90bd13420dc41cb838b0a962e1c6588b4285731b4415c4339943e0cbc19c41db81260d1c5c281db29aa2d4a0edcb7701260cf48998b87068e2e141938a1f06522cc42748b4306ee1b540fe83b90f221e1c1868b7d0dce076c8cb8b8289d30e3c64a82bf27b608f4815867915350cf650f81fd01260c345be814309d22e1c36a833d07761e2c3fe8b77242614441d68121079e2d0c1c782a729c62e0a1e7c665079d13a68998092867b17e450f81fd068e2e14049830d16fa050c36a83bb0f1a1e443dd87870a122ddc90985030a360eb45c18121091613a42a48b4316620cf44004509868e2e140498361840a058a1a3c30d16fa287c1a3809306c21bbc19394cc86c3024c1b081c58a360e540e24361812644cc5c38b8306c217fc5bb436181261bbc41d8b3122662e1c368830d16fa287c26691e3101a1ef42a48b76868f2d4c8908b76861b0c3450f433985562d4a15bc32f02820adc4028be523d2540c960430d861a2d8419c862106961a1a19cc30d06722d8426b86ef16ee2e141a3883b16610d1e267832d068a3e22186cb5303fa0ce48998b8716ee0c341bb8b43068e2e1419784cf0bfe346430b938f16610d1e19c820509b204b2186c33922662e1c36a81fd07721e343c588090ffa0d1c1b0830d170a))) (q (q (ReplayFast.packedGroup 6 0x3848f540e5864e28c40d48477046a131407b8c9504de0392262c2a325f111de11a87cb05460a0c1c6861304a633a402293051d06216c36391cf25f209ba0d4ca31064e08d43e582a328ae0d4c2a68267035210741298ce924a22ebc98c831d1d060b6417093370e121c4431d91d0883b167416e814a835328c411a8267064e1f2c141838d0352094c546859d07a2052c16f8901083906a6518823504ce0c9c1519457049a4c6407b841d26ea44cc44a91bf241e2482072c32714620a0c2629319046a1f2c151945708ee170c346947d01ca089c12991b7223a03dc20e81a9241e1fb223bc32714620a0c262838d26320a8ca2b82350df203dc20e847722662a8c744815d0fda094c114822723d51fb612691bf26ea225470b46f9846a1f2c1518283071a184c12991b7008a50fc965461384520b749a0441d946208d419380f7050613141519457083a11de0528a46883b0d4c1a383271462325498c86f91d12056420e84770b924d9499b826f20ee15346de8455080110761a9841d08b64f1207bc327146208d43e58283098a0a8c1e880f704a64cb402392cb0296017c36382bf239e413413740f7864e28c411a93b70546515c07b931887a3167416b814a81ef0c9c51887cb14b2137c90790e707a20bbc129861301ee276471b8eaf09123922262c32714620e349db82a3046a4be4070884f112103865188235064e0a8c97c87ed00221f2ca3e907704ce038400c93b728ae21cc26282290796162c955937a898b0c9c26248738c4e213e11482528df30dc464a8bd686a70abc05294f7062102961d08a31064e029455f832f0db2298c562896b10e628fc1bb8665109e1e243bd8aff1452515c4748a5b056a185437c909506a635044ff8a5d04aa16ac8cb86bd28fd2bfe3ae8a31064e034c57f8a5f0b6636843ed822d0c2a4d3452d4affa9ee295ca22931890e72afc19780a5158a25ac5318a31064e4e1c15f8a5b0c2a23a44a08873263123a611a831d063e078c35e8c3c90e721cc3c4875d03fe0cbc19388e914be53dc6b48a5728760c7a474c283070216cc4744ac5865e298c5188327055e0a8c52f89410b662b1451f9387057e296c98c8615070223a47ca93db0d764f9a474c6d9065e0e841dc949b0f121e2c31d87db0ffa1a2c331850311d22972562c32f055e297c1518941291e4c6255fc0a518f22afc4ea82af054631d44a0845718b22b14602948f16c52b1606f8a31054629840fe8327270e0afc0a5931925560e0405691d91f7a31c255fca6108ba11641a394f718b102963708a31064e2afc9e294212a2205c4103884109be4d34617862d029e539c2ad8871217e037c0528b1c957f2afc22e944a957f1b8481c845920892aa61cd934a93a7274c4eb40d581a603545cf4a9b9a1e087458d80391c751bee2c4806f07fd12ce204855b09661bea546c227114529b661b8bdd065229ba233c4671f89201e19491f683a7074c403923f09b24a6a29ed287086e4cac77b853d1cd915ae2b593208613485c184492782ea077a23fc47f08fa3af2468c8d11b8e364424b8dc091bb407446e8d4e91a323746ec47d191a2399c76d4619a69a11d48da90e68923098c46040e3896207cc07185550c310c1612182d705de53043e88a69060a2e4c81294b11d710c1653494c1006a07b41828f20891f12442478ebc88ef31644938c1e885f10bc23b4a4b924635bc7458fc0943f090c18f49078db6241c5aa49a19f82528c4d049e38a864e9a4edcb5915c2501c628467da266476c33e49d9978609e415d82f112423e5c23d8fa293433f046b789232812533c182493d89ae2fb249dc85b117607ca49ccaa9217503b615580ec8ce703e43394931837a2d12488cd23111a35aa402d1710f1a20244024909a9ce415454544d38e322f3a25fc0ab01de35ba006c7391b6e242467584bf001a38942698e22921338a421d8f8a801b3df40068f8291a3237473184971dc122e61948abe91034a749b087e108b233d243fc56711c614ec301482f88ba2592412c2ff05f60e2c91d47d7854649923e7cf891d0a11fc24b8f848f5f160c015804704a51e0e2d3868c8ed306fc0dd82f48e5b29ec2648a848e1f50144bb46f98e5a298a067c7cf019d179691f86110bca130233ace8f013a519a2fdc83f1a9514b66b793a302c24f4a1b1c69900e20d8a27cc0e908a113967278e88895b0274642443583d6079472184fc836306c4742441d984e116c4e0437f895a398a1b9c9dd003e115c22e832f13850d5e85d86992179080e9898dc482e70e445ba415396a242643e44125a17226a2076c0ed08ba02ca076c0ed200e273a076cde901664f1c1c580ed13ce26744dd90bb0a06139c45c40ed9bd203b46458c6481db03b49e3838b024a02d40a98c8b17fd054e05980ed0762292c0fa86d319064502092cc8b16b503b66458ae2816704f457f830d01660d2453980ed1876318426e82311886314c2fc8e47193e3e2436a815302b6215a076c0b319163182059ca73027a2bfc18680ed070a327405989e3016a080c61d832f02a604940d041538166278c61d88730f221c3c09e8aff03ee20940eb85fa824b29cc09e8aff0246049418680ed04060d5c05989e3187621cc3c688090ede1eec3c98c9d065e1b4449c893d00ea056c0a98c61086a324c29184d718fe3e2420e833b02e6) (ReplayFast.packedGroup 6 0x90c0e78f791f1e3c1c63d8db6839f3a141778e2f1b5a321c0df8749039e10bc2aa92790d663eec455847286430c84157892d0106529c0f8c45703e10c8619382dd81064ce406d80d9044b090c3e5859c84330c9c041821304860aac10c8147044e08941aa87cb0a1108960419497064e197c9f18e3884330aac121824b07aa020ca4b82190cbe03d4043421987aa092c16e822527c60eac1778218844b020c99c80d901b6081c6be9497010e0bb416b859d02c6089408f42dda69a020c6888a3109ae105210cc08304960abc35b8219269a529c688827783e2115c496421987aa0bb410c82259c8a020c94084ed24d2155401094a7085508661ea81b7887237c20a3c24b07aa06dc0a39466836f0f546aa41478546090c0db821907aa020c6c58277028e36aa10cc0eb006a35ec0f683af08720c0c57882df1c3d06de1ea8b50828f02b472241318092181c098813882570d540a38859036e086409581bb13f606b406180df113a429c276857e825706dc10c92df025506de00881b684330864024908284330a8c9d68859043208044fd81ad01861a9c44e88a3246a0b043158bef0ed1086649a81eb055e0c3407e915f217e2c74363817106420b7488287c8828f081c232853301321af435f830b0646193c9b390bf02570aac10c88590616020c10382a3055e0c3407c809d015a131422b8a1709d6148c1f081e9028e466c2ce8481025613040f4910f044a0bd2240c2070a66508435e86bb221e3fe403182dd0d9213f40a943e18616086415582af061a216410380f9013a131422b8a170a4603cc04180eb03e64eb41f0853328421af498a8cf1064222645468e69057e441406184811582219c6dd8a531d1113160248131111232e21f0c09d0fe613d46dc83e109831314592421981f20a8c74780ad235219d409582ab098208643f98db9098a0f8427a8fcf0bc63db2262c08310821b845388cfc8983130489994151b722c92260c12b07c2146ca0a8db91f9e0bd21f0d0990ab21fcc28f430b8556020c15180f901562d240438b63295246a474785030fe602b404986a116720afc42e8fbd16bd03f622b8a1681f30aac04580f58106081c07f80db215e525ca54840f082a0ffc2a1854d0b124e0a045c08728cd020e128824901f2020c318808b234235545d0824d0afa4cac9a791728107022c1558087010603e4a33408380e60aac07a80f9010503d6045808701f203d46958f8881eb131c07a80fd0c0e011c126808b277604e434f90c48107022c04380831d0a093415784c1031e13145b0889716922d8c48388a707c215842b7808b142a07f41dc878d0ede23645ae824912064d3409d8b2922aa0c2c26792c70c79131612682a30116021c9e983e10a8a15bc0d1826a8983022c1268087010606cc26082a3245e0f849e982fb0a8a0d62260c08b010e20347424083810603f41b88025008e093404587b5128a2a8c456867106da48bc0d144a7a82a030410b86cc88ef0aac043445f821e147221ec2510149100637282af03ba312c2ea438d81463ffc17e435184d6192c1ce434793664f4a16ec37115822ee49a18b9b0e7d0a262638bf684db130c13640a58512468414486eb0baa09246b480a529ee093415682af0816434ca3794f903c2078c92783230196289c39c8ceb285e417c668882124964f4c9f787cf166d0a2614482dd0dd617542dc91391ad2231426b84dd29ee0ab41578089068e4bb406586f524f219d489991a5037e1f2497a8ea508b226dc91543478dd639145e7843d194e109c668852925ae14646b18fcf0bc62d4216ec28929ee1bac15790d328de53e40f180851ad210340658bed1c8a13042768cd085130abc94586eb055e391497c901284db3e249e99256830f0774709913124bd060e33990f1021e094a099c10f282903de0ad90e2814b1b94886408781c228c41938941263206a42d9826d01ee389c899808701ca02941808a4715a207d45f9825702ea04cc15a83510efe1e043dd8761051247941168cad269a4db4611413384ae3c740a58c23028604cc60f818301a627040b8951b20d210042c2831e83070e9c2f84133874e035ca2287610e69021e07b8e2714620c9c15f8e510722506c0a581e9030e060c8bd808711a903de0d480e1263209b436b89410b660e9c07b8a31064e19fc1bd80a5148e2fcc9c382bf27b6308c56889450c2a13340a18133184a198c28790910fbd04ce98c826d0c2a34e47de845f04aa129c3dc8755254d03de0708a31064e1b0c32e86c5128203dc9c382bf0ce225ec190831f1c4e07bc116813304d906a61a9944a82671b440528c230c2a1d942298c1e81ef25041d393190cba0d4c518832701ee03940998347065e16cc36b8bf304ae0dec713866f184a44fc3c0877d0ec21f7c4878615045a4d346114133985231d45d38133180903de5238a5f026628fa072caa322662f5a043c3271462021c16e82430639021e07280870b3224d2043c0f7010e06a498c426d814a30a20d4ca31064e29dc16c80a51e3a291c26f852c81ef0c9c04380e501c228c405680f7071a08040d48545249609b21c6c0ad0d9e15140d4d5191c8903de07980fb012a2fec449408781ca021c0418a31064e092407a890301fa0c747e68d6481cb03841a982b281c328c49db823505060e3419381a901ca094c11482271122)) (q (ReplayFast.packedGroup 6 0x73c0cc8ae929aa309c99a81fd070213a460186650a22458a0ccc30d047631dc52f80d10166063c09381f50332309c85e838b1806150412b82a11749073e11d8c7714be06a406880b3039e2ba409381f50a2a3a140cc8c27217a0e2c60191030e4e1c7412e82f10caa31a212ec4cb2119066611d8c770332297a0e7c30d047631dc52f81a929aa309c0fe825d0a36073a12ec361035108ee1868287226625546138a5f15d207d40d480d10166144c05e93910e4a1e2c1d98837266906a663a823b184e1b6412e8ae901a202cc52f81a926f2049c89083ad1d0a31a40a08bd5270e3c7460194af05b20b841ba83b7009e3d8c24c8f6e847708ec63b828781a20e5c85e423b84ba08ec52f425d81a209740d483952179097663a80b301a2297c9bc913318ee17fc7c484df050e42f461381fd1a32097430b837717aa4e1c601428794be4de48998c7718ea0dc412e8395184d097605985ff14be45c40fe8d190f161abc3fe851111e1073e45f8c6e81a30d2463a80d101660b940e78c2704ba0e6c6468ae918de2d847828a5e84bb034463a80b318ee17fc1b881cf184e09741c78c0314be19940fe844a84bb034417282e318ea02cc63b85ff1d7a2ba40938a5e839f03440598397072a297c0e78c7681a3097452f834918ea034463b913315d220fc63780b31e0a0c32068c0d104bb0d1461340d18166144452f824b064e07f436a83bb0f1a1e243c5875d0ffa0664102834918ea4de489087d30f6631a45ea8c03057e053c0bf909320ea475c1168255053203441438ba4848307f42348d14847731d405981cf95d22d8436885ff272506660fe86d50cfe0ec471f83b90f221cac57481990166073628a939083332ba405e830c824703d407f8104823f09e471e41058106094a07fc08301fe29dca4b8d7d05461e5416a82071a9103fe04194971afa071c07a82ab05461e5417582d50126020c6be9497040e35241b380ff0106529c15785d3061903fe7d78e891c5a36f45b68ed681eb00943eb833b004a020c07f81050106525c01287d7275a35f40e380f501ba10142b795110c210416041802527c603fea5394e681f72284a8d4025848e03ec0418d7d292e081c99c938d1956036407f811f020a4f8c07a802505ea39e417b4025804a0b0418b802b009e0bfc6a581710476508208fcd49057e319a082c083217a525c6be81c701d6041404390bd13be1b9c79a86230ca6178c17082e881ff020c1038247217a35f4655938d2672525c0e380eb048216842a6858701fe041453b90bd1c71041612e8ec281ff020c99c80d9217a529c3438a7706aa3db45f0842b0e7103ee12380fb0a86020c6be8207271a223c86c80f881f7020ca4b8d7d038e15bc06e856f0d69037667082fe819b0a8c07f80fb0096033406e821302e20e441cd8229246a508437090f70d221cc428640ff840e020c6be949701ba084c07f80db01b20aac12582ed05de0b5c0b883910b3a08a404f811f020a0c84a3386e10245052e7148f8f1b6e520c7be412381ba048c348942082471a6c6758738820b1b746af86a9172e53bc2f68e9a819b092c12182dd01e6084c025811b05ae4cbc066809d0452351a06ec10501064ce41778105039e092c15580db01ba08a41138321172e048c7dd80ad16fd048e1f18083020a525c17682d71afa036406d859d023e3e0406f8ccb1c89041616b804b01e6084c1558105069a0e7408d81bf01f6073c091816306a9048e10982ab039e0bbc02580f301f60bb4082834d073a06fc0d583af0182020c09188111c120a0c12b8fb11cfa36ac0ac8f3682470ebc02580f30426046c0c782ed039e092c155808301d61b3451886310609041607d80f30096073c1558213020a06fc1c7811b02c62892082c2ef0156073c12582ab055e0dc410d839d029607a4091810503323874359900f07c219745cb8843125a1b4c1408759103a1e3c34491350a1e293a0ccc2af14aa2cd45438a0d14764b84195878b15121d545cb93ed04f504160a5812303d203cc05581cf05560abc1b8821b020a2cd426282a303ea066412a809504f629b43a987590eba1e3c8f285091739066615581cf098a0bbc055824b06e21acc8078481172e06640bb82e6824707a4025824b05564cbc80786c3143d041615581051c3a1aca082c1cf05560abc0918105157605dc624832917d1041609181cd05de02ac0e782ab01060dc410d86d3085e05640828093222a0c0a082c10502b2049c0bb8625098110be176851d039d048e15582ed01f60bbc05581cf06e2048a0a5c2ab073a0bb407d804b05de02ac0e7824b06e2086c109893502de062c876842f0296048e091851d9daa3ae473f820f048639da0ccc21b166a13140fa81990e521d6414045098652446c5f8412382461204262c8b915bd120609385f682470564041821b09020c0c09181271c2a13066d78ddf1bc20af42b1905686072acc6d7830304863692240c15706520cbc36a8481222a024a240c6d507721e443958c91033e140c0b18bea885f0abc2178a51150e28246488a80885f0f842178a55141a1b6c0fc9114885f1b4c1408759103a1e3c21789fd177e293a217c6d325c2281c8dc850302c6052c42143e1812628745098c911445073e12581ce875f15cc813432384020e3c63341cf87c6519c07982ab010603ac07d82a305da) (q (ReplayFast.packedGroup 6 0x20c99c80d9294e205c0f5c4250e71076608280f5002a041404194a72672019c07c80d905560a8c10a8083292e0abc0759185064636040ec845713420cf20ecc08301d6292c50b40f99f8a539c1f983fe804b020c99c80d91afa525ca5382ab020a07640e4802501f207c20ecc105055e0cf40ec93d3066a1ce20ecc083267203646be949705560414157892d004a03e607c839d002a0afc7aa8ff906de442c2a287f88393020c0758f8f1b6e3b3ca048f7c8323081c3f980c301820642098c0f324ba04c20c8cd53116905ee4f48a8905a23282016c2af1899003e1d18926801b00542b78e790f420f8c3648611257643ac0078011001a3a1417285bd02463a240bd840329ee42c4016819103c207ac2148eb70a6900b6644942711bd00362b786110bce1b2491f8015001a0f8c1728123005a05ee00a856f0b7a0b943d0801107b61b2473c83ed0bca109c0f481e313a238d428f852e805b00542b785bd05ca1e840238011001e43ac95d86c91cf2100c85894f702f600b46de8191085251ca0c8c2a714fa237a0bdd0b1146610a41538a7d11be3ea2016c15b005900363d0804700220f6c39c8f891b6e10a4213800d02b60fb4a97933929ee00b6016845d0e5a29ca016c70f12dd00562b7953902f6064426e8527198a4aec364852909ae147c3bc802d002a00441f180992442106c73c81c90bf629f413781d92572109c2248bdb03e5076653b92bb14fa38d40f481eb1afa113c0ec85cd048e0c940f7854b27dd07be4008345158107666628a772576184468e81db052e0c9422e93ee839354e40bd819109ba1b2428f841b0ade072490a8fff1c6907260bd82e506e215bca9c819109ba149c308851f0a060f8c04c92211cf250441ce82a1055a17e466794a7039221d42a5845d14122a1c5428a4103ee0ae20e4cd9f0126076c22e8995134626944ce86d7240106460bd85030ef200441f180990ade4884a9c84c71cf2072426e84d7040a070c29386c923b610a46628191055e44e4a7b944303b20b941ca87391b3e290a0ecd4f7055e08148ed81c31a9629dc0e881d3864e0fe419d8b27230207f41dd88390f1a11643dd8b6916d61524595419182f6149c2b7953909ba1de400886c9013239e40e18429083648841f181d305ca39bc2278191040a476c26b8afd14ee074438f81da83a7331430894cd1b7e0acca958cce839354e426e817b0a0654e43bc80150026004400783e3013215bc910841b098e39e41ea85f90d92184495d85e725fe135c10281c30a4e10a466281c905ca09bc6df87af208207bca4b844f2806248c7e08d6f1a1643320e4c9d103920a4c13841c994ee28645088a1b143a118440c81d9094105ee04c8e7902f6072417281d282f705ec1f180990ade488420d8ef720423fac72c88e11bb5074e04c856f2442106ca9c8e791f02072458c92d105b6081485d900703e61b2481990412152289c39c417b8ef200540098011083654e42b783df298e074c91f86c921d6109c21a911108a607840bd425981de294a106c9b108b62f320d9c0d5033100e60558567036636f40778039041a45849a887411f361fac202843b08623ea47d68fa102b633ac7448fa31cf23ecc31c847d10fd00e60d98dbd00721c1439e9270807302ac0d98dbd01de00e4000807b00b2016c4148f9b048e10147b681611f5108362b391fd09c636120efc8331df9073e2ff861509921ea206ac9b301a903c62b38ed681ab23140ef80d501e20a1c0e78a77051a081441a41cf850e091c12880f101aa077c20081cf07620d4c2e6838f05c60b946c0828d1f8235bc4418445294601641068ebb21c64c943f189430e8e366c0fd825904ae034c3f08c0511ca13ea146ccc90e290a1e07881df054a10040e783b106a60d1c056873881e3035407881cf03be0e0446282a508020ec41a982871f5e0a3405282531b663cfc7649271015a48d439d8f6727b61bcc689895c851b03c40e781df07020a1c7d780ab01aa10041d883530daa0ed43c5875504a2091c0878e89051a095413f428d8b9a3d3478080311d763b5a143c0d5039b06fc8d240d5839e0abc20080f101aa27544b58983281a273a06ac1cf07620abc37585d50b5653dc200835301e21b540ef8381076a1e243ae87910e560a9433f80d5050e2bac34e81cd18c5035606a83b1145227fc6d4828b051a47fc05a8255045a01cc14c9042850f53dc0ef82a501e210040e783b106a60abc2e682c110fa21ec5718241099e0a1c57242c181aa1b541c083b50f121d7433f83b123fe50340398c5113521c8c85b91e5119e08b412a8bff0533094c6ab90aa850f1b541c083b50f121d745708aa515c651142ff8ac3100a4e3c55a41df855e2664a7b81de81e353dc15780f11332077e22c8b5881e30a1c15780f11afe173448f88b107d64ad40b6930b126653dc646902d1ad20a940e783b102e60d442008353068e3f04128824705c635bc6c088831c8a220475d874b1bf903c614382a529ee10040e783b106a60e841578a6713ae2d9463c8aed1752316c8b881ff016a035436c85b70f1a1e443c480f121421dbc3ae86b100e608b44228c07118a094c12a833b17b2298c0a0936f0bba077a143d4f7055e44cc4eb845918b508ee0fd8a46839f0ab4a7b82af062106a671c83812765066605980d10352297c11d8c77061a) (ReplayFast.packedGroup 6 0x234c3c587fd010612f4345407f80de01fc04a8053004a0c9c22b8a5718aa07f445f8b58812b115c62d407f80fe01bc04a8025123621341f280ab00a60c9c4928a6318e631e44a986790f2231b439583f7027e072c5768177231e319204ac0251236213465280df040e1b9c6888163191e06b427f407f80fe142c2888c5e80ff037c04180250556246c029806f064e1e5415185f9012a030403f8944818317848c5407f86e2356c16a907480a701bc1558a4708ae307c060812128020094155891b194a037c47f82070106030c03f91970a36060435d8d6709fa221c37f805280ff0094155891b1692020c1258c2b184a2134285807f224a1afc85f8d330f2a0b94942407f804a0aac48d80c3194a037c47f8207035a27ec58e8c2122b601fc46588870576149c6a640c1804a0aac22b8c1f1236092c65280df00de30ac47f82070182030c0878b49019a3094426850b1d6a06fc0d687f313f63a2446587d7110e393c9588a96819b00940878ab90a36026475a84371d29030601282ab08ae307c48d80ab00de30ac5238ad10a2e07d40ce8bf30182105c0668c2501b23ad4276802501061e5415182d51a7103662c08024819b05dc895914503350306012891b040e42fca2a86bf0b8a17048fc932310e2062c07e406f804a1b84a889421108201bc48d80df194a213458e864902e2156a037c45722665444263802505560c9c52b8c1f0db6276a033c24b01fd018e41d80fe804b00940318051004a020c03380cd294e018c157819900de2a9c0a38f7880df01bc012808300ce033485e82432672036406d8d7d292e018c043865f1c72071c2ce80e5058a3aca037c02500ce033403782191f2d01bea338067804a033403380f301f63db4012804b00c6033485e8213040e01bc89980c11ab6085c8eb80f9054e221c9698d3311d903ee03380f300c6009402580cd217a3db403791330182356c07c92151d1d03e60318025019a084c10390752992475c2f98d2505be1aec4438bb109be47e2037c04b128a2a8c3388e1d25e9019e0318025019a42f404180870c62019c71c8bd3048601bc16f807101f2251483a8bd681f3033404180eb1f5e36f478881ed1f2d01be0318025019a42f40439183040e058c033946101e608a45e982a30dce0abc0cc804b0426194c5cb85971a0a357c17e861f00de4c8c5fc812d035250da037cd431d5616a2033c6e7004a188c399865280c7020c033933901b2036ca538063004a392c20a83ff0a9a01ae2138e4480cf009412180630106103c0128063153e08a403384d7004a012c03180cd217a084c10382af1c3a36e4286809d1a8e0b0c64a92b30a421f22033c0250426020c25380f305464f8c066913303220a9c03380710d9209d41cf909900c64f8c01280cd217a020c0a98e8f040616fc1aa87f1144a0564a1c4067804a018c54f84d7040e03341538c45018244cc15184c727c642f415782f907e2232c0d6817f11f204f41fc83ab08ae05347b6406387c600961038105042a0a8c155802500ce4994079806b00c61bb4026806f080a1194a8887f31aca49147fc406f81e601bc10394e71516329445990be80d7019c04193e31a2252b2031c105004a020c10382a301e6019c932806f0556085403194e7295a2a2c0438ca5175602540a78cf3126a0c2c79f910506b621040c64063820a081c151806724ca01bc012917501f204c40319421164a05c418b90bf29fa3432031c10522ea135c10382a300ce49940128131042a01bc0358ce300c603cc07c809505563fe436480fd02360b6c07d411b85ea34e41ce40fd840e147c84c85330d7e42fa07dcff90d920bd418a82bf126a2b047b688670f9204ac95c928480d703cc06187f302362ef2033c06b0556019c04381c880d7009404186cc80cf03f410382a3020a1b9c0b180fb0d86188c30e86470b0632d403580671a3e218a07dc025067e081c0b193e30dce0aac151810501e65184329811d029606cc2fc8503015608b410a808302ca0bd407d876900e20dc41ce94c31f7a2d7c0e481d927664b943318815174645e462a41d987fa020c0e493b30da61a243f78815103a1f6c3ac8281167e15e20a5c21519e6059416d812d128a466c03589fa825b020c174411d8366518410a823d023a0c5449a8caf154e020c79a82bf05b62f5c174411d8fe65184041884703d218341b182f481fb11940128207025a0aac0798083082603ac12d915b1d9a021c7be8db71ef2016c24a8d2081eb4d1c8404025820a020c99c80670546009437393e323063f0c32395391aba3912012c083020a4ce406c8067294e0aac15180252a2247e435e80f501fa104c04340fd842a3f14a73926510f21db408e917516820f64027923f15723fe207ac02523f21af42328083020a4ce403394a7054603d493288790eda1c6439c40f581063e24a4b8413098609b492b90370b424ab48624025820a020ca53933900ce03e415580251082052c15780f501fa0c3207ac0d9084a03d404180eb0722027c4918d6f1f825024866414b81064ce406c94a7004a21040f54025820a020ca53933900ce03e4075802509be128c23b814a804b041404194a72672019c07c8025081e07640418105294e4ce403380f9004a525c15181ef03e20c8c9e941f1820a020ca53933900ce03e40758ecf1b6e3df49a88f8e83df))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c66a836704aa11c45c880d12a1209fc3ac878f23160c420e6c1cd0195007600e81d289c70074a01420d803a083222fc01d08bd131600e86aa898700744e944c1803a14f225ec01d0b8d00960128612830f00740c34183803a060a256c01d1b4d12a6012893a894f007425644a1803a2522240c01d105d11de00e950688db00742b84469804a19621b9c01d06e5119600e8838889f007443a43fb803a0fea225c0251255112600e88d6886b0074282442f803a34d2215c01d0f4910a600e87b08623007418843fd803a328a1fcc01d0ff50fbe00e83ee87ef00946a343f5803a2eba1f9c01d19d10fc601283f487d7007473943e1803a39ea1ecc01d1b9d007e00e801e8793007436543c3804a37520e0c01d03810ee60129184842f009410b43b7804a30e21d7c01d28b5023600e808c874700748db429f803a0a7a1cfc01d10d90e6e00e89e486fb0074a364377803a21ba1b7c02509510d9e00e924686c7007434e4361803a0f0a1adc02524190d4e00e947886a3009491b4347803a34f219fc01d27dd0cf60129340867300944574185804a0612195c01d13b90c9600e90ac86470074a0e4321804a34b200bc025002d0c2e0128628860b00945644303803a4faa17cc01d06f90ba600e83ea85cf007479d42dd803a34ea168c01d24550b0e00e898a8583007442542bb803a4e5a15cc02524150ace00e8e9e8563009431342af804a357a155c01d12b10a8e01287c0853b007497d4299804a22ea14bc01d25210a3601288b685170074a5c4287804a22c2140c01d28d109d600e947084e300744b2426d803a4c2a12dc01d25f108f600e90d0843300944454215804a2222064c01d0191032e00e80ca842700741594207803a25ba100c01d12e907e600e89a683e3007442a41ef803a2142015c025005507b600e899c83d700744d241e9803a25820eec01d132d076600e89a283af00744c941cb803a26f20e4c01d1329071e00e89be835b00744dc41a9803a259a0cdc0250abd065600e897c832300744d6418d803a266a0c5c01d12d9060600e89c282ff00744bc4177803a273a0b8c01d1381059600e89d682a700744b5414f803a26620a6c01d1399052e00e8986828f00744f3413f803a26ea09ec01d13d504c600e89c6825b00744ea412b803a258a091c01d1355047600e899e823700744b84105803a25da07fc01d136903f600e89f481f700744c040f9803a2632079c01d12fd03ae00e895e81cb00744c740df803a260a06dc01d13e1036600e89f2819b00744b440c3803a271204ac01d1391020e00e898880ff00744c2406f803a2642033c01d13d9015600e89ca80a700744f7402d803a25ca012c1dd003b00b49f1806f00aa0074012810f00de0804041805300ce1192029c0f300de0074012810f054e092c8998201010603ac26b8099188a3b343ca82a3048e1b2484c927900a6080c86f924920c5019e0d68795196e251a031c5ff0bad01560338024803b020c00e80630049007600e802501061e54a88942105ca026412582eb0d1e1934370802d09ae103c0b8833b153a33fa029c08301d63d346008f010f9a01647158d20803b0aac00e802d00a60094125806f224a1aec103816308ca020c07582a30f2a0b5436492e7158236f47d780f100aa065476b84051f3250247854055886e3eb2029c247004900b601282af00a6034200ec06f003a0abc0168c1b010636f4012824b02460abc068820701d61e5417592451f5e3a2420a8ecd048e00c426b894301e6065405986ff09123c32016c02501061e5401282d514fa147a00ec01d0a0600941938053005a01fc02a8884803b014c03f802d012a148c06f8083040e007401293e30496048c075851f149a030c4758dbd1dae3ea47ba8ecd1f32091c78840c3a15629f415f8cf8812b115c36980250496048c0558621169607d41c28e9719762fd461885810f8e30b203fc02d0da601fc22b8ad327c62b742918ad70c2a27f42668025064e2b5428f85ff0562496456083e5053a42aa03fd3e300fe282c01680250a060c9c50185ff1772030203fc02d004a4f8c125832708ae140c0fe88d30f161ff443b878d0ede147c03f8af7159a148c53e82b5057e2af203fc1fd11a61e2c3fe88770f1a1b4c04a807f0fa617fc55b8ac7057e29f204acb01099e148c577407f8da6234c68c947b0f1500b60168adf27c62c5c506845715f2148c5859121160500b69f18025064e01fc52a8c4f0dae00b461b8523188e050c30a8c3f079201562fc805480ff4f8c03f8a8903f20094041832708ae29bc291817b14fe185425e8d1880ff0094041807f06ea147c04a8a7d05aa1e5204ad3e3183a303c22b8c0b0a464484609407f804a092c09180ab03f2140c19394650f221e24395875d22da4e440cf81d70a3e3a3460785b31b6a0a2a037c02505ca1ad40124053819a01fc029806f004a0c9c531809512a6246c65287910e56036463c8c6514c62494155912118da036c0c080c30671036e0558aed128a46549c840d98156298c10382ab0dce058c8cb8c650a062bb44a29390819b009404180cd0c82460a066c02501060334031c24b00c5033606c807f040e137c06691970a36060435d84fd01e611b41af40cd80a601bc1558f95019a145c2888ae281b3014c03f8ab91f2a1194281806f055603364a28025064e) (ReplayFast.packedGroup 6 0x2b041be809306d609741698d97024e256a0c2c2870042035426b816d00221e842a390e702e6492c00c811d002a0de41ea94f7118a0a942e682411ade02b40c28d970a3e0f7c6e882bb1b1109061be824104b90a1e06a84d702da04740b986eb0baa0de4a7b85cd265250bc6b7837d0e720906271833b067e116444f8b6f16962da444d824116e105ce08e80d502da1bac2ea837929ee231415291a528de465c10283830a06131c26b817326520a1a0b9c4c702e60a1e6b794c906fa1ce400e84e282e7502c9ed895682db035420a840f127a0b0403d411d8dbe40e46bf950f1ad20b242e68a9315520a1c0b681731732528c1b88cc90a060dd41238251059e0b8c6c0811d03be220c6b784450fc64c9475d891d0fc237d46fb876717c5047604984e3023a0f245a68b790d422cf21bacd7f050e2e646b48a930dbe40e4325950f06ea1464211873906fb28bc16843759afe0a1c0b98cc9155235a4549950f059217349e981df0c7614dc21a87e9014a1d146b792711c050b9ea5193d303be35bc491863b21c90b2e1258ef88593035416482e706ea094416082ca86eb0dd4164894701a90dd61bc82e785ce0dd41c191a486eb53dc16482ad1cba10c42a5900120be0dd404981dd031a0df21c1c6eb29ee146c6b48cd0859317340d980a5078a0b2472e83830a9635a44d984310d0e0ab47c7900119020b421c1c2c91cba53dc6b4843125ae1bac668900085930b241bcc0cb013211aa164cd55014a1054160893d05910dd64d98fc085cf299472e42cb927a1b32164c5cd03660294366429b8d9209aa0b2c16527910836194820c84bb00f47bc4223836611740a7403d9b6e093401e4109a48a195a01ecdb7182236dc01e8f7f1d9e088c1cd8db704923c1c7be8db7008e459408442239b6e09246db84071efa00f47bf8ecf008e3c1c3bc81099b6e3e3c7c48567008e11dc2d78d751a063a143f086f3094a3e0c67592d5168900f66db810904920e6c7838f8f1d9e3df422187a70de61d143f084190b5e088c01e8e791d0904266db922308ee34ac7678e8508163e3c2b389290e761d0437987ad0fd609747be8d9302123e0a12ec44304923c1a115c2f304a5075e28d88c6805713ac2e480e9046a473c82a952705161e0c05382c9005647b40eb822b15e5075e0cd82cb067906360c683b1031e07a408e837107060dd40f581c9148a19c40ec86d903ae1194370862d0535075e0ec81e903ae14942fc87fe831b063c2a583b108ba0c34a7b86eb08b2138c093811d03420dc41bc8b7116ea0a1c2ea411d8126049c28981c1064e047417393910e4e1c7412e8b4f03ba11645a5852316910476049851303820c9c08e94d9272104760498513129a047418684010869047604981270a26070419384ff0db6519499d879109961cac9c882e90a960634291811c831b024c093851303820c9c27f94650f221cac9c8854b08ae063227fc0cb05ce38cc1718dee850b38047028de31b060a146f944fd821a3ad4806848b204513ee1cf84bc81db0ab407644efa1d22452274c29d25e912c62e6890689070cbc33c410f821e4ee211dc1ff047511de0308de080cb019423b447183c62a0a231cea305fd082e019820a874b0dc45f043639d22156a0d0c3830341066602d9206829b05340cc416782ce37b21b0caf304250ade6b083a283e34d541d141ef96c602e409641e786c62d8a0edc4092399060633286b880c71b44031416b88ae06020b3c1e71d090596357880281ff39149408bce80f701ec6e240bb83b611740e882d0816313b4666912f0aaa12c496c93ab1a02492a03dc4391b1500c60e185a50cf900a607e817f00f603fc0bf803109d211c407e84ef0c2e203c32281650b1e412436b81410f7e0e941b883bd05423e240f5819109ae16cc0a38067104617f48a5883d072a0e2c2418463091601bc0e3914703ea199c05880bb00521dc2018c17f01fa07bc0f880ff08e213a402a837106c228d43c6803100f7133c0a340318ede4dbc38e814103fa1b644078617074a059c0b593030c860adc0838059006215f42b185df00f61c0c3b385ad0fb20af4333882289d303f41b8879309d2015451a817e89df0ab406c44e981fe11c407e817f072a01bc0a0817f0e4223dc0a3447181fa0cb40bf44499cf2026420d856f24420f8c22489331b0213a4701444989420f8c2b79221013239e42248ce51b7a365c2388a78889313bc25083e32a72106c73c80ef089200e42b3827910564d4400388e71d3113be25083e30ade488420d80991bbe1c4477c8fed01de016ca2644a189de0f8c25080150d32106c27e84fb087710ec81044fd89de005434c856f244210ec6ed44fb81de502421d8fea89df0f8c2508e79013215bc9108d81083624cc274ce411cba362c95280f489430264701844989d254e492284a1089113a600a869908763bda250c4051cf23b5c4778919012611c689980148893418c92290cc87df44cc065437f89de2cfc1bf40d185ca11c404c80d1039a11241238297058209441de80cb035606fc08781b509ae1b3429992bd0d761284873854f0aaa0fbc1c78750894313f447c92b1064511c60688251082a07342248247019606fc250855303a71afc8fd40d1839a11240e980e901a2053662b84570299074e0e680cb036a06fc29986bf0a5e058c1de83710156)) (q (ReplayFast.packedGroup 6 0x39c46ee8f2c87fb005c12ec657080e005c19591cd2162084a0d1c24d01e2005c32b82fb05fe09741fe848f049210242fa88fd0c320e2c0d18355088a09b475a440988fe3a9a1fec3fd080e005c32b90b10426473421843fd84ba3af41fe84091aa23a4a204cd271d290ff600b824d0aea0bec73a8f65011209241ab88fd104a2e34380821284bb0974039849708ed0976078815d002e3b2a078c24d1d9e03c40398d5104b903c6039825d002e3e242498f9100e6097400b8f8908f6123407883d51f163e0c6638cd72061076e08388a8802f09442398017081609245d084091c964cac6aa8e45179e1374240863b161e006436481db003e0c8c21184270a36492c01b8ebb08ae0ff425281271d29076e00b840b04922e842048e4b265611040ed84a5079a2a6c39d86f3165d129621c8cbd15b23902240c40b002e35541248ba10afa1024725932b0656470c8b981db00820f32239c0170816519a217cd55265633745d04373a17a0a6613690ba81770dcc1c184590261025e240842e802f005c039809704a2097204bc0850086032c14c9079012e102414b820509ae254426e829d002e102c239826d0176392c6004473a17614cc35e86bf07b1005e042801688973ae4810925b2001005e216840901960a5c3e280170726518428d84d706463a7423984891fe9109669f863b0b21015e6d0880b00ad0fb63408476804311c42f4809b00421514137945d09dd008623885e9247e136c94d886909de0084485855086c3003c3b1435786764d3218bc2830425085676f8f5b19be3f2a00cc5190d1e1a4c30786090032112c3db83b6803318241f7821506ae1464699868f0d261a64305854d0b3e168c1b082df14ee34cc1098019062e109200cc01100320084a3e882c862f4734958831707d90d8634985a30b3e153430483ef042a0d5c28c8d3322661a3c34c860b21de129453b8b252496109410991cd07da0ebc1b043ed8c5e0d541b183ed27763e22252c24306c3084c14582670849085628c8d330d32085421281d106a5007600e8360893b007427d402b803a00aa05dc01d0175126600e84bc892b007425640cf803a033a1b9c01d06e502ce00e80b284ef007413b444f803a113a186c01d061911d600e8cc088df0074661442b803a10aa235c01d0939119e00e8b9087c300741f043d9803a0f6200fc01d003d053600e814c875f00741d7439f803a0e7a1bbc01d06ed110e00e9508887b0074a294367803a0d9a1a9c01d06a510c600e8a00865700741954323803a0c8a181c01d060510be00e892c851700741454275803a09d2109c01d0425080600e82008803007456543df803a29021e2c01d18310e0e00e8c3286fb00745354379803a2a1209ec01d027904c600e813081f3007407c4375803a2b6a1b6c01d14f50dae00e8a3886b30074504431d803a2eda06dc01d01b5036600e80d8859300745ca42bb803a2ab2156c01d15e90a9600e8a80853700745284287803a2c1a142c01d162909ae00e8b12848300745434219803a2c3210ac0a1068a077600e8d3306a640b41b340fd97124fec07e41cd843216a40cd4185842a0c720b6c4770932376a02ac05516ae02d456f411d88de12bc27b40f789be42c2078c49504b9035631c8a74814b032c0688cd5096a52b200ec2ad0592173415288c51366047406a94f7003a10f40b684130dd611ac29a85d503c216e406580a501e202b499483592496119c6c083c505ca03dc3f282851d76379403e8e0e81ef0b24a5185cd01de250c2188f2281e33f6c8879434814b00744d980d5087a105423580cb0dd614d40f0811d118a0b24052836d15823b5c01cc0391c65029637585d5003a14d40f089b301aa11ac21e841502da047446282a505921734056842f19924ca41b5924b122222346c082ff2946091c51980a502b603dc5dc8f10814b3a2475e86390cf5007600e80a5003a0354a7b83c501e21bec20740f1813200744d980f1014a05b2078c2c90b9a06142b3894b039a01cc0788e40839b0b240c28567136601cc078801d054a173407790fb1efa0734056892323fa45840ee873d065e245a0e6c4311fc506164d9807301e23b8c4d980d500e603c42078e0301de00bc16485cd26c21124a5140f1803a0f14a7b86fa803b26cc06a82c90b9a091c128816d039a007417182e51b02528c07889431d7603bc70140f18592528c76082c90b9a49c439e86f70b264a74a7d8f210872101478d401d803a26cc128816d048e0b2407885cd0309073600e89b304a205b412382c90b9a073407881859e221f8c3f4874502e749c476b401d81aa137412880d529ee1bac2ea85bb003a026420782c107fd007646289b3023a1bac2ea85b901aa135c1b884c729ee0a940c285f905aa4b9c5608173232e00720c2c6eb0baa16e41b888c5054a0614135824105a64b9a120c6eb1366047406a81850676135c1b88d6905fa11d40518bcb284e366462e895b0a5213f20c2c9b301aa135c1b884c729ee047446282a5165a0e9400e91d306da147c5d9401d958216fc8d28503003905ce53b829b0e1105b6200811d02da1bac1bc94f7118a05cc0c2853503c209041438d6f1fb60df46db42878dd605cc0c2816d0baa0de415282c9015a4ca4008924b0ef2365c6eb8287086a18e43ea42879b0635d46c6424187aa53dc6de8ce51772) (ReplayFast.packedGroup 6 0x33540be83af02fe007c4798c7d188235447bc417f88e23ac434b845282fb0e54081416b8206090c124824700160cd40a9c01f05e2367a098c103048609241238335037e06f409541038486092412383351e9a29dc79f809d0192012427280f582b2007a005c243048e002c04e80c90092032c14b87c5066a0bfc13681b501ea0f841d7839f08c61aeca6482fb247635dc81f857681eb0dcc005c33503be046c7e0863b049235bc005892300b615ec43288e30fce1c1c70184bf2529002e098833514ee0b6408182490426046c193886b05060ebc0ef8fc10c76528c0a9816b0022002c09a81bd034e1a5c8fd400b886a0e7470f8e031c320d342ef80f5268e45cc39d85390e9e1d9c005826082d70cd408d810306ee0ebc0a983270cae53bc5cb84dd1a99054e373809682070cd412483b103be046c7e0863b294629dc1ca810306020d0419984350eea380c3a080f482070cd453b8395049235bc15081df02363f0431d9265124615ec4718103086a380a081c33502620a8408d832714ee0f04081414591c6380a098c249066a046c193812b9b3e007a08dc24727a503ae374937f02d503a64fb9414819b0e2c0e8401f805a033418680b90022090407483790da2007c1ac80cb03ee145c8a088c9070a38cc1ef82a501661ddc2ff881d1cbe1d6416d8db11a61007e06680e906f2004412080eb038a0a94285866318d617fc341881b103e1eec3c3811b06da007c0d9411b8c2a13240ea40eb819a03a41bc830d00220904016846f05363d641c0878b0ffa4d6405940e9819a0c340088241005a02e4076821308de0a6c7ac838123b21e343c582a50ede1d543fe845904fe0df412a85c901d24d941b391cf045a34bc1b5836d028a186c18782b51f7a0f7c43b85110165033622e802d823600440bf802d01d6145c0f480bd040e0e1410080cd042607047ac845703421e443c5818b0f561ff482a92e5082e127c21f411b802205fc01680eb0a2e032c0f480bd070a38cc1c582a1089d04163198848805b04140e88011005a05fa082c01102fe0e54016c207005a054c00fc523003d00b608d8199005a06a4332818d019a0e8410086d3020a17fc30a86851036205440487db026216c42d9832704e2054c0c5802b025500b60be8507005a07741c781d683bb05f4281820502a6135c297417d819a063410081dd02fa34bc1938a2b018105f60c6821303ba1b9c102811b02fa00b428d912322ae480c2d390fd0526155a0bec46102f90776100818d019a04142ff80c1064e09c41c783af192906668038152831b03341c081e882fb08043698905019904c630a84c9279101de0ff83bb0f1a20243dd871d099a050c98e94d30e36120c8fa82a900b601dc2c683e90e2641ba07fc0f11b6d03b61a58131216205f4323861d217642f417680ed09ba0144697826d01fe01e20bec34b217a1bbc09882ef0ca505ae1a08ca8826342c4645834b054200440b58131002a30441ee83db0682278a0b5cc8b0dde0d2c15090bb217a11b408182528263322c858834b217634bc098816b04b6467ca119251221234340be416b869642ec85e826d191618c4a6a82e91c7a390470192291cb904c6766834b217642f41368c8b054234bc1299069026210e41e68222826339047148e031b1606646f74103a9aa0bc49aa8fc280ff33dc02c8ea880f337c421c8ae680334ac41094011802201e400c869922660744065821320aa182c72284490646007c19584cf146501e689980110a06040c03c87ff06e20e441cb807f01260c34215845d044607b40f4818d129a08c40ec407f8196078c0ee832b0646007c0f2807f281e05ac09841e588ba1164156940f070502ee00f832b065e02ea0eec21320aa03a414585c91a66473c0ee8243012e4f4a0f1c3490caa08c40e6814c80ff01fc22b80f8839b084c8e69069051501e603c80110d2219ac338866d0d8a1b0c89980cb0a06040c37081d1039a0f8c06e833b03c2078c53b83670126079429a84c70836135c2268323031a2c9a0f1c26f0f2e492c17e41e1a75607720e6cb1f1c8a22f41db407980221a4436191330196040c37080792496472467e8e4480f32f4c03c90bd05fe014409ec0cb011501e617e80cb0496088c53b93750f2d0046370853303c6542c08191330196004426b8bcf2a720f7420d90f3256a004c03c4011aa1604f426f90bb0dc214cc0f2825d027a44cc06581e12a16040c00890f3256a2f3c20283d906ce119c66880970e71004606586090c1e52545e78779080a084c24c80110572224447a81cc84bb44cc370853303ca542c0818d3304ba032c2248e4484bb032c351869b256a46ac8e58451249609745b3832284bb13f41e4413d8dc214cc0f2950b2176182c26e8a45256a04f483b8451029904f630592b506ce1aa208ecb411de20bea081d13301961b8428c853303c2208451b8c8d0c12040c26b8d7301fd040ea7986e10a3214cc33b8a37191a182c0f0882109be053408e85c90425036e06d8201027a4484098403f84ba005c20683e50346093436080f11dbe130477c87d1294a3bf401f83d70f321bdc3cd87c30fd619a430184250bb2176c77985cf0ba222a40ae8d1b0fba040c25584d484bb093400b81a30d8209720d1c0170b5e03c400b81a307fa101c46e8d511fa1101ea319173293a39ac29d82490e82))) (q (q (ReplayFast.packedGroup 6 0x4418183a103661b5c31a85cf1046130c55c80df0eee05da035c01d036605c41c0800b1f123cac06082510496163c3b58ef28087007431880e1098e010c035801d0c620384263804306220044181801d03660e048b8878d0f1620243fe80e3279210f2035c31103660074008830307020302021c00b26ca06cc043801d0c6203840d986d700d60dc41da878b0eaa01ac1b8804304aa026c579821b04f9038e357810481831b5c1da878d10121fdc322409b80d60b8c172833b003a18c415080e103661b5c1b884c704aa0044181809b2472030413f87570ea61d64404878f22e2291c5e08bf30c2e4d6c2e78d4081830a8400e863101c202ac06080b902e103060e1801d00d60dc4149829104aa18c426f801d03661b5c1da87890ef6081400883030016038c08185ff021a0302081cc5f227e2ffa04dc011060600740d986d706e2131c1c781c101360ed43c6878b10121d5413f816507f5026e0d9808788ba05c2035c06b003a18c4150824b010e3db4159809a811b092c0058ac1192a2e6a035c2a100d61c440218ce50506023404dc011052200743188bd7128a441c1319427040a436c19084de811b023467b90470e7605ca046c00b10523afa035c04300a20cec148804300a201ac13284c50526023417e838d01960b140088205054e4b148eb8527058212dc6a2408d85aa29f400592b1029901ae04d829100860144262801d0c6209bc2aa806b00222ff41668d77040a338a035c04306760142021c24d04a201ac02183f50542040a021c08d00d6094412682f506ca0a84081804309d1040e00e8631010e4312046c06b04b60944126801d0c62002c1378555011a0bd419290cf059902360058065266e0532035c06b071e0a84005828b029901ae1508251003a18c403581031ffe14ac34a808d027901ae150806b02070994008839c80d70a8412d826f072246ac14984b30c6e094412682b709724734917806a81eb0bd417f89af0aa1035608f8ede80e3002c11540518016094a018cc8309cd007600e80ed025a008e22e81b2803b040c00e8023029a084c00593650b920934008950d218a01441028817010e34cc69786e70d4a11549288d4d0746153c0184051928a0ba47194023829a0dc401186e7003a084c0059365239a0a2c8cf84908047084c00881b3001604b4614823b08ea116c3c58c590eaa4d9412a81ef04fd0076109810300220c0c0058253003a0dc44a283811ab6441c1028c2925fe2f2411382291a5e1b9c2da854d07a60abc51e88cb05e601c43da401d8016040c129801d1b7a3ebc78880230aca01447cb401d82060074005825305da0bbc0288a6901aa03d40058f0700463e3a00ec00b04a636dc6ef8da505da0bbc00e41038016040c12582511bbe36946d18567022a084c1418004822b09441de8dfb1b79040e1a48103077a0742081c12d00220c0c0d98c2904760e0423a845b0f1631643aa835304aa03bc13f40d58016365c75c8e770047084c141857d24f900761268d9708ee51243f3879d0ad201446e2400b848e03541238023020617e408a82310426090c00e800b20aa04c208ac01d0016391407681030486007408d8fc10c76091c12490b1003e367c20d8939086a0292011c249003a090c08d81030bf2091c7e0863b0046195c2968a608047040c121801d1f8209242fc8247001604bc10980231b3e360408a82e68047090c00e8a770022002c0978249048e0e7c011837705b20ee448483af0426040c121801d02363f0431d82491ade002c49186a50af606cc24a88e31c06083416e412f8206090c00e811b1f8218ec1248d6f14ee0ec407682a1025e0e5416c8a8b124615ec0f38144825f040c121801d02363f0431d85f9294609246b782471b3e11146c0812f05ce0cdc3568eec8207007412182470205045682a94e68207045406a810303bd045606a8243003a077c08a82db01aa090c00e8a7681ab0a3c06a812ba17a084a08ac24305ea0074124812b01ab0a3c109838b022d02967018e41268e4d8a00ec16b0532084c14a824902d6007408a82430016032c66a80a51a5243e2052c0a50d4a053200ec01d022a45d200ec2430492091c06a828f003a033491a40d58492091c06a8243001605fc5d691ad054611a424e417f82d6091c06a82f1216205fc0438e8482ff092412390b1010e36dc7c4817d82b6007a0b5c247217a084c14782431e7e09241d781150016415413b8d2f21f2053208ad24501ab090c005824701aa0bfc0748213075e0a3c08a80991e7e195c0748213023b415413b4115848e090c06a82ff01d2084c147800b282a0bfc0dd843281ab0924123824300160a6410983e1075e0e7c11c828f01aa06e40df8cd505f6045423186bb023a026417d85a90aea4ec447c939f264e35440a9411d803e23cc63e8f911d0a3e3c6ba8f8881ab16541368243048e0bec14c8011073a0b1c1ae800b075e092408e809901a90476109828f0472090c1f0800b0b5215d40cd40d599c60bec06a879f0aba013408e914f030d035632b83ab1b6e3a147c88f8f1f12056c06a41539f9637147ee8e95025e3f82098c3af04ee046a081c2f114ed002e12183350262032c00582490206091c0a94131848e04c435f94cd07c104c608182430492091c0988395073d04c6098810304860924123800b02d6027414b84290372) (ReplayFast.packedGroup 6 0x137415084d70042032c0c780550085019e193802b06a90156186842b08ba119201cc2a1019600e404c84dd09ae005c0088021040a06e40df805505de0b94035839f046a1bfc1aa81b080ab004401084dd013200e40df81b911f203447178355276e08d430c404381664c545bc8b73169a28640f684b100ed00e604c84dd09ae005c008802116f22dcc5a68a19240a120a010c021004500d6a4682f4805f0044010c043004e084c141800b002e094c01780211c060b2c76093c31b4500860178021006a015401c8fae80ab00d4202802f002e4d1c00580270086094c109828305ca01546d28dc908ee35c4823873b1ab1015602a800b004e010c00b8253006a0b94202802f04260a0c5c9856b268e002c8408c170e76411c0778cf71c1901560058043002e094c172856b005e377c72e93f51e6100d60178017268e002c013804304a6008410982831d9a00d4037806700aa397405c8f9880df005c01382130506008401780350016010c1298dc505ca11dc4a782e31b2d0156109828300ce33dc02a90471c7a196c1728e5e80cf002c78d82e31cee253c1728f3280ab084c14180ef25e100d67d78dbd00fe38ca017c00b004e010c00b802104260a0c04c8ecd00aa00bc7d78dbd1f2e3c4401a8cf680a7084c141805280ab094c0688ed6806b00d466d402f8086002c00b80d104a50086021800b002e0dc4129802f013200847a68dc503060dc46d18d97129e11dc16a8dcb04050086021802f01323b3401382130506002c0108edf1e363f74019805399b633da010c043005e0264766800b004e005c12982130506014c01082cb264a11749794021804e084c14180430016005c129802f0132014c4868437085a112c4a7843704e6009c021800b002e094c017809900a63b341b8821305063e646a8845d09124c948088f5120420084812405386e2002c7808ec1030639dc4a78f3321be012e16a8dca805f009c109828306e200bc021800b1d02005c67286f119ee1d34701402f86e2010c01382130506002c00b80ab04f23394760802f01de4bc43784043804e084c00b804b0496014c00880431b6e38a402a80ef0555014e01382130096021a014c8cb0805009e1a284d70312002c00b90bd004e02541294027801642f400b80cd002206240358371041203b404082a109ae00a412a8269013e33645508ced18ce34dc9258c4506320bec10d802704f61d6c3a9872b0eba014c03383e31be1019e09280b280a701bc016814700a60b0c6ce402781fa009c06c806f00ce06440e3814700a616cc0634027816a009c58840298016005c1d48028804f2ac41428027159d00a6005801704a6391485e82d70412135c005801700521b1c2cf88c3063e109c7fd80a1153100a60c48081002202f485e82ed045200a205ec06f08ba0a12014c00b002e00440c4806b0dde082407680812176103c28f84f309da13d43db855b11960ffc1a88029016a37c40604081817a0624040814b018311740594081831202040e8838b01e6117420040819bf603b415084d70312002c00b81d1068a01ac04080c100622aba060c665001617fc4248f911e66206c1bd87bb032a2aac4fc845b11f64db2040c665069a03b426b818906b209ac14380f9057617fc0a181fb04ae02040b78179043233b406580b91c3502f6150838501da026c05e80b3003e049c0e8838b018205d42a0866504ae018c18e40c181da0f1436885ff10ad02f6641801708ba0d1485e80ed054202f409184e70716072a05ec345217a0a8405e89a909ce244c09f40bd805a002c2ff81271daa094a04dc1f703ea00b204ac3bf0542002ca0b8ce3019a48d46dc84a718120b5c11483f702a102369da85b4810f021c1f18bce810f0f8c0c482130046005c00584d70a364ac42078a951c89020e158858a80ab015404180b50059020e109802300aa005c005801109ba135c506823d0382280c4fe8a05039e0c9c021825280ab02f41098023010e015412580ff01de021c1098023098e052c00884dd09ae020a02ac08d016a021c14082130046131c00884dd09ae025404d837500aa2b7456b92a30bfe03bc78a409b816a11ac04d8cbf01f9026e1d9878d101202d404d81651611026e0779152812b02d405983f915aa2bec951807788b601da046c0870426008c263808d080a473400884dd09ae0c8c041c281012a03ec03780e5039e020a04ac0db0502049c04d809500aa030c13a93808137049c9f882a90286019a046c0ab0426008c00b803b0506002c5828ba125e201ea043c2130046005c005832704a6084c008804280ff002c1cc40438496002c11480870086002c1258087004a008c3b9808d1f5e01fc74440258f960094133841c80ff09346de804b0506002c4f0815900fe3c42043c24b00960934011800b010e01ac16b823107d64f62043c24b0096008c043823109ba0dbc16f881315820912043c3eb011a38ca025c04b010e008c060802309ae026a060c0991c95026e0058297053a0b0495e853e810f092c14f80871f12008c07f817d1d09021e12580870136042421482a10239026e04385730496012c00593b70f962244159947c810f093420a802280870b5c021406b85ca4f52021c7cb07a2099c19e40238542008c021801d0c6203840d9817100220c0c1c0806b010e0f9c2ff8176810f45c43c587fd0f26)) (q (ReplayFast.packedGroup 6 0x6c00e402d8436000c00282530016006c17f804f005a00ec548801d05422bcc4358237046a008c49b8f8901524eec40b820522160c142a28523084500ee00d802d04360bfc0888003009e001412980650b9607441098377040a12a2016c01b04360374001401b8436000c167800504a6002c16d82d906e20ad400d8657005a00f47428f8902b62884858800b061a08b41d78a13141e0c248c5402d800a195c10d82532162008e005806a8037086c167800504a60b6c16c802d00a20f041c58395072e0a8400d80050436000c129800b061a018c2d983a701263a1401e80991b0215ac10f87430e0e08b48b786d70076007c8598023024e2dcc3b08b3d16f618540c0403b9d0a086c002803b04a5014610d82cf000a094c10983af00a100b6167802d00ae0e541cb808a80370b6c167801b010d022e10d800504a6002c07680b080af00b410980518042001410d82cf04a6002c11682b5008d00b616c800504360b3c129800b05b615ac10f87410eea0c041d783b106663854198401b80363f0a011c5b300ad000e01680510006022c4a380228117000c01682a100a20cec1a48327056a251c03cc30d0962053c5948b4916c6285451691c126dd000e016800300df00bc0114003898e000c01682a100a2019e19d834904360c9c010805f861a12c40a78b2916922d8c50a8a2d29262182028c02d056a086c0028253001608d411682a1008e00848ba4047861a053c5948b49142a38e44309217060d010e594806f02822852016c02d068a084a01bc005043624843848ce525c603547cb402d800604aa00ec1d10425000e16c82db059e00740028003003e00b46a8826d0f3d00b601b8db71b8205746c8401d859e007400180050436094c005915904da032c6bc81ab036a17d41ca839f06bd007610d885f000a0dfc84087430e0e1cec3a7800301560dc415a857504a608b4005830d003a00b406682a1072a0e5c08b8063012616cc02b87630ebe1cac3be8043287a007c18a83390ca207d42cd90bb0a06097c0cf404396724754181402d8006086c00282530016084c0218222803b00146e24003859e0074001802d0ada086c002837f005e08848ac87430f3a011c26981b6808f39842b492f6803b000c00e8005082900760028003081e2f3c72294671c22054a001c01d000600b661a8d50800700740018037003d000e10d800506fe217c84087430e2e36dc6c38d9111a237040ae8003005900de85a8c14803b001410d8051003a456435b8e450e3201e200ec0050436014454d87430e0e217c00e8fdf1b863ddc749920702b249dc02c87f51f6a3c643568fc8803b00147bc8e951c7a09646e24005800a007469590b1005734ac1288e790cae01cc01e839b0426473405d401d803a005c858801d002e092400282130056032c050946103a500ae109802b04a201cc00e80ff002e02141248005008a00dc1dc8ab904ce4ac42118e44806f04e43e580968057007400b8251006d0076128800507ea007401582b7217900ae128808a803b0e8c02f83f300ce07c2002c251003a001402387790345001600e80172162092400b807301fe084c0028097005602ea002c28304363b343188ed101422e840028d548143154c83c403786de34bc768854d0022401ca638ce70a3e107c073401da342096c10d950d014200dc48982a104d2029c85e83951226007c0089467016200741e68445065a10e41818157177606cc74b8ab481630c3422e833e814f00dc10d80a104924d3407b403784360284766950d006e420439d90470096029c1aa9466814f084c14182492a1a0c045d0822f1aa90286318950d003a092401b842e812b1b9c0768623012a23041ec409f81262d9404d8b5b16c6285440691bb165102560768c430c4603d41ec4087871603aa040c2a100c7084c066806280ff3e240ad80fe80ef0ca4403921710c1018e00f806300222c8c03f830280c701dc04080ed063a37ec3328189057626a40ba8062810326a43698077240242c40c48093004e2a9203fc027216101de0fc845d059101d60b08de680cb07440368019098e0484032824303a2012c109828d004a340409d806f861a2d2471c82a91429019600c806504a6053409b8135061634040e883af04261a5c8e6401980de053403a851b048e0d1400c407580220d14a30807500da47247224075868a01b405885270a3e0d2416982eb0496137c8e48575029a0d6c20f83f080df0d14036c021042501a65a48a1517a20eb202ac4d900a9019600b846c80ab019426e90690dce0d24034822b00a901a69aa806d00d2019e1028d1f02c501565cb8d4c8097008c1094035806a0bfa01dc00b101900a62948d0d25720c6a010c0110042137426b82a10052172402a40298052004401084dd0542007c02180170506012c037846709f2019c2029467179e3554125824705c6384401d932b174201e426881ed00ea24fa037c0110042137426b82a100a9012e008802109ba135c1508043009601bc5e7404b8022008426e84d70542012c037c405239a015602a83228097004401084dd09ae0a8402180171c8a103c5a8804b074a2a54033835328cd012e26e84d7014e372c83b8d0d057e17ba014c0110042137426b82a10086005c87586c9002a2f3c722840f0a524ae4014806728ce0b94025835280d70ebc1aa40438022) (q (ReplayFast.packedGroup 6 0x3b34840873d0dee1cec379800d000a094c0058f8f1ef200747be4001803600cc0068005043639e41298e6b001600f43a1873d0e0e1bdc00385af0cae002400080ef03b1000672e8e550a6e058422e8000806f002c5b14009801a006c73c80070b5e00cc73587410fd6086c00282530016000c17b804f1f1e3d5c7c48f91196621fc288847d1f1624c47c140078066006c73c8e6b0e7a1bdc3a1870d0e0e1cec3b386f3001a086c002803d04a6002c0018121083600dc07794ff000e002402d80bf1efa3d747f78fed013618ec65982bd033a14da01ec01b1cf2086c00680030b2a0bda01dcf5b04223f2a01cce1f178e393201bce5d1c8224cc93a403595e20292017d41501d2069409a81af075e0e7c0f98697081e010a016caf300c5006e006801b003e01d4669401d8ada292464b401b80360f54016801d1aa900b6006821b000a000c129800b05ea032c1118029872a00e4109401d803a006c6a88489001a086c001856d07aa1adc7229467164a294c9038a8f031e02dc28f84ed1c990076006821b0006006c17a843708723ad41368dee8037003410d800500060bec0198253001608743a187070e2e006474a8f791eb6056493b81491cca3edc289818f0b123f640658b250a3e391429386fb083e10842798447019e236c1e1802906c5006610d800d00060bec25082f4801b001400e8cbd0e821fac016800d05c60bac6de8477003600646eb94911bbd006e23b8003000a36bc6ed816d07da1812006c005005a007465e87430f3a01042b68d97001a4b746eb400d805a001400d8345002a365c00e800d069201ec1f7800504364c4c21b809d1bb624fc24486c925b2374a00dc02d001a006c009402d803a32f43a1879d001a0d14123802f1aa200b409082e305d62f0c089810f006e00d49718f330466409201ad1df0e6e3334276855503c100b600e800d005e354461a8345128e012c016402f803a00340178019179e117c1c9402f868a0054017802d803a35441238349005a0fbc36480351d72122424d842d2022408492a9000806b00746a8842d086e2db47918f2f1cee49542448f24805b091c006802c805f0d1400a8247001a000c17e80d1005b2e845b68d54803b0d1400680051b8a091c78d8fdd0066086c76680528037000c06882fc8027001403d400d801a04cc00680130006491417e400d800a00346ef80050436004c0068ce5048e0d241a2832700062c6c3a087eb0f0a4d1c6d28d8b1b5e006c09082eb08ee007400c93f31bad007623b85df1b7a376c351819707da0e241c3860108d60d340b485be8037000c002800d1b5e362c1238da5268e086c0098ce516361cf437b87430e2e159c6de82fd1b2e064c08384e11cca106426784491bad003600982470006086c019800d0e223ebc10e87430e2e3d7c72e8f3100b2006c80d80351d720bac2b58b3a8037006c00c844905f9006e21d8e5c801b004c12392710e861cf438386f700360034175802d005e0074938873d0dee00b413c873b0ece159c1a48003167603bc5b6800700123c0c79980110e160af431c834d05f100d60ad8128801b000c00982fd06920c9c008800c803749c439e86f70e821fac3a187070e761bcc00982470006106c22482fd00322e4ca7f801a805f3c447d9824f1f51007600e8f2a805b395472f824f1c19007602c94fe8037159c0198e331cbe396493a8cef1c8213c4726401381a20b9417180050436360473587410fd6004c00d8003000a11dc6ef8d971b5e345c6eb401b868a005400982e505c6001410d8d811cd61cec823856b048e000c6d7841b1b4a362c6cb8dc9020e0f1c02e8d71011e02441418dab015a3732009c2e505c6001410d8d811cd61cf437b87430e0e1c5c39d90470006007400d82e305ca091c1a28012803b0b9417180050436360473587430e0e091c20d801d1cba2e4ca7f401d88360d1400a82e505c6001410d8d811cd615ac123801d005a2db473b8f21020e0f1c685820b281100b639e86f70e76411c19380031cfe3c0c7ae8d0719ee0f1c685892f2812340c0fd80d70e5e082a00dd01b1ebe3ae441390248027004c7998ebd10a6407a009c01300fa006c795401d85ca0b8c002821b1b0239ac39d9047048e0d14706801b862e33da00ac02f0095004e73b824f1d5d000e00d80030026013400a81d104260074123833b040a0a7414b82c1204e14fc42d85470d8a342200ec21b0006006c009801503a2084c04c804d000a094c1cf8af3047208d41bb801d035e06ec3d085470a62342200ec42901320bfc89985eb0ade066c5d686c8802b032c009c01b000a086c00982d305aa091c19d83451b02084c73582830e76411c01680151cde0074a1380a306ce1afca37401d868a0cec1a48327056a008403c40158036004c123834504260a0c16a800504360b4c6c08e6b0e76411c0168349002a024c0088035007636f47d78e89003a01f4789403b88f2256a01ac2831e1e00744ad8bb9024e3ab467b8d94805b001410d871119ca33dc414401d9b7a33dc7d7401580de131c1a280668027006c00180050436094c01682e10ade00748998d4b262e084c1d78af3002a432ca64803500261de200ec21b00060014129802d0ade006c00e82a115e608d401d8003000a086c129800b045a0ad45e98047298e1de400988310a3d00ee00892ba803b) (ReplayFast.packedGroup 6 0x60d1400190b10006000401380110606000c0008027010206cc0018913000a11740d640058062000a000c003217a0e5404986ef0412244c076801100022f14177801f019600140f58b8916f6152c0938166800b000c1ca8093061a1b4c22e81c9240207b2000c003217a0e540408913000a007c00b8253045a024c000803701360c342d9801102aa001c0f58b4701a60d84405400782b2026c1868007033a0722003c45d0619000600b8000800b00dc001800504a608b404090bd072a024c489814f0002026c18685b301a6202c3b18a15167205540074005800642f41248395000603b4008800506ae027a002c00301da137a001c0050012002c00383170042000c00a82528013001c18b8003001a00dc1148021003e00248858414801b001c18b80210006004c011835504a600a400687cb004a08a4113801905be4c541f19232803300d401781848027004c003800309ba00561f184148027000c003823109ba1054306801f22160052003c04b000e0044009835516ca28545948b630096185c1868b49029e21843c688091c0e2d6a009c01b0486000c18b802900264dec25d82bf0399004e11382430f96004c114800d006622941128019010600ba00dc0070006006c025830d04a608b41d78b49142a2ca45b181fd11a6485c8f4401b800e000c0118252800f012c00d8d2f000e19847c4400780960c3400d800700222d943698d2f00760c5c2638b49142a2ca45ae806916b607f4469878d0f761dbc41e810b090a122c1e7401b800e012c01d8e38800f000c18b8d2f00960c3401680390056094c00e822d1692053c50a8b2900ee2d72001c03d01e2006c04b8011003600f4003824d002e092418b80290f9632548f68019007e03140bd8a4d0702000a01fc03d003603c4186845d05a1006e01e8007049a005c044808504920c5c32b90cb18a60dbc00c91ed007e0b841dc801b1582000a01fc2f500060b1408c8ac10192509a01ec24900e6012c1868b49029e28540fe803d26322d8c430878d0e3a4c745ae934d16524eec5f2403d809628545a481fd061a1b6c12d824d00e60c5c01c8d2f16ba2d6c26591531c720d0c02280948077090c3718312807302340314025804a018a010c02100c500060008da2806f00047674035847e018a019c89100c500be1e58062805721ac0314029a8ae018a00ed1cf00c5006e1b480628033099c0314015800223ca009c85b00c500369db8062800f001c1248005001a03c400982d905e200041268ef900c23b1c1078ec080270934766801701e200fc16d80011de63b1c76f81db1cd90036003800501121de4015803e800f084c010841507c6001a004c07f1d09001e00384dd0002001c002865705e223cc00f400780020014129800b075e0d547674005868a001c0028349001900161a48009048e001400a838f000e0a2c221400d8676001400a84c704960c9c02f4009800e0cec002801500220a22003c06d000b0d14128800104963bcc00282470426092c17580010506001c6d18ec10f7a3bf2003c0011df10016000824b1de60004125801f1b4600040ad8e6c80073b5c000c0070012086c006800504a645d4009821b001a0014129800100060a5c00c82f5068e03a400e40198002032c0148008802700240028007081d00260068005043600241294007800e4914000400780020034001821b05ee165417d4001800a001c000807a800f006402780070026086c006800504a600046db90b10a02008a00cc0070026003400280011b6e31f400f4013843600340028253000610145459069054208d40068005000236dc26c8a30800f0014000807b000e001400984132391004e006821b00060bec2b785bd000f001c0008012800f001c73c8018800f086c006800504a6002c000800305ee0bec2b5804f043e1cec3b391c92216150c2a380070042135c10990e9072a057c9aa81391b1e040489640078002000c0028dae80030004006821b000a094c003802f003600cc01a91750006242201ac049013a085c87b40338002003410d80050066094c003801b005e01c401a9175001a086c2c480030c7e2a2c78e82a11c7100d600d8005001a00cc0388007000238847bc8f892062233466b8f828067003400080070436001412985af0cae45d401b402f800a001c000800d0436094c20880098016088a003c00700360034002821b04a60024024941313ee04d41a3801d875e1a5a004c0330002086c76690810e761d9c006800504a6001c00d800905e2396c00e84390016000c70f8e331c9a00e466f8301069e49941478e18803b086c76690810e761d9c006800504a6002c0018f5b1f2e08547e5834f178e3d141808af324c900260198001001a001c00d800300123544a3384391c3e397c57885df209e121c72c8e4d1c223912004c21b0006003417b800504a6002c7bc8f5b1fba38f47f085df0c761bf43d185111fb206f402a8434800f006c263800102420034002821b04a6002c017801b000200cc10d8ecd21021cec003800908720004019821b1d9a420439d873d0dee1d0c38386f31cba49d472040098de600cc0018fdd1c7a3edc02d9409246202bc251917f0075001e019800104363b34840873d0dee001c0048439000a086c01a8e5c80133f747f088651f6d001e01980010436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33211 : (runProg 6 (evenMask 217) (s33211,get4 s33211 0) p33211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h54 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R (R (R Z7815 u54 54) u116 116) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z4913 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1815,(R Z5667 u36 36),Z1815,Z1815⟩,⟨(R Z2987 u26 26),(R Z6914 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4160,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5048 u76 76),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2141,(R Z5821 u106 106),Z2141,Z2141⟩,⟨Z3196,Z7108,Z3196,Z3196⟩⟩,⟨⟨Z406,(R Z4516 u36 36),Z406,Z406⟩,⟨Z1341,(R Z5176 u106 106),Z1341,Z1341⟩,⟨(R Z2347 u111 111),Z6134,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3328,(R (R Z7305 u54 54) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),Z4757,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1515,(R Z5407 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2632 113),Z6713,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3594,Z7674,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R (R (R Z7849 u54 54) u116 116) u118 118),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R (R Z4950 u76 76) u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1912,(R (R Z5710 u36 36) u106 106),Z1912,Z1912⟩,⟨(R u127 Z3050 127),Z6972,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4286 u86 86) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5087 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2157,(R Z5852 u106 106),Z2157,Z2157⟩,⟨(R Z3227 u118 118),Z7158,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z459,(R Z4580 u36 36),Z459,Z459⟩,⟨Z1390,(R Z5324 u86 86),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6286 u54 54) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3439,(R (R Z7368 u54 54) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z696,(R Z4796 u86 86),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5466 u36 36) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z6759,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R (R Z7710 u54 54) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z4999 u76 76),Z969,Z969⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨Z3093,(R (R Z7007 u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z275,(R Z4342 u106 106),Z275,Z275⟩,⟨(R u90 Z1264 90),Z5127,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2238 u111 111),Z5978,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3252 127),(R (R Z7186 u54 54) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4668 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,(R Z5358 u86 86),Z1427,Z1427⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,Z7439,Z3493,Z3493⟩⟩,⟨⟨Z718,(R Z4849 u36 36),Z718,Z718⟩,⟨(R u88 Z1647 88),(R Z5598 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z2846 127),Z6843,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3725,(R (R Z7746 u54 54) u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4080 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1049,(R (R Z5019 u36 36) u76 76),Z1049,Z1049⟩,⟨Z2084,(R (R Z5771 u36 36) u106 106),Z2084,Z2084⟩,⟨(R u63 Z3126 63),Z7041,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4468,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),(R Z5149 u36 36),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,Z6059,Z2295,Z2295⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7256,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z585,(R (R Z4735 u76 76) u86 86),Z585,Z585⟩,⟨Z1482,(R (R Z5379 u36 36) u86 86),Z1482,Z1482⟩,⟨Z2541,(R (R Z6622 u54 54) u118 118),Z2541,Z2541⟩,⟨Z3540,(R (R Z7632 u54 54) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z742 79),(R Z4884 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),(R Z5636 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2927 49),(R (R Z6883 u54 54) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3793,(R (R Z7768 u54 54) u118 118),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,Z7836,(R u1 Z9 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4918 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1853,Z5685,Z1853,Z1853⟩,⟨(R u90 Z2998 90),Z6921,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u84 Z183 84),Z4184,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1151 u24 24),(R Z5056 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2145,Z5826,Z2145,Z2145⟩,⟨(R Z3201 u54 54),(R (R Z7126 u54 54) u118 118),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z4532,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,Z5181,Z1363,Z1363⟩,⟨Z2355,Z6154,Z2355,Z2355⟩,⟨Z3359,Z7343,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),Z4762,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1526 u26 26),(R Z5417 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2636 113),Z6727,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R (R Z7680 u54 54) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4956 u36 36) u76 76),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z1922 u102 102),(R Z5715 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3061 127),(R (R Z6980 u54 54) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,(R Z4302 u86 86),Z244,Z244⟩,⟨(R u88 Z1218 88),(R Z5095 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2214,Z5861,Z2214,Z2214⟩,⟨(R u63 Z3233 63),Z7162,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4624 u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,(R (R Z5342 u36 36) u86 86),Z1400,Z1400⟩,⟨(R u112 Z2493 112),Z6318,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3455,(R Z7389 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z704,(R Z4806 u106 106),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5472 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2750 u118 118),(R Z6790 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3661,(R (R Z7725 u54 54) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4024 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5004 u76 76),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2019,Z5744,Z2019,Z2019⟩,⟨Z3107,Z7022,Z3107,Z3107⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4360,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1273,Z5132,Z1273,Z1273⟩,⟨Z2245,Z5998,Z2245,Z2245⟩,⟨(R u127 Z3259 127),Z7227,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4676,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5363 u36 36) u86 86),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2528 113),Z6490,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R (R Z7466 u54 54) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z722,Z4857,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5605,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),(R (R Z6854 u54 54) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R Z7756 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R Z5031 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2108,(R Z5776 u36 36),Z2108,Z2108⟩,⟨(R u63 Z3140 63),Z7049,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4484,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1329 90),(R Z5154 u36 36),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2318,Z6078,Z2318,Z2318⟩,⟨(R u127 Z3297 127),Z7279,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z589,(R Z4740 u76 76),Z589,Z589⟩,⟨Z1495,(R Z5391 u86 86),Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z6670,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,Z7638,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z747 79),Z4889,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),Z5644,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2946 113),Z6895,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3800,(R (R Z7789 u54 54) u118 118),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R (R (R Z7840 u54 54) u116 116) u118 118),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4940 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1868 u116 116),Z5693,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z3012 u106 106),Z6933,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4262 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R Z5077 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2149,(R Z5838 u106 106),Z2149,Z2149⟩,⟨Z3213,Z7133,Z3213,Z3213⟩⟩,⟨⟨(R u65 Z440 65),Z4550,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z5186,Z1370,Z1370⟩,⟨(R u38 Z2365 38),(R (R Z6163 u54 54) u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3412,(R (R Z7351 u54 54) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z683,Z4767,Z683,Z683⟩,⟨(R u90 Z1533 90),(R Z5447 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2668 u36 36),Z6738,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3618,(R (R Z7687 u54 54) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3978,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z4981 u36 36) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5727,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z3071,(R Z6989 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z255,Z4320,Z255,Z255⟩,⟨(R u88 Z1228 88),Z5101,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2219,Z5872,Z2219,Z2219⟩,⟨(R u63 Z3238 63),Z7166,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4644,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5349 u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6418,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3462,(R (R (R Z7395 u54 54) u116 116) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z709,(R Z4828 u36 36),Z709,Z709⟩,⟨Z1606,(R Z5491 u106 106),Z1606,Z1606⟩,⟨(R u63 Z2814 63),Z6817,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,(R Z7731 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5009 u76 76),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5761 u36 36) u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3118 u116 116),Z7027,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z300,Z4368,Z300,Z300⟩,⟨(R u90 Z1316 90),(R Z5138 u36 36),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z6022 u54 54) u118 118),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3265 63),Z7237,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4700,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1468,(R Z5368 u86 86),Z1468,Z1468⟩,⟨(R u113 Z2532 113),(R Z6558 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3519,(R (R (R Z7486 u54 54) u116 116) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z728 15),(R Z4862 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5611 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u40 Z2876 40),Z6870,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3739,(R Z7760 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z139,Z4130,Z139,Z139⟩,⟨Z1075,(R (R Z5036 u76 76) u106 106),Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R Z5781 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),Z7058,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4494,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1333 90),Z5166,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2328,(R Z6090 u116 116),Z2328,Z2328⟩,⟨Z3317,(R Z7284 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z619 15),(R Z4745 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1500,(R Z5396 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2576 113),(R (R Z6694 u54 54) u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3578,Z7646,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z754 79),Z4901,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,Z5651,Z1798,Z1798⟩,⟨(R u113 Z2955 113),Z6900,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3828,Z7803,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,Z7845,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),Z5705,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z3035 63),(R (R Z6944 u54 54) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4276 u36 36) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R Z5082 u86 86),Z1167,Z1167⟩,⟨Z2153,(R Z5844 u106 106),Z2153,Z2153⟩,⟨Z3222,(R (R Z7143 u54 54) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z449 65),(R Z4568 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,(R Z5315 u86 86),Z1383,Z1383⟩,⟨(R u112 Z2377 112),(R Z6222 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3420,(R Z7359 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z692,(R (R Z4789 u36 36) u86 86),Z692,Z692⟩,⟨Z1542,(R Z5457 u106 106),Z1542,Z1542⟩,⟨(R (R Z2673 u20 20) u36 36),Z6747,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3633,Z7696,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R Z4988 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5732 u106 106),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z3085,Z6997,Z3085,Z3085⟩⟩,⟨⟨(R u38 Z263 38),(R Z4330 u36 36),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1256 u26 26),Z5121,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2230,Z5931,Z2230,Z2230⟩,⟨(R u63 Z3247 63),(R (R (R Z7170 u54 54) u116 116) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4661 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u90 Z1421 90),(R (R Z5353 u36 36) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2514 49),(R (R Z6443 u54 54) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,Z7423,Z3467,Z3467⟩⟩,⟨⟨Z714,(R Z4839 u36 36),Z714,Z714⟩,⟨(R Z1630 u24 24),Z5587,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2834 127),Z6829,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3718,Z7740,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4058 u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1026,(R (R (R Z5014 u36 36) u76 76) u106 106),Z1026,Z1026⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5766 u36 36),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z3122 u116 116),(R (R Z7032 u54 54) u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4444 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1320 90),Z5143,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 Z2274 112),Z6034,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3271 63),Z7251,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z579,Z4728,Z579,Z579⟩,⟨Z1478,(R (R Z5374 u36 36) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2536 113),Z6570,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3531,(R (R Z7586 u54 54) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z734 15),(R Z4876 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1754,(R Z5616 u36 36),Z1754,Z1754⟩,⟨(R u49 Z2914 49),Z6877,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3765,(R (R Z7764 u54 54) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4148,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1093,(R Z5042 u76 76),Z1093,Z1093⟩,⟨Z2135,(R Z5788 u36 36),Z2135,Z2135⟩,⟨(R u127 Z3165 127),Z7067,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4508,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1337 90),Z5171,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2342 u111 111),Z6110,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3323,(R (R (R Z7290 u54 54) u116 116) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z634 15),(R Z4750 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R (R Z5401 u86 86) u106 106),Z1508,Z1508⟩,⟨(R u49 Z2596 49),(R (R (R Z6703 u54 54) u116 116) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3587,(R (R Z7650 u54 54) u118 118),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z761 15),(R Z4906 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,Z5660,Z1810,Z1810⟩,⟨Z2965,Z6906,Z2965,Z2965⟩,⟨Z3842,(R (R Z7810 u54 54) u118 118),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R (R Z7817 u54 54) u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R (R Z4914 u76 76) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,(R Z5669 u36 36),Z1817,Z1817⟩,⟨(R Z2989 u26 26),(R (R Z6915 u54 54) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4164 u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1129,(R Z5050 u76 76),Z1129,Z1129⟩,⟨Z2142,(R Z5822 u106 106),Z2142,Z2142⟩,⟨(R Z3198 u54 54),Z7114,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u1 Z408 1),Z4524,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R Z5177 u106 106),Z1343,Z1343⟩,⟨Z2348,Z6138,Z2348,Z2348⟩,⟨Z3351,(R (R Z7330 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R Z4758 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z5409 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6714,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R (R Z7676 u54 54) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R (R Z7851 u54 54) u118 118),(R u65 Z29 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4951 u76 76) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1918 u102 102),(R Z5711 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3051 127),Z6973,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4288 u86 86) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5091,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R Z3228 u118 118),Z7159,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z460,(R Z4584 u36 36),Z460,Z460⟩,⟨Z1392,(R Z5326 u86 86),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6287 u54 54) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3451,(R (R Z7375 u54 54) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z697,(R Z4797 u86 86),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5468 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z6762 u54 54) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R (R Z7721 u54 54) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4012 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5000 u76 76),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z1978 40),Z5740,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3094,Z7010,Z3094,Z3094⟩⟩,⟨⟨Z284,(R Z4344 u106 106),Z284,Z284⟩,⟨(R u90 Z1265 90),(R Z5128 u36 36),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2240 u111 111),Z5982,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3253 127),Z7197,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4670 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1429 84),(R Z5360 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2525 113),(R Z6482 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R (R Z7442 u54 54) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z719,Z4851,Z719,Z719⟩,⟨Z1655,Z5600,Z1655,Z1655⟩,⟨(R u127 Z2847 127),(R Z6845 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3729,Z7747,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4084 u36 36) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R (R Z5020 u36 36) u76 76),Z1063,Z1063⟩,⟨Z2087,(R (R Z5772 u36 36) u106 106),Z2087,Z2087⟩,⟨(R u63 Z3127 63),Z7043,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4470,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1326 90),(R (R Z5150 u36 36) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2300,Z6062,Z2300,Z2300⟩,⟨(R u127 Z3294 127),(R (R Z7263 u54 54) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z586,(R Z4736 u76 76),Z586,Z586⟩,⟨Z1490,(R (R Z5380 u36 36) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R (R Z6623 u54 54) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,Z7633,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),(R Z4886 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5637 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2932 49),Z6884,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3794,(R (R Z7774 u54 54) u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R Z7837 u116 116),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4919 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1859,Z5686,Z1859,Z1859⟩,⟨(R u90 Z3004 90),Z6927,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u84 Z186 84),Z4186,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1153 u24 24),(R Z5073 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z5827,Z2146,Z2146⟩,⟨(R Z3202 u54 54),Z7127,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z4536,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z5182,Z1364,Z1364⟩,⟨(R u38 Z2356 38),Z6155,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3375,Z7344,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),Z4763,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1527 90),Z5432,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2645 u116 116),(R (R Z6729 u54 54) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3615,(R (R Z7683 u54 54) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R (R Z4959 u76 76) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1923,(R Z5716 u36 36),Z1923,Z1923⟩,⟨(R u127 Z3062 127),Z6982,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R Z4306 u86 86),Z247,Z247⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5096,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2215,Z5862,Z2215,Z2215⟩,⟨(R u63 Z3234 63),Z7163,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z481,Z4628,Z481,Z481⟩,⟨Z1401,(R Z5344 u86 86),Z1401,Z1401⟩,⟨(R u112 Z2499 112),Z6334,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3456,(R (R Z7390 u54 54) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z705,Z4811,Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5481 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,(R (R Z6791 u54 54) u118 118),Z2806,Z2806⟩,⟨Z3677,Z7726,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5005 u76 76) u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2022,Z5750,Z2022,Z2022⟩,⟨Z3109,Z7023,Z3109,Z3109⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4362,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1274,Z5135,Z1274,Z1274⟩,⟨Z2246,Z6006,Z2246,Z2246⟩,⟨(R u127 Z3261 127),Z7233,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4684,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1438 84),(R Z5365 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2529 113),Z6494,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3503,(R (R Z7477 u54 54) u118 118),Z3503,Z3503⟩⟩,⟨⟨Z723,Z4858,Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5607,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2855,(R Z6860 u116 116),Z2855,Z2855⟩,⟨Z3735,(R (R Z7757 u54 54) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4125 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z5033 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2109,(R Z5777 u36 36),Z2109,Z2109⟩,⟨(R u127 Z3151 127),(R Z7050 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z353,(R Z4486 u106 106),Z353,Z353⟩,⟨(R u90 Z1330 90),(R Z5155 u36 36),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2319,Z6082,Z2319,Z2319⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7280 u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z590,(R (R Z4741 u36 36) u76 76),Z590,Z590⟩,⟨Z1496,(R Z5392 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2550 49),Z6674,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3561,(R Z7640 u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z748 79),Z4891,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),Z5645,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2947 113),Z6897,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R (R Z7792 u54 54) u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7841 u116 116),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4941 u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5697,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3018,Z6934,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z211 1),(R Z4266 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),(R (R Z5078 u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2150,(R Z5840 u106 106),Z2150,Z2150⟩,⟨Z3215,(R Z7134 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z441 65),Z4552,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5190,Z1375,Z1375⟩,⟨(R u38 Z2366 38),Z6166,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3413,Z7352,Z3413,Z3413⟩⟩,⟨⟨Z688,(R Z4786 u86 86),Z688,Z688⟩,⟨Z1536,Z5449,Z1536,Z1536⟩,⟨(R (R Z2670 u20 20) u36 36),Z6742,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3619,Z7689,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3986 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z4983 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1929 38),Z5729,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3073,(R (R Z6990 u54 54) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u38 Z256 38),Z4322,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5116,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2223,Z5903,Z2223,Z2223⟩,⟨(R u63 Z3239 63),(R Z7167 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4648,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5350 u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6434,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3463,(R (R Z7397 u54 54) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z710,Z4836,Z710,Z710⟩,⟨(R Z1627 u24 24),(R Z5492 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2815 63),Z6818,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3706,(R (R Z7732 u54 54) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5010 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5762 u36 36),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3119 u116 116),(R Z7028 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4428,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1317 90),Z5140,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2264 u36 36) u48 48),(R (R Z6023 u54 54) u118 118),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u63 Z3266 63),Z7238,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z567,Z4704,Z567,Z567⟩,⟨Z1469,(R Z5370 u86 86),Z1469,Z1469⟩,⟨(R u113 Z2533 113),(R (R Z6562 u54 54) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3527,(R (R Z7488 u54 54) u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z730 15),(R Z4863 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5612 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6872 u54 54) u118 118),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3741,(R (R Z7761 u54 54) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,⟨Z1081,(R (R Z5039 u76 76) u106 106),Z1081,Z1081⟩,⟨(R Z2131 u106 106),(R Z5782 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),Z7062,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4502,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1334 90),Z5167,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2329,(R (R Z6094 u54 54) u118 118),Z2329,Z2329⟩,⟨Z3318,(R (R Z7285 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z620 15),(R Z4746 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1502,(R (R Z5397 u86 86) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2577 113),(R (R Z6695 u54 54) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3582,Z7647,Z3582,Z3582⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4902,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1799,(R Z5653 u36 36),Z1799,Z1799⟩,⟨(R u113 Z2956 113),Z6901,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,Z7804,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R (R (R Z7846 u54 54) u116 116) u118 118),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4946 u76 76) u86 86),Z864,Z864⟩,⟨(R u38 Z1874 38),Z5706,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z3037 63),Z6945,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4281 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R Z5083 u86 86),Z1168,Z1168⟩,⟨Z2154,(R Z5846 u106 106),Z2154,Z2154⟩,⟨(R Z3224 u118 118),Z7146,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4570 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,(R Z5319 u86 86),Z1387,Z1387⟩,⟨(R u112 Z2378 112),(R (R Z6225 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3432,(R (R Z7360 u54 54) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z693,(R Z4791 u86 86),Z693,Z693⟩,⟨(R u90 Z1545 90),Z5462,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2700,Z6749,Z2700,Z2700⟩,⟨Z3637,(R (R Z7703 u54 54) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4000,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R Z4990 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5735 u106 106),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z3086,(R Z6998 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z264,(R Z4332 u36 36),Z264,Z264⟩,⟨(R Z1259 u26 26),Z5124,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2235,(R (R Z5947 u54 54) u118 118),Z2235,Z2235⟩,⟨(R u127 Z3248 127),(R Z7171 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z512,(R Z4662 u106 106),Z512,Z512⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5355 u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u49 Z2515 49),Z6446,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,Z7424,Z3488,Z3488⟩⟩,⟨⟨Z715,(R Z4842 u106 106),Z715,Z715⟩,⟨(R Z1631 u24 24),(R Z5588 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2837 127),Z6835,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3719,Z7742,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4062 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,(R (R Z5015 u36 36) u76 76),Z1037,Z1037⟩,⟨(R u40 Z2040 40),(R Z5767 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3123 u116 116),Z7033,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z4448,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1321 90),Z5145,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2276,Z6042,Z2276,Z2276⟩,⟨(R u63 Z3273 63),Z7252,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z580,Z4730,Z580,Z580⟩,⟨Z1479,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1479,Z1479⟩,⟨(R u113 Z2537 113),Z6586,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3533,(R (R Z7595 u54 54) u118 118),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z737 15),Z4877,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5630,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2917 49),(R (R Z6879 u54 54) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3767,Z7765,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4149 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1097 u24 24),(R Z5044 u76 76),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2138,(R Z5817 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3166 127),Z7072,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4510,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1338 90),(R Z5172 u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2343 u111 111),Z6118,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3324,(R Z7291 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z645 79),(R Z4752 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,(R (R Z5402 u86 86) u106 106),Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R Z6706 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z7651,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z763 15),(R Z4908 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1812,Z5661,Z1812,Z1812⟩,⟨Z2966,Z6907,Z2966,Z2966⟩,⟨Z3843,Z7811,Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,Z7833,(R u1 Z6 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4915 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1846,(R Z5670 u36 36),Z1846,Z1846⟩,⟨(R Z2990 u26 26),Z6916,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u84 Z177 84),Z4168,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1141,(R Z5054 u76 76),Z1141,Z1141⟩,⟨Z2143,Z5823,Z2143,Z2143⟩,⟨(R Z3199 u54 54),(R (R Z7116 u54 54) u118 118),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4528 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨(R u38 Z2353 38),Z6146,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3352,Z7332,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),Z4760,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R Z5415 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2634 113),Z6720,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3602,Z7677,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R (R (R Z7852 u54 54) u116 116) u118 118),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),(R Z4953 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1919 u102 102),(R Z5712 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3056 127),Z6976,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4290 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5092 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2191,Z5855,Z2191,Z2191⟩,⟨(R Z3229 u118 118),(R Z7160 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z470,(R Z4586 u36 36),Z470,Z470⟩,⟨Z1393,(R Z5340 u86 86),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6307,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,(R (R Z7386 u54 54) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z702,(R Z4798 u86 86),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5470 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z6777 u54 54) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,Z7722,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),(R Z5001 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2015,Z5741,Z2015,Z2015⟩,⟨Z3096,(R (R Z7014 u54 54) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R Z294 u86 86),Z4346,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1267 90),Z5130,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2241 u111 111),Z5986,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3254 127),(R (R Z7200 u54 54) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4672 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5361 u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2526 113),(R (R Z6486 u54 54) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R (R Z7451 u54 54) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z720,Z4853,Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z6846 u54 54) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3730,Z7754,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4116 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,(R (R Z5029 u76 76) u106 106),Z1064,Z1064⟩,⟨Z2104,(R (R Z5773 u36 36) u106 106),Z2104,Z2104⟩,⟨(R u63 Z3128 63),Z7047,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4475 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1327 90),(R Z5151 u36 36),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2313,Z6066,Z2313,Z2313⟩,⟨(R u127 Z3295 127),(R (R Z7270 u54 54) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z587,(R Z4738 u76 76),Z587,Z587⟩,⟨Z1491,(R (R Z5381 u36 36) u86 86),Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R (R Z6666 u54 54) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3543,Z7634,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z744 79),(R Z4887 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨(R u113 Z2940 113),Z6885,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3797,(R (R Z7785 u54 54) u118 118),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R (R Z7838 u54 54) u118 118),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5690 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u90 Z3006 90),(R (R Z6930 u54 54) u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z189 u76 76),Z4188,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1154 u24 24),(R Z5075 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2147,Z5835,Z2147,Z2147⟩,⟨(R Z3203 u54 54),Z7131,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),Z4544,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z5184,Z1366,Z1366⟩,⟨(R u38 Z2357 38),(R Z6158 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3378,Z7347,Z3378,Z3378⟩⟩,⟨⟨Z669,Z4765,Z669,Z669⟩,⟨Z1529,Z5437,Z1529,Z1529⟩,⟨Z2652,Z6730,Z2652,Z2652⟩,⟨Z3616,Z7684,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z917,(R Z4964 u76 76),Z917,Z917⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5725 u106 106),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z3063 127),Z6987,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z249,(R Z4310 u86 86),Z249,Z249⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5099,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨(R u63 Z3235 63),(R Z7164 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4632,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1404,(R (R Z5345 u86 86) u106 106),Z1404,Z1404⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R (R Z6342 u54 54) u118 118),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3458,Z7391,Z3458,Z3458⟩⟩,⟨⟨Z706,Z4812,Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5486,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2808 63),Z6812,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3697,(R (R Z7728 u54 54) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5006 u76 76),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5751,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3113,(R (R Z7025 u54 54) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4364,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1287,Z5136,Z1287,Z1287⟩,⟨Z2252,Z6014,Z2252,Z2252⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7235 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4688,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R (R Z5366 u86 86) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R (R Z6526 u54 54) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,(R (R Z7481 u54 54) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z726 15),(R Z4860 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5609 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2859,(R (R Z6861 u54 54) u118 118),Z2859,Z2859⟩,⟨Z3737,Z7758,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4126 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R Z5034 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2121,(R Z5778 u36 36),Z2121,Z2121⟩,⟨(R u127 Z3152 127),(R (R Z7051 u54 54) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4488 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 Z1331 90),(R Z5156 u36 36),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2326,Z6086,Z2326,Z2326⟩,⟨(R u127 Z3299 127),(R (R Z7281 u54 54) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z591,(R Z4743 u76 76),Z591,Z591⟩,⟨Z1497,(R Z5394 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2551 49),(R (R Z6683 u54 54) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,(R (R Z7641 u54 54) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),Z4893,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,Z5646,Z1796,Z1796⟩,⟨(R u113 Z2952 113),(R Z6898 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3826,(R (R (R Z7794 u54 54) u116 116) u118 118),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R Z7842 u54 54) u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5699,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z3024 63),Z6935,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4270 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),(R Z5080 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2151,(R Z5841 u106 106),Z2151,Z2151⟩,⟨Z3216,(R (R Z7135 u54 54) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z446 65),(R Z4560 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5191,Z1381,Z1381⟩,⟨Z2367,Z6194,Z2367,Z2367⟩,⟨Z3417,Z7356,Z3417,Z3417⟩⟩,⟨⟨Z689,(R Z4787 u86 86),Z689,Z689⟩,⟨(R u90 Z1538 90),Z5451,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6743,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3620,Z7693,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R (R Z4984 u76 76) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u38 Z1931 38),Z5730,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3079,Z6995,Z3079,Z3079⟩⟩,⟨⟨Z261,Z4324,Z261,Z261⟩,⟨Z1235,(R Z5117 u36 36),Z1235,Z1235⟩,⟨Z2224,Z5907,Z2224,Z2224⟩,⟨(R u63 Z3241 63),(R (R Z7168 u54 54) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4652 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5351 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6438 u116 116),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3464,Z7412,Z3464,Z3464⟩⟩,⟨⟨Z711,Z4837,Z711,Z711⟩,⟨(R Z1628 u24 24),(R Z5493 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2820 63),Z6824,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3707,(R Z7738 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,⟨Z1023,(R Z5011 u76 76),Z1023,Z1023⟩,⟨(R Z2029 u111 111),(R Z5763 u36 36),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3120,(R (R Z7029 u54 54) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z309 15),(R Z4432 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1318 90),(R Z5141 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2266 u36 36),Z6026,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u63 Z3268 63),Z7243,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z573,Z4708,Z573,Z573⟩,⟨Z1470,(R Z5371 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R (R Z6563 u54 54) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3528,Z7567,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z731 15),(R Z4866 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z5614 u36 36),Z1712,Z1712⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6873,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3756,Z7762,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z146,Z4142,Z146,Z146⟩,⟨Z1082,(R (R Z5040 u76 76) u106 106),Z1082,Z1082⟩,⟨(R Z2133 u106 106),(R Z5786 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),Z7063,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4504,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u90 Z1335 90),Z5169,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2330,(R (R Z6095 u54 54) u118 118),Z2330,Z2330⟩,⟨Z3319,Z7286,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z621 15),(R Z4748 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5398 u86 86) u106 106),Z1503,Z1503⟩,⟨(R (R Z2593 u116 116) u118 118),Z6698,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3585,Z7648,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z759 15),Z4903,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,Z5655,Z1808,Z1808⟩,⟨(R u113 Z2958 113),Z6902,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,(R (R Z7806 u54 54) u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R Z7847 u116 116),(R u65 Z26 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4947 u76 76) u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1897,Z5707,Z1897,Z1897⟩,⟨(R u127 Z3045 127),Z6960,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4282 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1171,(R Z5085 u86 86),Z1171,Z1171⟩,⟨Z2155,(R Z5850 u106 106),Z2155,Z2155⟩,⟨(R Z3225 u118 118),(R (R Z7150 u54 54) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4572 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5320 u86 86) u106 106),Z1388,Z1388⟩,⟨(R u112 Z2390 112),(R (R Z6226 u54 54) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,Z7361,Z3434,Z3434⟩⟩,⟨⟨Z694,(R (R Z4792 u86 86) u106 106),Z694,Z694⟩,⟨(R Z1550 u86 86),Z5463,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2719 49),Z6752,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,Z7708,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R Z4991 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z1942 38),(R Z5736 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3087,(R (R Z6999 u54 54) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u38 Z267 38),Z4338,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1260 u26 26),Z5125,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2236 u111 111),Z5954,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3249 127),(R (R Z7172 u54 54) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4663 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1424 90),(R (R Z5356 u86 86) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2518 49),Z6454,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,Z7429,Z3489,Z3489⟩⟩,⟨⟨Z716,Z4847,Z716,Z716⟩,⟨(R u88 Z1643 88),Z5592,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 Z2840 127),(R (R Z6837 u54 54) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3722,Z7743,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1045,(R (R Z5016 u36 36) u76 76),Z1045,Z1045⟩,⟨(R u40 (R u38 Z2046 38) 40),(R (R Z5768 u36 36) u106 106),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3124,(R (R (R Z7034 u54 54) u116 116) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z334 79),Z4452,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1322 90),Z5146,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2285 112),Z6050,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3291 127),Z7253,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z581,Z4732,Z581,Z581⟩,⟨Z1480,(R (R Z5376 u36 36) u86 86),Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R (R Z6594 u54 54) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,(R (R Z7603 u54 54) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z738 15),Z4881,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5631,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2920 49),Z6880,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3773,(R (R (R Z7766 u54 54) u116 116) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4151 u36 36),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5045 u76 76),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2139,(R Z5818 u106 106),Z2139,Z2139⟩,⟨Z3175,(R (R Z7080 u54 54) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z396 88),Z4512,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u90 Z1339 90),(R Z5173 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2344 u111 111),Z6122,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3325,(R (R Z7292 u54 54) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z646 79),Z4753,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z5405 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R (R Z6710 u54 54) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R (R Z7658 u54 54) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z764 15),(R Z4910 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1813,Z5662,Z1813,Z1813⟩,⟨Z2968,Z6908,Z2968,Z2968⟩,⟨Z3847,(R (R Z7813 u54 54) u118 118),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R (R Z7835 u54 54) u118 118),(R u1 Z8 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4916 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1848,(R Z5671 u36 36),Z1848,Z1848⟩,⟨(R u90 Z2995 90),Z6917,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u84 Z179 84),Z4180,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1150 u24 24),(R Z5055 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2144,Z5825,Z2144,Z2144⟩,⟨Z3200,Z7117,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z414 1),Z4530,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,Z5180,Z1362,Z1362⟩,⟨Z2354,Z6150,Z2354,Z2354⟩,⟨Z3357,(R (R Z7341 u54 54) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),(R Z4761 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1525 u26 26),(R Z5416 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2635 113),Z6721,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R Z7679 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4955 u76 76),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R Z1920 u102 102),(R Z5714 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3057 127),Z6978,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4294 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),Z5094,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R u63 Z3232 63),(R (R Z7161 u54 54) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z472,(R Z4588 u36 36),Z472,Z472⟩,⟨Z1394,(R Z5341 u86 86),Z1394,Z1394⟩,⟨(R u112 Z2492 112),Z6310,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3454,Z7387,Z3454,Z3454⟩⟩,⟨⟨Z703,Z4801,Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5471 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z6783,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7724 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4022 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5002 u36 36) u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2016,Z5742,Z2016,Z2016⟩,⟨Z3100,Z7015,Z3100,Z3100⟩⟩,⟨⟨(R Z295 u102 102),Z4358,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1268 90),(R Z5131 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨(R u127 Z3257 127),(R (R Z7225 u54 54) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4674,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1433 90),(R Z5362 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2527 113),(R (R Z6487 u54 54) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R (R Z7459 u54 54) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z721,Z4856,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5603,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),Z6847,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3732,Z7755,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4118 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R Z5030 u76 76),Z1065,Z1065⟩,⟨Z2107,(R Z5774 u36 36),Z2107,Z2107⟩,⟨(R u63 Z3139 63),Z7048,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4476 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1328 90),(R Z5152 u36 36),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2314,Z6070,Z2314,Z2314⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7278,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z588,(R Z4739 u76 76),Z588,Z588⟩,⟨Z1494,(R (R Z5390 u86 86) u106 106),Z1494,Z1494⟩,⟨(R u49 Z2545 49),(R (R Z6667 u54 54) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3553,Z7635,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),(R Z4888 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),Z5640,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2943 113),Z6891,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3799,(R Z7788 u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7839,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4939 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5692 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u90 Z3009 90),Z6931,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4254 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R Z5076 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2148,Z5837,Z2148,Z2148⟩,⟨Z3209,Z7132,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z437 65),Z4548,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1367,Z5185,Z1367,Z1367⟩,⟨Z2358,(R (R Z6162 u54 54) u118 118),Z2358,Z2358⟩,⟨Z3397,Z7348,Z3397,Z3397⟩⟩,⟨⟨Z671,Z4766,Z671,Z671⟩,⟨(R u90 Z1532 90),Z5441,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2658,Z6731,Z2658,Z2658⟩,⟨Z3617,(R (R (R Z7685 u54 54) u116 116) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3911 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z939 u20 20),(R Z4979 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5726,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z3068,Z6988,Z3068,Z3068⟩⟩,⟨⟨(R u38 Z251 38),Z4318,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5100,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2218,Z5868,Z2218,Z2218⟩,⟨(R u63 Z3237 63),(R (R Z7165 u54 54) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4640,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1413,(R Z5346 u86 86),Z1413,Z1413⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6346,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3460,(R (R Z7393 u54 54) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z708,Z4827,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5488 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2811 63),(R (R Z6816 u54 54) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3699,(R (R (R Z7730 u54 54) u116 116) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R Z5007 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5752,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3116,Z7026,Z3116,Z3116⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4366,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1315 90),Z5137,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2258,(R Z6018 u116 116),Z2258,Z2258⟩,⟨Z3264,(R (R Z7236 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),Z4692,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,(R Z5367 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R (R Z6527 u54 54) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R (R Z7484 u54 54) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4861 u36 36) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5610 u36 36) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u40 Z2865 40),Z6862,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3738,Z7759,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4127 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R Z5035 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,(R Z5780 u36 36),Z2122,Z2122⟩,⟨(R u127 Z3153 127),Z7052,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4490,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1332 90),(R Z5165 u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2327,Z6087,Z2327,Z2327⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7282,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z618,(R (R Z4744 u76 76) u106 106),Z618,Z618⟩,⟨Z1499,(R Z5395 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R Z6690 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,Z7642,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,Z5650,Z1797,Z1797⟩,⟨(R u113 Z2953 113),(R (R Z6899 u54 54) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3827,(R (R Z7796 u54 54) u118 118),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R (R Z7844 u54 54) u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4944 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u63 Z3025 63),Z6941,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4274 u36 36) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),(R (R Z5081 u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2152,(R Z5842 u106 106),Z2152,Z2152⟩,⟨Z3219,Z7136,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4564 u36 36) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5192,Z1382,Z1382⟩,⟨(R u38 Z2368 38),Z6202,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3418,Z7357,Z3418,Z3418⟩⟩,⟨⟨Z691,(R Z4788 u86 86),Z691,Z691⟩,⟨(R u90 Z1539 90),(R Z5454 u36 36),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6746 u54 54) u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3632,(R (R Z7695 u54 54) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R Z4986 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5731,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z3080,Z6996,Z3080,Z3080⟩⟩,⟨⟨(R u38 Z262 38),Z4326,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1247,(R Z5120 u106 106),Z1247,Z1247⟩,⟨Z2225,Z5911,Z2225,Z2225⟩,⟨(R u63 Z3242 63),Z7169,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4656 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5352 u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),(R (R Z6442 u54 54) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3465,(R (R Z7421 u54 54) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z712,Z4838,Z712,Z712⟩,⟨Z1629,Z5506,Z1629,Z1629⟩,⟨(R u63 Z2826 63),(R (R Z6827 u54 54) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3716,(R (R Z7739 u54 54) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4048,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,(R (R Z5013 u36 36) u76 76),Z1025,Z1025⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5765 u36 36),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R Z3121 u116 116),Z7030,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z4440,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1319 90),Z5142,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u112 Z2273 112),Z6030,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3269 63),(R (R Z7246 u54 54) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z577,Z4724,Z577,Z577⟩,⟨Z1471,(R Z5372 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z6566,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3530,(R (R Z7576 u54 54) u118 118),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z732 15),(R Z4867 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),(R Z5615 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2912,(R (R Z6876 u54 54) u118 118),Z2912,Z2912⟩,⟨Z3763,(R Z7763 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z152,Z4146,Z152,Z152⟩,⟨Z1084,(R (R Z5041 u76 76) u106 106),Z1084,Z1084⟩,⟨(R Z2134 u106 106),(R Z5787 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z7066 u54 54) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z390,Z4506,Z390,Z390⟩,⟨(R u90 Z1336 90),Z5170,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2338,Z6098,Z2338,Z2338⟩,⟨Z3320,(R (R Z7288 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),(R Z4749 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5400 u86 86) u106 106),Z1504,Z1504⟩,⟨Z2594,(R (R (R Z6702 u54 54) u116 116) u118 118),Z2594,Z2594⟩,⟨Z3586,(R Z7649 u116 116),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4905 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z5657,Z1809,Z1809⟩,⟨Z2961,Z6904,Z2961,Z2961⟩,⟨Z3832,Z7807,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R (R Z7848 u54 54) u118 118),(R u65 Z27 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4949 u76 76) u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1911,(R Z5709 u36 36),Z1911,Z1911⟩,⟨(R u127 Z3049 127),(R (R Z6969 u54 54) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4283 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R Z5086 u86 86),Z1181,Z1181⟩,⟨Z2156,(R Z5851 u106 106),Z2156,Z2156⟩,⟨Z3226,Z7151,Z3226,Z3226⟩⟩,⟨⟨Z455,(R Z4578 u36 36),Z455,Z455⟩,⟨Z1389,(R Z5322 u86 86),Z1389,Z1389⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6227 u54 54) u118 118),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3437,Z7365,Z3437,Z3437⟩⟩,⟨⟨Z695,(R Z4793 u86 86),Z695,Z695⟩,⟨Z1553,(R Z5465 u36 36),Z1553,Z1553⟩,⟨(R u113 Z2738 113),Z6754,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7709 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R (R Z4992 u36 36) u76 76),Z961,Z961⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z5737 u106 106),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨Z3091,Z7000,Z3091,Z3091⟩⟩,⟨⟨Z268,Z4340,Z268,Z268⟩,⟨(R u90 Z1262 90),Z5126,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2237 u111 111),Z5958,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3250 127),Z7177,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4664 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1425 84),(R Z5357 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2522 49),Z6470,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3491,(R (R Z7432 u54 54) u118 118),Z3491,Z3491⟩⟩,⟨⟨Z717,Z4848,Z717,Z717⟩,⟨(R u88 Z1646 88),Z5596,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z2841 127),Z6842,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3724,Z7744,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4074 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,(R (R Z5018 u36 36) u76 76),Z1048,Z1048⟩,⟨Z2083,(R (R Z5769 u36 36) u106 106),Z2083,Z2083⟩,⟨(R u63 Z3125 63),(R (R Z7036 u54 54) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4466,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1323 90),Z5147,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6054,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3292 127),(R (R Z7255 u54 54) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z582,(R Z4733 u76 76),Z582,Z582⟩,⟨Z1481,(R (R Z5377 u36 36) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2540 113),(R (R Z6595 u54 54) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3538,(R (R (R Z7630 u54 54) u116 116) u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z741 15),(R Z4883 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),(R Z5635 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2921 49),(R (R (R Z6881 u54 54) u116 116) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3774,(R Z7767 u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4152 u36 36),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5046 u76 76),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2140,(R Z5820 u106 106),Z2140,Z2140⟩,⟨Z3177,(R (R Z7105 u54 54) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z401 u104 104),(R Z4514 u36 36),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1340 90),(R Z5175 u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2345 u111 111),Z6130,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3327,Z7296,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),Z4756,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,(R Z5406 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2610 49),(R (R Z6711 u54 54) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R (R Z7665 u54 54) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4911 u36 36) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1814,(R (R Z5665 u36 36) u106 106),Z1814,Z1814⟩,⟨Z2977,Z6912,Z2977,Z2977⟩,⟨Z3848,Z7814,Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33211 ok33211)
