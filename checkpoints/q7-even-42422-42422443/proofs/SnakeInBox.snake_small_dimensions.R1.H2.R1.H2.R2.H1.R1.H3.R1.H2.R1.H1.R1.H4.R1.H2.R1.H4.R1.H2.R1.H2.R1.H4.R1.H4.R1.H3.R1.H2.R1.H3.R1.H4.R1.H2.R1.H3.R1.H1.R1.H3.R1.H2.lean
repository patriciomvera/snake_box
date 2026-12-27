import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s22048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877535526600768) (lf 57349) (lf 57349)) (node (lf 1908903) (lf 1135007169977581622) (lf 1908903) (lf 1908903)) (node (lf 135254360244374) (lf 891789696731381772) (lf 135254360244374) (lf 135254360244374)) (lf 9445872513899808129212)) (node (node (lf 2885787659) (lf 5637570576) (lf 2885787659) (lf 2885787659)) (node (lf 33538661720085) (lf 1135026961187029076) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925349) (lf 9002857866071852417044) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 83572884127876) (lf 9150422813661565763608) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565801365660) (lf 129749620613176) (lf 105565801365660) (lf 105565801365660)) (node (lf 16846250187) (lf 9002812839971183280166) (lf 16846250187) (lf 16846250187)) (lf 3342681)) (node (node (lf 88521223348365) (lf 819750793317351470) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519691862294538) (lf 846751500763332616) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986667575) (lf 7305793462074738245692) (lf 7986667575) (lf 7986667575)) (lf 878301993096364056))) (node (node (node (lf 1204363) (lf 13086916686) (lf 1204363) (lf 1204363)) (node (lf 4093992973) (lf 105558754000960) (lf 4093992973) (lf 4093992973)) (node (lf 1549304248285069336) (lf 8560181039900245147660) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 2105535)) (node (node (lf 10537246859) (lf 5235081232) (lf 10537246859) (lf 10537246859)) (node (lf 66524279136309) (lf 1098953083654496264) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258181) (lf 765703198936973348) (lf 7047258181) (lf 7047258181)) (lf 3506479)) (node (node (lf 1253401) (lf 83568521494552) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 1044943972181205062) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449731119) (lf 8117414162626811232298) (lf 7449731119) (lf 7449731119)) (lf 3211625)) (node (node (lf 270351) (lf 1135002771931168814) (lf 270351) (lf 270351)) (node (lf 14832672909) (lf 8707745983091911983112) (lf 14832672909) (lf 14832672909)) (node (lf 8658034793) (lf 8707755023276515573828) (lf 8658034793) (lf 8658034793)) (lf 107212853280796))) (node (node (node (lf 10000343173) (lf 1135024766928781398) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 9298276011418640646208) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 1098959680723779604) (lf 51133398294557) (lf 51133398294557)) (lf 17249050817)) (node (node (lf 1224996691971784712) (lf 1135043453861691408) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001394393259) (lf 81370236092436) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274567) (lf 1044932977064558628) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 1946378259) (lf 837755296490618908) (lf 1946378259) (lf 1946378259)) (node (lf 11953940565910847266882) (lf 630578718380752904) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577896691) (lf 8560136024794692288562) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 2214830105) (lf 105557948629044) (lf 2214830105) (lf 2214830105)) (node (lf 1089988771729391762) (lf 9002677717688710758412) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8255135803) (lf 963865988708352046))) (node (node (node (lf 11208351879) (lf 981868287690473488) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286643) (lf 1135026961187029064) (lf 33538930286643) (lf 33538930286643)) (node (lf 16980353181) (lf 9002812830075578630164) (lf 16980353181) (lf 16980353181)) (lf 3408145)) (node (node (lf 29139004465171) (lf 864774695634239512) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107771) (lf 127550328922148) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642313) (lf 1098981670956531748) (lf 66528037642313) (lf 66528037642313)) (lf 3227975)) (node (node (lf 51129237069845) (lf 864776895999770652) (lf 51129237069845) (lf 51129237069845)) (node (lf 1035945575395639430) (lf 891787497707962376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 112434528969722038816768052) (lf 1098981670956531768) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13086654480)) (node (node (lf 1368227) (lf 7516880948) (lf 1368227) (lf 1368227)) (node (lf 7852433477) (lf 6567806579146423091212) (lf 7852433477) (lf 7852433477)) (lf 114852675792886373586534460) (lf 107214598209590)))) (node (node (node (node (lf 90119) (lf 1116998271643877440) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1116992771199991862) (lf 1400875) (lf 1400875)) (node (lf 5839167513) (lf 1044912086343680012) (lf 5839167513) (lf 5839167513)) (lf 1056887)) (node (node (lf 9597722763) (lf 136347495333904) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 9298276025712291807322) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 8560172037099036901396) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 3691192343) (lf 864774696976515096) (lf 3691192343) (lf 3691192343)) (node (lf 138551150198940) (lf 945859282216828988) (lf 138551150198940) (lf 138551150198940)) (node (lf 1941613) (lf 801734195918815274) (lf 1941613) (lf 1941613)) (lf 3539291)) (node (node (lf 121508719763613) (lf 1135002771930906670) (lf 121508719763613) (lf 121508719763613)) (node (lf 1053962173196812426) (lf 1044909887320424456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130743) (lf 8707746011679214305340) (lf 16712130743) (lf 16712130743)) (lf 107212584845336))) (node (node (node (lf 7158066364012550996100) (lf 136352529055822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315365925) (lf 1116998268757803072) (lf 7315365925) (lf 7315365925)) (node (lf 104576584825608357357961242) (lf 8707854071681992327180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023615)) (node (node (lf 1140973575) (lf 138546787188752) (lf 1140973575) (lf 1140973575)) (node (lf 35737953542169) (lf 765688908842614796) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693605) (lf 93462246801444) (lf 7315693605) (lf 7315693605)) (lf 3408183)) (node (node (lf 3825410069) (lf 963853888913047576) (lf 3825410069) (lf 3825410069)) (node (lf 12953559201) (lf 1062960569982378058) (lf 12953559201) (lf 12953559201)) (node (lf 62129856946281) (lf 8560172049193664806954) (lf 62129856946281) (lf 62129856946281)) (lf 3375473)) (node (node (lf 188431) (lf 9298276001523035996206) (lf 188431) (lf 188431)) (node (lf 12322920488879339945998) (lf 8707754990291166740488) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141303956283625) (lf 8560280149878373056580) (lf 141303956283625) (lf 141303956283625)) (lf 963877533110681628))) (node (node (node (lf 13221666949) (lf 136350381572208) (lf 13221666949) (lf 13221666949)) (node (lf 1573038) (lf 7516831816) (lf 1573038) (lf 1573038)) (node (lf 1567303803656110108) (lf 6567806583544469602324) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3162371)) (node (node (lf 5570207763) (lf 702645109585575960) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 882786897200971796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 107756703383588) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 6107389979) (lf 85767544537116) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 8707493781512778776584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577880275) (lf 9002893911361545863218) (lf 16577880275) (lf 16577880275)) (lf 3506557)) (node (node (lf 4362346521) (lf 1116998268757737524) (lf 4362346521) (lf 4362346521)) (node (lf 5704933445) (lf 76969572335628) (lf 5704933445) (lf 5704933445)) (lf 16980598971) (lf 1116999921649516590))) (node (node (node (lf 13356032135) (lf 85765396856848) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834789) (lf 117653516222542) (lf 33538661834789) (lf 33538661834789)) (node (lf 2105565) (lf 909808493555810324) (lf 2105565) (lf 2105565)) (lf 3178773)) (node (node (lf 46732801187861) (lf 83570400329752) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311925) (lf 909818390569893926) (lf 68723839311925) (lf 68723839311925)) (node (lf 16712016103) (lf 1062957271447273508) (lf 16712016103) (lf 16712016103)) (lf 3162443)) (node (node (lf 51131384569877) (lf 85767544700956) (lf 51131384569877) (lf 51131384569877)) (node (lf 40136939708425) (lf 8707610875103090622472) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104933028069) (lf 1044942872669356088) (lf 139104933028069) (lf 139104933028069)) (lf 10939334672)) (node (node (lf 1368103) (lf 136347495825460) (lf 1368103) (lf 1368103)) (node (lf 51132995510293) (lf 7305676342096147333132) (lf 51132995510293) (lf 51132995510293)) (lf 139105067180221) (lf 102265520717882)))) (node (node (node (node (lf 1106053) (lf 10939383880) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 9298023806540972556346) (lf 129205167055019) (lf 129205167055019)) (node (lf 8120868937) (lf 8560136003903971360780) (lf 8120868937) (lf 8120868937)) (lf 1007727)) (node (node (lf 11476787339) (lf 100061195714576) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 74773166325768) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990891) (lf 9002902902068126203924) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 12282175639) (lf 9298023787849274884120) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 909834883244310596) (lf 516151) (lf 516151)) (node (lf 8389533805) (lf 882798990016839722) (lf 8389533805) (lf 8389533805)) (lf 3318163)) (node (node (lf 121508719730829) (lf 963865983540854830) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663117) (lf 7305757404690416893960) (lf 1663117) (lf 1663117)) (node (lf 16577781943) (lf 8707809062073997606972) (lf 16577781943) (lf 16577781943)) (lf 89620399128600))) (node (node (node (lf 4630585349) (lf 13087146068) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1116998268757852224) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 765693303332306964) (lf 121510733439131) (lf 121510733439131)) (lf 8658067577)) (node (node (lf 11745222795) (lf 117653516222480) (lf 11745222795) (lf 11745222795)) (node (lf 11511308765289750364184) (lf 882782499154460684) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15906709733) (lf 990885382684229668) (lf 15906709733) (lf 15906709733)) (lf 3211577)) (node (node (lf 88520954912905) (lf 9150548914451132366872) (lf 88520954912905) (lf 88520954912905)) (node (lf 581699) (lf 1062964968028889170) (lf 581699) (lf 581699)) (node (lf 1657395039200723048) (lf 8707854088174666743850) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506545)) (node (node (lf 1319063) (lf 100061195714612) (lf 1319063) (lf 1319063)) (node (lf 63227757748243) (lf 9003056017858387312648) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905708437736) (lf 9003074065242245660740) (lf 136905708437736) (lf 136905708437736)) (lf 1134996726765027356))) (node (node (node (lf 2617319431) (lf 83566373568528) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 119852807913544) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810651) (lf 9002776801278559600660) (lf 1810651) (lf 1810651)) (lf 3293443)) (node (node (lf 12013707411) (lf 9297861658262689251352) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026805) (lf 990873288258060308) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911047) (lf 120952453529636) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 14698127515) (lf 1134992876326256668) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 6936642379230459625480) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16309182643) (lf 9003001997752602951730) (lf 16309182643) (lf 16309182643)) (lf 3408255)) (node (node (lf 1319069) (lf 7516782644) (lf 1319069) (lf 1319069)) (node (lf 64327672045651) (lf 990868890009763852) (lf 64327672045651) (lf 64327672045651)) (lf 16846119099) (lf 10939334708))) (node (node (node (lf 40133852274697) (lf 95661001654288) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 138546787287118) (lf 64324987412517) (lf 64324987412517)) (node (lf 843877) (lf 1062930883168108564) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 83418980840614172431630340) (lf 819738699897421848) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074909) (lf 909820589593149482) (lf 4094074909) (lf 4094074909)) (node (lf 7315742795) (lf 1098987168514752548) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 85837127663781805736280076) (lf 85767544750108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028805) (lf 7305676339897124077576) (lf 7047028805) (lf 7047028805)) (node (lf 136355885498596) (lf 1062958370958917688) (lf 136355885498596) (lf 136355885498596)) (lf 117660831105040)) (node (node (lf 10847144912192639614982) (lf 864791189248278582) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5839151175) (lf 9002776796880513089548) (lf 5839151175) (lf 5839151175)) (lf 141304224653501) (lf 1116994973108994106)))) (node (node (node (node (lf 1597573) (lf 10939662408) (lf 1597573) (lf 1597573)) (node (lf 1053944578863022218) (lf 963872580610670650) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1549304248285167688) (lf 7748515293456293724172) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 115457138689183988937637950)) (node (node (lf 1155085) (lf 105557948629008) (lf 1155085) (lf 1155085)) (node (lf 1107989974220062870) (lf 909801897895477256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990819) (lf 9003001981259928535060) (lf 1990819) (lf 1990819)) (lf 3506477)) (node (node (lf 12282159239) (lf 981868287690866712) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 1062957271447494724) (lf 1564855) (lf 1564855)) (node (lf 138554371817700) (lf 1044928579018096682) (lf 138554371817700) (lf 138554371817700)) (lf 3228003)) (node (node (lf 8117414157133615939724) (lf 95663149400110) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613965) (lf 9002857859474782650376) (lf 1613965) (lf 1613965)) (node (lf 8121147497) (lf 9003056046445689634876) (lf 8121147497) (lf 8121147497)) (lf 837759151358033948))) (node (node (node (lf 2483200005) (lf 981902379597906006) (lf 2483200005) (lf 2483200005)) (node (lf 11745452175) (lf 1116998268757901376) (lf 11745452175) (lf 11745452175)) (node (lf 1126020867820175514) (lf 882786895388770324) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8658034753)) (node (node (lf 10035172900632860393480) (lf 138546787287056) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 990868890211549196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676933) (lf 97860293378084) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 84122707067016) (lf 9298275989428408090648) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 1099008059235991647) (lf 1630403) (lf 1630403)) (node (lf 7852679251) (lf 882803388063350834) (lf 7852679251) (lf 7852679251)) (lf 3342709)) (node (node (lf 1564827) (lf 1135007169977434164) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222074355730) (lf 666609714423037964) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615731) (lf 9003002015344788996178) (lf 8389615731) (lf 8389615731)) (lf 864786796906020910))) (node (node (node (lf 9597689991) (lf 83567715745808) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 117655261069384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832853149) (lf 7305712375291212873748) (lf 14832853149) (lf 14832853149)) (lf 3211529)) (node (node (lf 12013756563) (lf 783709903683698712) (lf 12013756563) (lf 12013756563)) (node (lf 4094124085) (lf 108858027065380) (lf 4094124085) (lf 4094124085)) (node (lf 15503777959) (lf 882808885621522468) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 14698111115) (lf 837755297430192156) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 765686706262540296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528305913909) (lf 882808885621522488) (lf 66528305913909) (lf 66528305913909)) (lf 10939662403)) (node (node (lf 303139) (lf 117653516173364) (lf 303139) (lf 303139)) (node (lf 64327135158293) (lf 6272640659568023879692) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658419772) (lf 138549404860468))) (node (node (node (lf 9740205143287027277828) (lf 102258474123280) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64325524332597) (lf 136347495825486) (lf 64325524332597) (lf 64325524332597)) (node (lf 942187) (lf 7453331363877431509012) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 86321931657349) (lf 9150404799263056248856) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115557187741) (lf 1098983324385181746) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906726091) (lf 1099005860212703268) (lf 15906726091) (lf 15906726091)) (lf 3277139)) (node (node (lf 103914386186389) (lf 1134992876326518812) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 7231925392399170682888) (lf 1663051) (lf 1663051)) (node (lf 8121147507) (lf 1098993765584617528) (lf 8121147507) (lf 8121147507)) (lf 136352529055760)) (node (node (lf 12282290311) (lf 9298023804341949300790) (lf 12282290311) (lf 12282290311)) (node (lf 135804116066455) (lf 8707664920497642422284) (lf 135804116066455) (lf 135804116066455)) (lf 139104127525053) (lf 105564055650368))))) (node (node (node (node (node (lf 90117) (lf 981890282822516800) (lf 90117) (lf 90117)) (node (lf 15637733513) (lf 1116992771199713334) (lf 15637733513) (lf 15637733513)) (node (lf 1108003719927611542) (lf 909804095509299212) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9335178535360133824700)) (node (node (lf 5033271307) (lf 117653515960336) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299813) (lf 136347495825492) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990885) (lf 7305793440084505690132) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 85771907383428) (lf 9297996766251510611992) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551351550138) (lf 134148203995192) (lf 138551351550138) (lf 138551351550138)) (node (lf 16846250155) (lf 846767993437749286) (lf 16846250155) (lf 16846250155)) (lf 3391835)) (node (node (lf 103914654638229) (lf 95662343880750) (lf 103914654638229) (lf 103914654638229)) (node (lf 99740291233317385788735498) (lf 882780298319167496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130803) (lf 7748515319844572790844) (lf 16712130803) (lf 16712130803)) (lf 837759151089598488))) (node (node (node (lf 1335435) (lf 117660831105102) (lf 1335435) (lf 1335435)) (node (lf 7315365931) (lf 963875879145504832) (lf 7315365931) (lf 7315365931)) (node (lf 1549304248150851608) (lf 8707754992490189996044) (lf 1549304248150851608) (lf 1549304248150851608)) (lf 2056439)) (node (node (lf 10537246853) (lf 5637734416) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558553) (lf 666609717040283660) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258149) (lf 91263223513124) (lf 7047258149) (lf 7047258149)) (lf 3522863)) (node (node (lf 1677910025) (lf 981868287690915864) (lf 1677910025) (lf 1677910025)) (node (lf 96718788228421268288241696) (lf 1062958370959122502) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943791) (lf 8560136020396645777450) (lf 16040943791) (lf 16040943791)) (lf 3309929)) (node (node (lf 778273) (lf 9150548926545760272430) (lf 778273) (lf 778273)) (node (lf 15906414733) (lf 9002893888271801679880) (lf 15906414733) (lf 15906414733)) (node (lf 8121032761) (lf 8117513256112264724548) (lf 8121032761) (lf 8121032761)) (lf 89620667285532))) (node (node (node (lf 13221568645) (lf 119857707090010) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 5637783624) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 747678905762365460) (lf 68725718605853) (lf 68725718605853)) (lf 2105593)) (node (node (lf 1224996691971768328) (lf 702645108243398680) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 102816351084699) (lf 747678908379611156) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 1062947375842476068) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 3959660571) (lf 864776894657495068) (lf 3959660571) (lf 3959660571)) (node (lf 11953868501719538221060) (lf 6936606350433440595976) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846332147) (lf 9002857882564526833714) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 2214830097) (lf 105558351282228) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970752647314) (lf 747674506507878412) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980599027) (lf 981880387217866798))) (node (node (node (lf 13355835527) (lf 83570400100368) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579237) (lf 136347495825480) (lf 31339638579237) (lf 31339638579237)) (node (lf 778331) (lf 846758097833099284) (lf 778331) (lf 778331)) (lf 3457297)) (node (node (lf 29139004497941) (lf 83567715975192) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860061) (lf 129749620613156) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040712) (lf 891820483057057828) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260743)) (node (node (lf 51129505521685) (lf 9150449837458353291292) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035945575395639430) (lf 1044909887320260616) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 112434676543674628493180980) (lf 891820483057057848) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 102265520603152)) (node (node (lf 1400995) (lf 138546787287092) (lf 1400995) (lf 1400995)) (node (lf 5704818709) (lf 765688906225369100) (lf 5704818709) (lf 5704818709)) (lf 139105067245805) (lf 100066497790006)))) (node (node (node (node (lf 155655) (lf 1116999922857476160) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 9298276005921082507318) (lf 3959808043) (lf 3959808043)) (node (lf 8120885321) (lf 1062926485121597452) (lf 8120885321) (lf 8120885321)) (lf 1056879)) (node (node (lf 10403029131) (lf 138546787024912) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 1135043453861691504) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 8707745989688981749780) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 5838921751) (lf 8043645190834743672856) (lf 5838921751) (lf 5838921751)) (node (lf 138551351550108) (lf 990895278490615868) (lf 138551351550108) (lf 138551351550108)) (node (lf 68727060930667) (lf 8707664936990316838954) (lf 68727060930667) (lf 68727060930667)) (lf 3178845)) (node (node (lf 103914386137229) (lf 9150404811357684154414) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663173) (lf 1062924286098341896) (lf 1663173) (lf 1663173)) (node (lf 16577880279) (lf 8560181066288524214332) (lf 16577880279) (lf 16577880279)) (lf 107212584943640))) (node (node (node (lf 872488965) (lf 117660831105108) (lf 872488965) (lf 872488965)) (node (lf 7315169293) (lf 1135012667535720512) (lf 7315169293) (lf 7315169293)) (node (lf 104576584825608357357895706) (lf 8707908114877520871436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1958079)) (node (node (lf 3154255887) (lf 5637783568) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023605) (lf 76970042261516) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 846770192460890148) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 3825410057) (lf 83570400591896) (lf 3825410057) (lf 3825410057)) (node (lf 17248559293) (lf 1098989367538212938) (lf 17248559293) (lf 17248559293)) (node (lf 70926084186217) (lf 8707746001783609655338) (lf 70926084186217) (lf 70926084186217)) (lf 3408241)) (node (node (lf 778255) (lf 864791188308672564) (lf 778255) (lf 778255)) (node (lf 12322920488879339913230) (lf 8560280116893024223240) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1153058410315284712) (lf 9003002007648207601732) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 981874339434151964))) (node (node (node (lf 1105927) (lf 138549404860528) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 136347495546952) (lf 1466419) (lf 1466419)) (node (lf 12839492372788973043740) (lf 765693304271880212) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3187075)) (node (node (lf 5570453523) (lf 702645110390882328) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 891794096455729172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040927463) (lf 108856349229092) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 10537361555) (lf 963856087936040988) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 9002641686692668473352) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577880243) (lf 8707755013380910923826) (lf 16577880243) (lf 16577880243)) (lf 3539325)) (node (node (lf 4362346513) (lf 1135012667535654964) (lf 4362346513) (lf 4362346513)) (node (lf 7852433491) (lf 846753699786424332) (lf 7852433491) (lf 7852433491)) (lf 16846315707) (lf 1135002774548742190))) (node (node (node (lf 7305658333200028598407) (lf 864776894657298448) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661834773) (lf 119852807913550) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810593) (lf 945837291111645204) (lf 1810593) (lf 1810593)) (lf 3277077)) (node (node (lf 83417800140907063963435012) (lf 1116976278525083672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362575901) (lf 1044926379995160614) (lf 4362575901) (lf 4362575901)) (node (lf 16712016101) (lf 1098986069003108388) (lf 16712016101) (lf 16712016101)) (lf 3195211)) (node (node (lf 51131384569869) (lf 85769423749148) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028807) (lf 765686707202113544) (lf 7047028807) (lf 7047028807)) (node (lf 1135043461982863588) (lf 1062957271447273528) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13086818320)) (node (node (lf 10846928735012479320070) (lf 138546787516468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 64327672045589) (lf 8117333081340843999244) (lf 64327672045589) (lf 64327672045589)) (lf 141304224719085) (lf 102265520767034)))) (node (node (node (node (lf 1138821) (lf 13086867528) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 102260219117626) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5704851481) (lf 8707709956493916209164) (lf 5704851481) (lf 5704851481)) (lf 1007711)) (node (node (lf 11476885643) (lf 1116992771199516688) (lf 11476885643) (lf 11476885643)) (node (lf 855784546461073558) (lf 74773166489608) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925315) (lf 8117513229723985657876) (lf 1925315) (lf 1925315)) (lf 3309863)) (node (node (lf 14429659287) (lf 83568118792216) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 945863680263340100) (lf 516143) (lf 516143)) (node (lf 13429788193594314408036) (lf 909820588183715882) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 95665028399150) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906463885) (lf 8117414143935113560072) (lf 15906463885) (lf 15906463885)) (node (lf 16577650871) (lf 8560280145480326545468) (lf 16577650871) (lf 16577650871)) (lf 1116999920173121560))) (node (node (node (lf 1409392645) (lf 136352529055828) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 963875879145603136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1126020867820241098) (lf 801722100888141844) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8658067569)) (node (node (lf 11745222791) (lf 119852807913488) (lf 11745222791) (lf 11745222791)) (node (lf 11511308769138242404376) (lf 891789698409218060) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16443580645) (lf 1044928579017981988) (lf 16443580645) (lf 16443580645)) (lf 3277113)) (node (node (lf 720660063086346376) (lf 981868289167409176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 614467) (lf 1062970465587028060) (lf 614467) (lf 614467)) (node (lf 1657395039200706664) (lf 8707908131370195288106) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539313)) (node (node (lf 1319055) (lf 963870381587218484) (lf 1319055) (lf 1319055)) (node (lf 102158438020456222141603906) (lf 9003074032256896827400) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140754200477928) (lf 8560280150977884684358) (lf 140754200477928) (lf 140754200477928)) (lf 95668450787374))) (node (node (node (lf 4764803079) (lf 819738698689216528) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 7516880968) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980353243) (lf 801722101290909716) (lf 16980353243) (lf 16980353243)) (lf 3326211)) (node (node (lf 14161191059) (lf 783709901536215064) (lf 14161191059) (lf 14161191059)) (node (lf 4362575931) (lf 1044916484390510612) (lf 4362575931) (lf 4362575931)) (node (lf 16040911015) (lf 127550328602660) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 12550627475) (lf 7084369465202851627036) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 7231790284410349322248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007157) (lf 8707908135768241799218) (lf 2007157) (lf 2007157)) (lf 3473791)) (node (node (lf 12953329817) (lf 136347495497780) (lf 12953329817) (lf 12953329817)) (node (lf 51132995624981) (lf 1044912086343516172) (lf 51132995624981) (lf 51132995624981)) (lf 9298289549712696230074) (lf 4832387124))) (node (node (node (lf 9740205138888510980100) (lf 95663149137936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987412501) (lf 981902372551442510) (lf 64324987412501) (lf 64324987412501)) (node (lf 876645) (lf 1098959680723943444) (lf 876645) (lf 876645)) (lf 3391773)) (node (node (lf 83418980840616371454885892) (lf 819738700300075032) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8389107765) (lf 990885382885965866) (lf 8389107765) (lf 8389107765)) (node (lf 7181262891) (lf 1098993765584617508) (lf 7181262891) (lf 7181262891)) (lf 3490127)) (node (node (lf 85837127663780156267462668) (lf 963856087936253980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4899512329) (lf 8560054936911655288840) (lf 4899512329) (lf 4899512329)) (node (lf 138554908754148) (lf 1062960569982206008) (lf 138554908754148) (lf 138554908754148)) (lf 119857706909712)) (node (node (lf 12282355879) (lf 864791189650931766) (lf 12282355879) (lf 12282355879)) (node (lf 7986667603) (lf 801717703244398604) (lf 7986667603) (lf 7986667603)) (lf 139104664527069) (lf 1135009371618508858)))) (node (node (node (node (lf 1138823) (lf 13087146056) (lf 1138823) (lf 1138823)) (node (lf 4093992997) (lf 1116994970223247418) (lf 4093992997) (lf 4093992997)) (node (lf 1549285556453179416) (lf 8560172032700990390284) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 2105595)) (node (node (lf 15944059559947) (lf 105558753935376) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653868811560468630) (lf 945830694914506760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 8707908119275567382548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 14429642887) (lf 83570400493592) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 1098986069003329604) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 1062942977796014122) (lf 1957999) (lf 1957999)) (lf 3260771)) (node (node (lf 8117414155484147122316) (lf 963865983540953134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1941725) (lf 7305793433487435923464) (lf 1941725) (lf 1941725)) (node (lf 8121131113) (lf 9003074060844199149628) (lf 8121131113) (lf 8121131113)) (lf 864780749122306076))) (node (node (node (lf 4630683653) (lf 117658683834454) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 1135012667535818816) (lf 16040452267) (lf 16040452267)) (node (lf 1126020317460381850) (lf 891794094777729044) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8657969217)) (node (node (lf 10035172900632860393480) (lf 117655261069328) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399648939) (lf 1044912086343999500) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 846774590507466788) (lf 16443547845) (lf 16443547845)) (lf 3440955)) (node (node (lf 87971199107208) (lf 783712102706954268) (lf 87971199107208) (lf 87971199107208)) (node (lf 1663171) (lf 5460866824533992112136) (lf 1663171) (lf 1663171)) (node (lf 7852679219) (lf 1044932977064607794) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 1237135) (lf 864793387331960884) (lf 1237135) (lf 1237135)) (node (lf 133605361377491) (lf 6936642381429482881036) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615723) (lf 9003074072938827055186) (lf 8389615723) (lf 8389615723)) (lf 95668450951214))) (node (node (node (lf 10134560903) (lf 83568118398992) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 1117010363385823304) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053766813) (lf 7748434233061047418900) (lf 139103053766813) (lf 139103053766813)) (lf 3293449)) (node (node (lf 14161240211) (lf 9150368770466037219352) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504349) (lf 111057050353700) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908841) (lf 990895278289027108) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 14698373275) (lf 9150422815860589019164) (lf 14698373275) (lf 14698373275)) (node (lf 126458200121538) (lf 74770549080072) (lf 126458200121538) (lf 126458200121538)) (node (lf 68727329169461) (lf 891816085010481208) (lf 68727329169461) (lf 68727329169461)) (lf 89620666875920)) (node (node (lf 319523) (lf 119852807864372) (lf 319523) (lf 319523)) (node (lf 6241820741) (lf 747674507715854348) (lf 6241820741) (lf 6241820741)) (lf 114852675792889672658288700) (lf 138551552344116))) (node (node (node (lf 10268778631) (lf 105557411659792) (lf 10268778631) (lf 10268778631)) (node (lf 31339638464533) (lf 1135043453861691470) (lf 31339638464533) (lf 31339638464533)) (node (lf 942115) (lf 7748479269057321205780) (lf 942115) (lf 942115)) (lf 3359007)) (node (node (lf 702645114753925252) (lf 9297978751853001097240) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 139101174472891) (lf 107758515421240) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906726059) (lf 1099008059235991588) (lf 15906726059) (lf 15906726059)) (lf 3178841)) (node (node (lf 121506572230805) (lf 1116978477548830748) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519692063694914) (lf 7305712368694143107080) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121147479) (lf 1062970465587003448) (lf 8121147479) (lf 8121147479)) (lf 138549404860432)) (node (node (lf 15503646887) (lf 100060793208886) (lf 15503646887) (lf 15503646887)) (node (lf 135254360342726) (lf 9002812825677532119052) (lf 135254360342726) (lf 135254360342726)) (lf 9445872513900345131228) (lf 107215269249088))))) (node (node (node (node (node (lf 155653) (lf 105564055928896) (lf 155653) (lf 155653)) (node (lf 1908873) (lf 100063075008566) (lf 1908873) (lf 1908873)) (node (lf 5839167561) (lf 945832893065134092) (lf 5839167561) (lf 5839167561)) (lf 9445872510601273245884)) (node (node (lf 2885804043) (lf 119852807651344) (lf 2885804043) (lf 2885804043)) (node (lf 64325524299797) (lf 138546787516500) (lf 64325524299797) (lf 64325524299797)) (node (lf 1876163) (lf 7748515297854340235284) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 85772108734596) (lf 864774696171208728) (lf 85772108734596) (lf 85772108734596)) (node (lf 1135012671898730652) (lf 882808887433527356) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15772246187) (lf 8707709970787567370278) (lf 15772246187) (lf 15772246187)) (lf 3440987)) (node (node (lf 121506840682645) (lf 95663149187118) (lf 121506840682645) (lf 121506840682645)) (node (lf 15772377291) (lf 891787497708126216) (lf 15772377291) (lf 15772377291)) (node (lf 16712130791) (lf 8117450201319434911804) (lf 16712130791) (lf 16712130791)) (lf 864780748853870616))) (node (node (node (lf 1335443) (lf 10939662414) (lf 1335443) (lf 1335443)) (node (lf 7315218445) (lf 981890277923422272) (lf 7315218445) (lf 7315218445)) (node (lf 1794139) (lf 9002956940865608237068) (lf 1794139) (lf 1794139)) (lf 2056431)) (node (node (lf 85771370446980) (lf 7516782608) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524816023607) (lf 76972189581324) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 1062940778772611108) (lf 7852630117) (lf 7852630117)) (lf 3326259)) (node (node (lf 31337759285257) (lf 83570400542744) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 990902975072010314) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911023) (lf 8707709972986590625834) (lf 16040911023) (lf 16040911023)) (lf 3244397)) (node (node (lf 221199) (lf 9150566940944269787182) (lf 221199) (lf 221199)) (node (lf 15906611341) (lf 8117459179931387346952) (lf 15906611341) (lf 15906611341)) (node (lf 113643749955258445950943288) (lf 8707809066472044118084) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89620667334684))) (node (node (node (lf 10000375941) (lf 1117012567442522202) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 117653516173384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718556701) (lf 6936723450620822208532) (lf 68725718556701) (lf 68725718556701)) (lf 17249018049)) (node (node (lf 1204243) (lf 6715317487938654404632) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 81368088772628) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449927719) (lf 1098976173398310948) (lf 7449927719) (lf 7449927719)) (lf 3408193)) (node (node (lf 6107144219) (lf 85766739230748) (lf 6107144219) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 7231754255613330292744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443662547) (lf 7305793456577180106802) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 4362346525) (lf 105558753935412) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 765688905285795852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599019) (lf 95668451278894))) (node (node (node (lf 11208417415) (lf 1116976278524854288) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 138546787516488) (lf 31339638579221) (lf 31339638579221)) (node (lf 778327) (lf 882786895388934164) (lf 778327) (lf 778327)) (lf 3490065)) (node (node (lf 46731190542357) (lf 83568118628376) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575925) (lf 134148203995172) (lf 4362575925) (lf 4362575925)) (node (lf 13282196222757368004680) (lf 945863679390810148) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293511)) (node (node (lf 33537050976269) (lf 9298023790048298139676) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899528773) (lf 1062924286098178056) (lf 4899528773) (lf 4899528773)) (node (lf 112434676557187076642734132) (lf 945863679390810168) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 105564055535632)) (node (node (lf 1466531) (lf 117655261069364) (lf 1466531) (lf 1466531)) (node (lf 7852433429) (lf 6936741460621285212172) (lf 7852433429) (lf 7852433429)) (lf 139105067245789) (lf 1116999922186387510)))) (node (node (node (node (lf 155659) (lf 1135012670153392192) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 864793387868880954) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839069209) (lf 1098955282677432332) (lf 5839069209) (lf 5839069209)) (lf 1056863)) (node (node (lf 11476770955) (lf 864791188308672528) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 630578720997998600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 9002893894868871446548) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 10268893331) (lf 864774698855563288) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 1098981670956818492) (lf 532543) (lf 532543)) (node (lf 7584194667) (lf 9002812842170206535722) (lf 7584194667) (lf 7584194667)) (lf 3244381)) (node (node (lf 121506572181645) (lf 864786791604420654) (lf 121506572181645) (lf 121506572181645)) (node (lf 1810635) (lf 1098953083654176776) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 8707755018878469062716) (lf 16577880247) (lf 16577880247)) (lf 963859940656201752))) (node (node (node (lf 1409359877) (lf 119859854393428) (lf 1409359877) (lf 1409359877)) (node (lf 7315365901) (lf 105558754050112) (lf 7315365901) (lf 7315365901)) (node (lf 121510733439179) (lf 9003056020057410568204) (lf 121510733439179) (lf 121510733439179)) (lf 1153058960071049406)) (node (node (lf 5301739535) (lf 117653516173328) (lf 5301739535) (lf 5301739535)) (node (lf 66524279119897) (lf 76972189745164) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564517) (lf 882798990016725028) (lf 7852564517) (lf 7852564517)) (lf 3473719)) (node (node (lf 84626873552489231146975240) (lf 1116976278525345816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1153027620231151776) (lf 990907373118521426) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1657386792662171752) (lf 8560181056392919564330) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3457393)) (node (node (lf 86441664369572614215221262) (lf 100060390408244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 8707854069482969071624) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284712) (lf 8707908145663846449220) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 89620667564060))) (node (node (node (lf 1006706695) (lf 1135043458626453624) (lf 1006706695) (lf 1006706695)) (node (lf 32439284441139) (lf 138546787237960) (lf 32439284441139) (lf 32439284441139)) (node (lf 1567320846287716380) (lf 6936741465019331723284) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3219847)) (node (node (lf 10134659219) (lf 702645112269930520) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 909808494965243924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 111055640920100) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 10537361547) (lf 85769423585308) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 666607514057605128) (lf 1630279) (lf 1630279)) (node (lf 16846315731) (lf 9002902918560800620594) (lf 16846315731) (lf 16846315731)) (lf 3359103)) (node (node (lf 10805813401) (lf 5235081268) (lf 10805813401) (lf 10805813401)) (node (lf 5704933397) (lf 882782497342259212) (lf 5704933397) (lf 5704933397)) (lf 16846250203) (lf 107215269134388))) (node (node (node (lf 1122313) (lf 85766739034128) (lf 1122313) (lf 1122313)) (node (lf 64325524299827) (lf 7516880974) (lf 64325524299827) (lf 64325524299827)) (node (lf 2105505) (lf 990873288056438804) (lf 2105505) (lf 2105505)) (lf 3293461)) (node (node (lf 83418980732527781374738436) (lf 1134990677303001112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8389140541) (lf 882798991828877354) (lf 8389140541) (lf 8389140541)) (node (lf 136355080093924) (lf 1044943972181000228) (lf 136355080093924) (lf 136355080093924)) (lf 3244363)) (node (node (lf 85835946946058649289785356) (lf 1116978477548503068) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4899528713) (lf 6936741458422261956616) (lf 4899528713) (lf 4899528713)) (node (lf 1135043461982863588) (lf 1098986069003108408) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10939383824)) (node (node (lf 10847144912193109418018) (lf 1135043453861691444) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 64327135043605) (lf 8560054939110678544396) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719069) (lf 963872585778118714)))) (node (node (node (node (lf 1204357) (lf 13086916680) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422562) (lf 1116994970222919738) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8120868889) (lf 9002857861673805905932) (lf 8120868889) (lf 8120868889)) (lf 974959)) (node (node (lf 13624500363) (lf 102260219002896) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161190) (lf 882780300131205128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925283) (lf 8707809040083765051412) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 12282159251) (lf 83568521445400) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 990899676537126980) (lf 1581247) (lf 1581247)) (node (lf 16980484331) (lf 945849385739550762) (lf 16980484331) (lf 16980484331)) (lf 3162467)) (node (node (lf 8117288054694580748428) (lf 1116988373153153070) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1810629) (lf 8560136001704948105224) (lf 1810629) (lf 1810629)) (node (lf 9150697582724241866934) (lf 8707854098070271393852) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1134996726496591896))) (node (node (node (lf 2483134469) (lf 138549404860500) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 981890277923520576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990912328639266970) (lf 81367618846740) (lf 990912328639266970) (lf 990912328639266970)) (lf 8658067521)) (node (node (lf 95667109314694) (lf 7516880912) (lf 95667109314694) (lf 95667109314694)) (node (lf 11511308769138242387992) (lf 909804096918732812) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 15638241477) (lf 1062942977795899428) (lf 15638241477) (lf 15638241477)) (lf 3326265)) (node (node (lf 720660063086346376) (lf 1116976278525575192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 680003) (lf 1098999263142862940) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 9003074050948594499626) (lf 1990771) (lf 1990771)) (lf 3277173)) (node (node (lf 1269911) (lf 100063074762804) (lf 1269911) (lf 1269911)) (node (lf 102157552558725185994768402) (lf 666609713080860684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140754200461544) (lf 8707908146763358076998) (lf 140754200461544) (lf 140754200461544)) (lf 819750800632234030))) (node (node (node (lf 2617368583) (lf 837753097467133968) (lf 2617368583) (lf 2617368583)) (node (lf 133603213631667) (lf 136347495596104) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853149) (lf 6936777493816350752788) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 12013723795) (lf 6715398552731947221016) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 1062930883168428052) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 129749620293668) (lf 16577781959) (lf 16577781959)) (lf 3227973)) (node (node (lf 14698111123) (lf 9297978754052024352796) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 8707529810309797806088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727597867093) (lf 9003056040948131495986) (lf 68727597867093) (lf 68727597867093)) (lf 3506559)) (node (node (lf 1319065) (lf 138546787188788) (lf 1319065) (lf 1319065)) (node (lf 64327135158341) (lf 1062926485121433612) (lf 64327135158341) (lf 64327135158341)) (lf 2072701) (lf 13086916660))) (node (node (node (lf 9740205143286557491204) (lf 1116988373152940048) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538930286629) (lf 1135024762163740750) (lf 33538930286629) (lf 33538930286629)) (node (lf 942181) (lf 7231970434992514236436) (lf 942181) (lf 942181)) (lf 3473693)) (node (node (lf 83418980840616371656237060) (lf 819738700702728216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570810909) (lf 1098971775352168490) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040960235) (lf 1062970465587003428) (lf 16040960235) (lf 16040960235)) (lf 3162451)) (node (node (lf 85837127663781805736230924) (lf 85769423847452) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259970569) (lf 8707628889501600137224) (lf 57729259970569) (lf 57729259970569)) (node (lf 138555110105316) (lf 990907372917112888) (lf 138555110105316) (lf 138555110105316)) (lf 10939662352)) (node (node (lf 11745419399) (lf 864791191529979958) (lf 11745419399) (lf 11745419399)) (node (lf 135804116164807) (lf 6936777489418304241676) (lf 135804116164807) (lf 135804116164807)) (lf 139104664527037) (lf 105564055601216)))) (node (node (node (node (lf 1204359) (lf 136352529055816) (lf 1204359) (lf 1204359)) (node (lf 2885984269) (lf 9298276008120105762874) (lf 2885984269) (lf 2885984269)) (node (lf 1549304248285167640) (lf 8707745985290935238668) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 2105591)) (node (node (lf 15944059559941) (lf 963875879145439248) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953558581) (lf 1044909887320743944) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315726437) (lf 9003056024455457079316) (lf 7315726437) (lf 7315726437)) (lf 3408175)) (node (node (lf 14429905047) (lf 1116976278525247512) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 909835982755938374) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 1098971775351849002) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 8117414157133615890572) (lf 95665028497454) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1810573) (lf 8117450172732132589576) (lf 1810573) (lf 1810573)) (node (lf 66528306077753) (lf 8117459212916736180292) (lf 66528306077753) (lf 66528306077753)) (lf 878307490923020316))) (node (node (node (lf 4630814725) (lf 117660831318102) (lf 4630814725) (lf 4630814725)) (node (lf 11745419407) (lf 9150548936441364922432) (lf 11745419407) (lf 11745419407)) (node (lf 1810525) (lf 945837291111481364) (lf 1810525) (lf 1810525)) (lf 17249050873)) (node (node (lf 1224988445433233416) (lf 1135024762163740688) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916399648923) (lf 1062926485121916940) (lf 103916399648923) (lf 103916399648923)) (node (lf 1099008067021611204) (lf 891810587452260388) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3506491)) (node (node (lf 87971199090824) (lf 9150368772665060474908) (lf 87971199090824) (lf 87971199090824)) (node (lf 1728707) (lf 630578717038575624) (lf 1728707) (lf 1728707)) (node (lf 8255332403) (lf 1062947375842525234) (lf 8255332403) (lf 8255332403)) (lf 3424633)) (node (node (lf 855771900466610318) (lf 102259413696564) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1089990970954113218) (lf 7231790286609372577804) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615707) (lf 9003074078436385194076) (lf 8389615707) (lf 8389615707)) (lf 95668451000366))) (node (node (node (lf 11208302727) (lf 83568521052176) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 1135024762163740744) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2072797) (lf 8560090972305744085012) (lf 2072797) (lf 2072797)) (lf 3326217)) (node (node (lf 14161436819) (lf 819738698689445912) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860085) (lf 115455096930340) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642343) (lf 1044938474622779428) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)) (node (node (lf 8043618171440365453450) (lf 9297996768450533867548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117661100425350) (lf 846751500763168776) (lf 117661100425350) (lf 117661100425350)) (node (lf 112434676557187077582389332) (lf 1044938474622779448) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 95668450738192)) (node (node (lf 352291) (lf 136347495546932) (lf 352291) (lf 352291)) (node (lf 7852499029) (lf 6936723446222775697420) (lf 7852499029) (lf 7852499029)) (lf 114852675792889672121417788) (lf 878307492667850806))) (node (node (node (lf 10268778629) (lf 4832264208) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864357) (lf 1117010363385823316) (lf 64325255864357) (lf 64325255864357)) (node (lf 106994141370981130044981282) (lf 8560136008302017871892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 702645114753925252) (lf 7084387477402337886232) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 139100906021021) (lf 108858027065400) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943819) (lf 765703199876530214) (lf 16040943819) (lf 16040943819)) (lf 3211609)) (node (node (lf 103914386186381) (lf 1134992876326748188) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175256455500754599946) (lf 8707664918298619166728) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147447) (lf 1062977062656868408) (lf 8121147447) (lf 8121147447)) (lf 878287699444989976)) (node (node (lf 8486322024707295297670) (lf 100063074910262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211594469526) (lf 846753699786588172) (lf 118211594469526) (lf 118211594469526)) (lf 9445872513900345131196) (lf 105564055699520))))) (node (node (node (node (node (lf 286725) (lf 107215269527616) (lf 286725) (lf 286725)) (node (lf 15570616456) (lf 1116992771199762486) (lf 15570616456) (lf 15570616456)) (node (lf 8120885333) (lf 990868890009927692) (lf 8120885333) (lf 8120885333)) (lf 1056891)) (node (node (lf 5033517067) (lf 7516618768) (lf 5033517067) (lf 5033517067)) (node (lf 64324987297813) (lf 1135043453861691476) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876131) (lf 8117450179329202356244) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 1237015) (lf 864774696573861912) (lf 1237015) (lf 1237015)) (node (lf 1135012671898730652) (lf 891816086688284732) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9224444023324234301610) (lf 9003074048749571244070) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139)) (node (node (lf 103914654638221) (lf 1116988373152989230) (lf 103914654638221) (lf 103914654638221)) (node (lf 14698504331) (lf 990866690986672136) (lf 14698504331) (lf 14698504331)) (node (lf 16712130775) (lf 8560172059089269456956) (lf 16712130775) (lf 16712130775)) (lf 878307490654584856))) (node (node (node (lf 1597587) (lf 136350381572174) (lf 1597587) (lf 1597587)) (node (lf 4093943821) (lf 105560633049152) (lf 4093943821) (lf 4093943821)) (node (lf 51133398278219) (lf 8560280119092047478796) (lf 51133398278219) (lf 51133398278219)) (lf 2023663)) (node (node (lf 1171471) (lf 136347495497744) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 747674510333100044) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 801734195516096548) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 1677893641) (lf 1116976278525296664) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705568800) (lf 1044946171204460618) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407344877742) (lf 7305793452179133595690) (lf 131407344877742) (lf 131407344877742)) (lf 3285391)) (node (node (lf 778267) (lf 1116988373153480750) (lf 778267) (lf 778267)) (node (lf 1062970471896088716) (lf 8560181037701221892104) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905775554793) (lf 9002956971651933814852) (lf 136905775554793) (lf 136905775554793)) (lf 107212853379100))) (node (node (node (lf 13221601413) (lf 1135026963804553306) (lf 13221601413) (lf 13221601413)) (node (lf 1581231) (lf 119852807864392) (lf 1581231) (lf 1581231)) (node (lf 1567320846287716436) (lf 9002758786880050085908) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2105537)) (node (node (lf 3422724115) (lf 7084252369413516525592) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 81370236256276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7986798631) (lf 103358120001572) (lf 7986798631) (lf 7986798631)) (lf 3440961)) (node (node (lf 6107127827) (lf 85767141883932) (lf 6107127827) (lf 6107127827)) (node (lf 97926681115941660810297348) (lf 8559919828922833928200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443662515) (lf 7748515314347014651954) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 2214797329) (lf 105560632983604) (lf 2214797329) (lf 2214797329)) (node (lf 6241820755) (lf 801717702841630732) (lf 6241820755) (lf 6241820755)) (lf 16980599003) (lf 1116988376039227438))) (node (node (node (lf 13355901063) (lf 1134990677302771728) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864371) (lf 1135043453861691464) (lf 64325255864371) (lf 64325255864371)) (node (lf 778319) (lf 891794094777892884) (lf 778319) (lf 778319)) (lf 3522833)) (node (node (lf 46732801155093) (lf 83568521281560) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977629) (lf 882796792805621798) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860028488) (lf 1044942872669356068) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342663)) (node (node (lf 51129237020685) (lf 85767142047772) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259987013) (lf 1098953083654012936) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028083) (lf 990899676335603768) (lf 139104933028083) (lf 139104933028083)) (lf 107215269134352)) (node (node (lf 10773348927598900822020) (lf 1135024762163740724) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 64327672045637) (lf 7231889365801174908940) (lf 64327672045637) (lf 64327672045637)) (lf 139105067245757) (lf 864793393975787578)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014321366990912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 864793388674187322) (lf 102816082649227) (lf 102816082649227)) (node (lf 8120885273) (lf 7231970430594467725324) (lf 8120885273) (lf 8120885273)) (lf 1007735)) (node (node (lf 13624254603) (lf 100060390408208) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 666607518017028104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 8560181044298291658772) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 10268893319) (lf 9150449835259330035736) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 891820484734795844) (lf 516155) (lf 516155)) (node (lf 68727060930661) (lf 846770192461004842) (lf 68727060930661) (lf 68727060930661)) (lf 3277149)) (node (node (lf 121508719730837) (lf 95663149350958) (lf 121508719730837) (lf 121508719730837)) (node (lf 1941707) (lf 7231970428395444469768) (lf 1941707) (lf 1941707)) (node (lf 16577781975) (lf 8117513251714218213436) (lf 16577781975) (lf 16577781975)) (lf 963877532842246168))) (node (node (node (lf 2483101701) (lf 10939662420) (lf 2483101701) (lf 2483101701)) (node (lf 1351139265865924620) (lf 981890277923471424) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 138003542139091) (lf 9003074034455920082956) (lf 138003542139091) (lf 138003542139091)) (lf 2105473)) (node (node (lf 5301985295) (lf 136347495546896) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023577) (lf 846753702135431180) (lf 66524816023577) (lf 66524816023577)) (node (lf 6778560549) (lf 891806189405683748) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 84122774184073) (lf 1134990677303263256) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 1044950569250971730) (lf 565315) (lf 565315)) (node (lf 1657395039200723052) (lf 8707755008982864412714) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3482023)) (node (node (lf 1319067) (lf 100060793061428) (lf 1319067) (lf 1319067)) (node (lf 50033618231379) (lf 8707908112678497615880) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754200477940) (lf 9003056050843736145988) (lf 140754200477940) (lf 140754200477940)) (lf 1116999920441557020))) (node (node (node (lf 1543577607) (lf 702645106632753168) (lf 1543577607) (lf 1543577607)) (node (lf 63225610018867) (lf 117653516222536) (lf 63225610018867) (lf 63225610018867)) (node (lf 12839492372788973043740) (lf 8707628896098669903892) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3285391)) (node (node (lf 10403094675) (lf 9150287705672744402968) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 945837291984273428) (lf 1548349) (lf 1548349)) (node (lf 15638257863) (lf 115454224302116) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 12550643867) (lf 1116978477548339228) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 666607515399782408) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846315699) (lf 9002956961756329164850) (lf 16846315699) (lf 16846315699)) (lf 3383707)) (node (node (lf 12953329821) (lf 5637734452) (lf 12953329821) (lf 12953329821)) (node (lf 51132995625029) (lf 891789696731217932) (lf 51132995625029) (lf 51132995625029)) (lf 16846250171) (lf 4832264227))) (node (node (node (lf 13745036271623) (lf 85767544340496) (lf 13745036271623) (lf 13745036271623)) (node (lf 29140480991253) (lf 136347495596110) (lf 29140480991253) (lf 29140480991253)) (node (lf 17181671584) (lf 1044916484390191124) (lf 17181671584) (lf 17181671584)) (lf 3326229)) (node (node (lf 83418980840616371656237074) (lf 7084369463003828371480) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 68723839311901) (lf 891806191083634730) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 1062958370958917668) (lf 1925227) (lf 1925227)) (lf 3260747)) (node (node (lf 85837127663781805736280084) (lf 1134992876326420508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 7231889363602151653384) (lf 57729259986953) (lf 57729259986953)) (node (lf 138555110105330) (lf 1044943972181000248) (lf 138555110105330) (lf 138555110105330)) (lf 13086916624)) (node (node (lf 10847144907794593103878) (lf 864791188845625398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761367) (lf 8707628891700623392780) (lf 1761367) (lf 1761367)) (lf 141304224719037) (lf 102265521045562)))) (node (node (node (node (lf 1335429) (lf 119859854393416) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 1135009369000837178) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8120770585) (lf 7305793435686459179020) (lf 8120770585) (lf 8120770585)) (lf 909407)) (node (node (lf 7453250302387237781643) (lf 1116994970222805008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161174) (lf 891787499385962504) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990851) (lf 9002956945263654748180) (lf 1990851) (lf 1990851)) (lf 3391789)) (node (node (lf 14429642899) (lf 963853888912949272) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 1044942872669577284) (lf 1564859) (lf 1564859)) (node (lf 16980484325) (lf 990885382684344362) (lf 16980484325) (lf 16980484325)) (lf 3195235)) (node (node (lf 8117414157133615939732) (lf 1135002771931070510) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1941701) (lf 8707709954294892953608) (lf 1941701) (lf 1941701)) (node (lf 2039929) (lf 8707908141265799938108) (lf 2039929) (lf 2039929)) (lf 783715955829489692))) (node (node (node (lf 4630618117) (lf 138551552344148) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 105560633147456) (lf 11745452199) (lf 11745452199)) (node (lf 1126020867820241050) (lf 846758097832935444) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8658034801)) (node (node (lf 9346855575561) (lf 136347495596048) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665754) (lf 945832893937762316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 1098971775351734308) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 87971199107220) (lf 1134990677303492632) (lf 87971199107220) (lf 87971199107220)) (node (lf 1614019) (lf 1062977062656868447) (lf 1614019) (lf 1614019)) (node (lf 7986913395) (lf 846774590507515954) (lf 7986913395) (lf 7986913395)) (lf 3309941)) (node (node (lf 1269903) (lf 1116992771199516724) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 6272559594774731063308) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 9003074066341757288518) (lf 2056315) (lf 2056315)) (lf 837765199141748782))) (node (node (node (lf 4765048839) (lf 864774695634010128) (lf 4765048839) (lf 4765048839)) (node (lf 837769598262853778) (lf 138546787287112) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16980353243) (lf 7231925398996240449556) (lf 16980353243) (lf 16980353243)) (lf 3178761)) (node (node (lf 14161207443) (lf 783709902878392344) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 107758515421220) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 134148203675684) (lf 16577781927) (lf 16577781927)) (lf 3260741)) (node (node (lf 12550627467) (lf 7084387479601361141788) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 9002677715489687502856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727597867061) (lf 9003074055346641010738) (lf 68727597867061) (lf 68727597867061)) (lf 3539327)) (node (node (lf 1581217) (lf 5637783604) (lf 1581217) (lf 1581217)) (node (lf 46734814781461) (lf 1098955282677268492) (lf 46734814781461) (lf 46734814781461)) (lf 68727329366109) (lf 10939662388))) (node (node (node (lf 9740205143287027277830) (lf 100059182432272) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538930286613) (lf 119854284357710) (lf 33538930286613) (lf 33538930286613)) (node (lf 942183) (lf 7305757411287486660628) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 86321931657363) (lf 819738702581776408) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107741) (lf 882803389875388466) (lf 8389107741) (lf 8389107741)) (node (lf 16846266603) (lf 1062977062656868388) (lf 16846266603) (lf 16846266603)) (lf 3227987)) (node (node (lf 86322065875085) (lf 1116978477548601372) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047028745) (lf 801715504221143048) (lf 7047028745) (lf 7047028745)) (node (lf 2023543) (lf 1062964968028782648) (lf 2023543) (lf 2023543)) (lf 136350381572112)) (node (node (lf 15503581351) (lf 9150449851752004452406) (lf 15503581351) (lf 15503581351)) (node (lf 118211661586583) (lf 8560090967907697573900) (lf 118211661586583) (lf 118211661586583)) (lf 139104664395965) (lf 107215269199936)))) (node (node (node (node (lf 1335431) (lf 138551552344136) (lf 1335431) (lf 1335431)) (node (lf 7315218469) (lf 105558351347776) (lf 7315218469) (lf 7315218469)) (node (lf 12691900401952093700120) (lf 9002893890470824935436) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 2105583)) (node (node (lf 1946296333) (lf 1116998268757737488) (lf 1946296333) (lf 1946296333)) (node (lf 31339772813337) (lf 1062924286098661384) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852597349) (lf 9003074038853966594068) (lf 7852597349) (lf 7852597349)) (lf 3457327)) (node (node (lf 7896026202252887867526) (lf 1134990677303164952) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 945864779774967878) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584210991) (lf 7231970447087142141994) (lf 7584210991) (lf 7584210991)) (lf 3178857)) (node (node (lf 270363) (lf 1116988373153251374) (lf 270363) (lf 270363)) (node (lf 1941645) (lf 8560172030501967134728) (lf 1941645) (lf 1941645)) (node (lf 8121131065) (lf 8560181070686570725444) (lf 8121131065) (lf 8121131065)) (lf 89620667236380))) (node (node (node (lf 9463472261) (lf 1117010368419266646) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 1116998268758130752) (lf 16040452263) (lf 16040452263)) (node (lf 68725718605909) (lf 1062930883167944724) (lf 68725718605909) (lf 68725718605909)) (lf 2105597)) (node (node (lf 1224996691971784716) (lf 136347495825424) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916399583387) (lf 1098955282677751820) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 945853783786012708) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 1269787) (lf 819740897712701468) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (node (lf 7718199347) (lf 1098976173398360114) (lf 7718199347) (lf 7718199347)) (lf 3449251)) (node (node (lf 1318945) (lf 1116994970222805044) (lf 1318945) (lf 1318945)) (node (lf 981902380672499858) (lf 8707529812508821061644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615675) (lf 9003074085033454960744) (lf 8389615675) (lf 8389615675)) (lf 95668451049518))) (node (node (node (lf 13355786375) (lf 963853888912556048) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 119854284357704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810589) (lf 8707664924895688933396) (lf 1810589) (lf 1810589)) (lf 3375377)) (node (node (lf 1220629) (lf 837753097467363352) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 120952655151140) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642341) (lf 1062952873400696868) (lf 66528037642341) (lf 66528037642341)) (lf 3211591)) (node (node (lf 1286173) (lf 864776895194464284) (lf 1286173) (lf 1286173)) (node (lf 126457193447558) (lf 882780298319003656) (lf 126457193447558) (lf 126457193447558)) (node (lf 112434676557187077582258228) (lf 1062952873400696888) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 10939170832)) (node (node (lf 417827) (lf 138546787237940) (lf 417827) (lf 417827)) (node (lf 6241820693) (lf 8707610877302113878028) (lf 6241820693) (lf 6241820693)) (lf 114852565098911132447113276) (lf 107214598111286))) (node (node (node (lf 83572078723204) (lf 5234917392) (lf 83572078723204) (lf 83572078723204)) (node (lf 64325255864341) (lf 119854284357716) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892581) (lf 8707709960891962720276) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 85772108734610) (lf 837753099212242968) (lf 85772108734610) (lf 85772108734610)) (node (lf 139101174472861) (lf 115455096930360) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943787) (lf 8707628905994274553894) (lf 16040943787) (lf 16040943787)) (lf 3277145)) (node (node (lf 121508719730843) (lf 9298275991627431346204) (lf 121508719730843) (lf 121508719730843)) (node (lf 12175328513094792527882) (lf 9002812823478508863496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896983) (lf 1099008059235991608) (lf 7986896983) (lf 7986896983)) (lf 783715955561054232)) (node (node (lf 1368201) (lf 1116992771199664182) (lf 1368201) (lf 1368201)) (node (lf 135254360342678) (lf 882782497342423052) (lf 135254360342678) (lf 135254360342678)) (lf 9445872513900345000124) (lf 963875884313002048))))))
set_option maxRecDepth 524288 in
private def p22048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e01d8dc086830cbc1a04349865e0d221a9c33106a50d56198835486b30cc41ac43b3866a0eca1dcc33507710ed619a83b48857118c21543a988ce0ea233dc6cf0cf51b3636786cc8d7f1b3c35f46a38d9e1a8a333c6cf0ccd06b638981ac8cef1c4c33b46f38e261bca360c7130e0d19963898664801f1b04007468d8d821a3232ec6c10cb91a9636086a48ca31c44328472d8e5e1cb234fc72f0d3d1cd63a387448e071d1c38146b98e8e1ae234bc7470d2d1c663a787188ca71d3c32946f18e9e1bc235bc74f0d6d1a9e3a786a68e4f1c9c39a470f8e4e1c3a37fc7270dfd1ace39386b28e1b1cec38646ed8e761bb237ec7430df91ac63a186b08d071d0434146498e82192237ac7410de918663a986188e9b1d5c30c471d8ea2186238dc7550c311c663a6861888fb1c6c23e47178e3211f238ac71708f91a0e38a847c8d031c7423e41ad8d0206b233fc67f035919ee34181ac8ca719ec0d6400f8ca6003a328c651001d1926324800e856f0c3c15b42b9861e0ae2214c46308510eae23383aa86fb0ccc1be438186660e021bdc33306f50ede19a83b69b870f8c6e14e7183c639c2733c3171ccd0d2e19b834a9c9f0c547274e51862e394272bc33d1cad388e2a88e229beb0cbc6fa4e0380be380a707c30f1c1d381e1988e06848b0c6c122421383c6084a10bc1e3042d08560f1821487130cec1c4457583ca15d214ac31905290a6618c829885370c6414d43bd867a0ef2166c31705990b1e18b82c6858b0c5c16241fd83c207f210cc1e30431375e0488dd684af079412b425b83ca096a1e2c33d07890efe19e83be86c30ce41b0429386320a4a12fc1e504bd09660f2825884bb079412e435f86720d7a1adc33906b50d7619c835c87870cf41e1432d862a0cb21b1c33906c526de0f189b69c1b07947064dfb863237ea73ac4b30ad91cfe0c780fe8ce31cfc338467d8cfa06b2739c48b0ad91aae39f86aa8e6f158436c87369ce308e404882169cdf19b439b436380d213641b140b3816602c40144347865e0d1a14bc3190b12044414b4e6d87960f941f08c8487830cf41e04e6b838a0b540a1816e9cd30f646d146798d9e19e2733c5c9058d0d2e021834a9ccb0c6408882928e7b1cfc39e4e63991a0f346d343d7993236ac1eb8db89cc3187431185fa878315441e04e5f83aa04da1e0c0dd078139760228de89cb7075431f846e85930c5c1644e5983aa11ba72bc0d30785395612f8029041e055c16544d789ae134c316425183be0942729c33d01a60f026c7c3d71b1d39462e482c89c9f19041964deb867a0f02391c4c100a6139403a87230cb71c4432d469b9bd61a6a726c0ab04690b2e18b82ca9c97053c0cc49b78a0a025410c48eb8a4a148c24d4343865e0d0a46ec8ef11ba23ac4d582af136d23ae15182a71391237647788eb11ba0a944704e498c46186c2d94e478c66176a722c11307fd390e01b8e3e9c8306bc0da81349c7f129c1a446d98e221b6271ec1af036a04ea336c7110cd938ee25b85f50ad938e62fb856e9c6f0cbc0b38df51c1638d636d866f8d8219ba719c0e902dd38c618a864703ae0cb2717c6410c0138b628f8313015608ca715c7450e8e1caa714c51f0a2214ba713c6350645389670a863d0c5904f609e84ad095236c209ecce9094a33aa09cc139036204f2711c0dd07890a36188828c8cb319643694e2180620d1270fc029029606f270ec74f0d3519ce3a386729c37074c70cc1130275385e6f586f09c2b17142e1849a9c27069405f4e11808a03340144e0f8b82052415b4e0d8aa2037412d419d8a82126c2c285708337066c0d7819c9c1709cc1f680c701e5382625181e69c0f132402b83569c0b1a1c32cc7430cb116d6022818b020516c62da861d0b61380e242847f06bd38060e681369bff02940bb818103791c9639d87249bfb061c0524dfb8b26047414b4df9811637e2374c6e90e821b426fcc01b0026022403f8df7826204bc0de4df5895600ec1f683489be70f6406480f29be3164c08e83fe9bdf1a24335c7270cd537b62d385a90c5904162e3843681ff041400a80fe9bd30234052468f811a08dc10b40cd819e03340de40078986001c2728de90d1d18161118cb08c07180c30d86049ba707946e946e58d261c443724deb8e9e1ca236ec7410dd1192e32586dc800f001c00084c303dd37a63a0871e8df3008408146b5822606f232ac6550d69193e32786f88e4313041aa464d8c9a1c8236fc64d0dbd1bde376873b0ded379e19b834a9bcb18cc2984de381a2040a6f0c7410d1d1a5639d86949bbf130c2724ddd81a6040a331c72f0cc5376e08b811b0051376608c8115005127de087810d005123e605580c0864b0c34192457581a2096a05cc09f017115be2ba84830add23be47c89f7055a0a8447749f791f227dc14f890e91f30aac14e82a911f1375e0f08241042537561e383db1ac9374e068854704b537460e681110275373e0d981b7033137360f0848b04aa07f26e4cdcb1b92373467082631a85372e6e5827904c209d46624dcd84ce09f465d4dc99b92372e6e5826d050632e26e5ccd704d234fa6e4ccc71a6e09c46b0406580c201940de4dc7822204e26e2c0450205370e1e483db1925370619783e306852cee6e08b3b005600bc5da4b3b9b822d3401a8b3a9b8300b401980391679) (ReplayFast.packedGroup 6 0x1ce67ba87389f33014403a4f97802a007403f4f958106109c1c04f9386de3e1a7c8c5a309c93e3e2a28dea9c0b04ac7024eb983ce3ae41a24f8d84fa079a7c5c031068e19640394f77842a3ddc1094f898b3629522f9c4b70be615aa7c3c05300e915b6248856c9f0b004400e81009f0717d42b949bf937e079a7c0c25904ae122c00e81fc828305042724f7f89e6094a769c4a31da61c4a7bec467015e06b27bdc853054a215a7bcc4d900d207f27bbc489003607f275dcebb06913dd634681e69ee704ac03a4f7189820d427b7c05f06c13db604384f307013dae2fb83069ed3166c1f285609ecf03742a8825e9ecb28fc15389f49ec70c5c18d8f569ec30c5c18d8ec29cdf03c473785609ebf151c12c4f5d86e20d127adc18d1b893d664a1894105ae25427abc08d04253d561b784c100a60d5a7a9c4bb06953d466f781e69e9f0c6c18a82489e9b133c1b04f4b81a604027a4c9ad11c60a8c4e04f478a7615827a2c4b506953d0e2a28e569e83147c29749bd9e82270416b89bc9e830b741748a0c9e7f18ec752c1cb1d493b5e2a78ed6875302bc1d44f3d822604d2702c02f095a09f403a8e0503cd3cee0ad85d1086d3ce632185ae9e6f190c7994f359d0e0c9a799c1d108dd186639686189e6312bc1a34f2f8a3a14ba708c08d03c63842147c2a7021215f41474f2d9e5a35f42cf8dbe9e5b166c2d18d7e9e5714442f04f29823a100a793c0db01ae06f2723c5bd087e391a792c317029e06f2791c14f05953c860a8838508713c7e0f982449d3b082c74e4f1d8306033277ecefd1b913c6e02481009e330ae419286b90d893c5e0468f149dcf3b9c1a24f1589f6085a789c14f1ca13c4614e88929e1f151c2b84e33828a11047194f0d836e39c41654eeb8b823baa709c1c30cca19dc709467f8cfe02fa785c03f01493c2628182189e0f038c0e0816e9e0b16f42ee4f03808201fa780c0ab1cc61d1a707c24d1c1d3bfe12682b69dfb034412b4efb823a100277cc7350d393bde08984009dd7082c7168eeb057105661c381590871261e28e865f0cca1bc439889869deb007407d4ef38c66070c2888ef1813e37fa777ce5501813bb674f81709dd71ae434e4ee9808a02920a0c64d0e29038607081409dcf1394772c64d0da53b8e020868100513b8626a83609da3044409b4ec982a211540cc49e99c161d1a4e9c4b30ae1272619281710cee1b2a4dfceb9068d052e0a5814d0051261e1d5836b0a61253e2a28e528cff198c33f4889929e074422f88890c5e11ba444c889130e26fc0e58ec8937f22244f4894f08be07444c389d31dc2091c4e48e89137e3b42770c2491dbf191c2374edd897615c24f6c61d0c4618024dfc63b130e274c1cf8e8905a60bb44df89ed1db718fc2e486009db3162c31643a98a420ea276bc54b0c593b5629082329da7139432686869da3392c16989be9d9f173c1654ecd8b8e114c3004ecb8156147c6ff4e9585de3a52763c0ab017d253e4a78889130e3b1c764ce3113913b1e4f481c30c76274c1758e889d8b050c2df82b89d8713ec10a4ebf8c6a3abe19285dd1d1b1cd43624e7781f203dc014498793d239dc167898705fe2724444863b03963afa4c3c88913da27a473b82cf1d1a072c4c389c89d1b27a44f682cf1d5e272474486c90e5a3a32757ceaf13d13b0603880c09d7f3a244e9c6c90e5a1b2c379866513a53abe73b82cf130f0be44df8e7d048e261a73bc9e911120b3c4a781c31d5e272474586c90e5a1b2c37986650c76070c4e9c9d31ced3abe757894f048e0bec4c389bf1d7b027c75b4ea38c763a8a75dc1e71d731a3436d4eb78156082c05f8e2d1d6b387432f4eb39bb20a62758c0af07553abe4a789ed0616091c444898713d23ab60e1809f0156147c3198eab8a2237fa742c5d1087505060a0816e93bb147474249d393a6277428e8ea9815a0eac1b785309d4f02ac752c3251d0e02fa751ce8b1d4339fc2974e9f8cf21d2a74ec1490b820ae274dc1711c5202fa74cc1110531384e70981709d2f3a1c1924e958c6a0c92749c15108713a4628e83a88857051422185bd08553a3e36087489d1b27b431985110a5e14744ee4e7d8b7e1d1c28f820b0e52387435b8e7d0465182e0ad85d1087114ce072816e8a5b14cc305852c9d170714744c63b06493a1e33286ca9d0b02b41d44e838e5a14c2740c51d069e0eaa73fc6cd0e6539f60d282b89cf705142de8e79875e10a273bc0c1015a2772731c66701813956378865e9c9b148411a4e3f8182199c2984e3782e2030c714c6630ce9389e32786d69c4316f42144e0b9c561772704c1bb02751a0602c805b0379194632886809bff02fc29786678cce1cca6fec0ad0181370606e855104b91d5e008801d02051d562ed84a50bb91d4e0f28e548ea301146ff472386de1c8a3a7ce6d1cc51d1e3198e288173070c05c4745862639323a1c30d1c4d1d061978e3e8e770cbc710472f807638da390c3310e411c4e0ec8e088e2300fc6fe47078076382a347c1e30d1d0c9e186832684670c4c119420d83ba08321c1c33307050dfe0e588f886a30cc41a8435786620d5a147c311051d07c60ed81f083db076c0f641ef83b607ba0f5c1db03d508d6189823484a70ccc1bf41e783b2079a0efc1df04a50c8e186832286430c34190431f861a0c7a1a2c32f0689)) (q (ReplayFast.packedGroup 6 0x23dc152890c9ecb41c47b250b3a1660dc41bb8b8ea167361c1b98b94a1630bd4520505d882a103c5274917922a245c203891c926324c42068417082629f2498d05d125a101449850af89663252852c4d106b501ae00f801b002207e46ec806aa0eb238446382f51221257683a80e912590b4616882e705d22572851c2af0556238a4ffc2ab13fd26ce85190a50816101c510434f85560a944d989af069e26b26d9c2e705d225fa6d4cdb306d236a2856c08b011206f2855c06306bd42a627f8216a14f024c0de44398c3e189c77b843908dd429651484051471428e51e8a23082228ca21cc4d1087126061538980a14313fc10a509f88a23cea84ec37114a91f763c382a70fb9426e37986ca8c57007c1af4439887218aa84cc48b0922149a84bc157042d3a7e2228e9ea12b07840f282948e3b119473d85bd0e061c7264ac4cb09d9322e64a83c91915387e4fb8e1ea127011407e509187fe0fec08d835ea11f0cf419c83faa11b079419e85510935422e676836919cd18ae819835b06be3cf400e862b02f6040a844c5550bb541be200906f07f5421e0488216a10b299c52b855913a9420e2aa855711cd42062de81451d3f176c74f816ea0ff156c444507d8d560a3222dc45b1d2541ee15d8214a0f3008400e80b4823b047414d5077a0f241dc4a6507981c603944f0507781ce25d283ac12101c6233a839d07314c6104c5415073882e10545295071855e0a8c504506f822e0f0a82dc1090af910e6008835e82ab10e421981551bd53246648905aa0db0dd41b78ce2a0d700f41a45069819a047a1acc4c906b1419e08e8298a0cb30ac60e83671845418e0178035169136d65d78dad06d236d27e4c4c91f910af606c82bc8e8707141778742a0c305147768f04a0bf36845d48365174136861b9836d1b4105d6074817382e6067c0ba505d88161044494505b99e230ec1398cbca09f022c8275059873a11ba82bc04300fd100e02d8402a0ab056c16650538cb201e2828c05100e53fb62ab8fec857b0af412e4fe380223f8a824ccc920922d6a827c17d014941368268b5f06ca2d82826c36d06e6338a81bc013206d412e5b3836919e141261b48ccaa08f00b45af5045819a03ea821c36f06ea3682820c021014940fe0f98298a07b07cc74c4073806201ca81dc05f1f8501ce03990398cb21cea121c2430a4d40de00d807ea06b035412d503380be0d7a772cee506893fbe2508fee9ebb00dc7ae4fb1806e3ec2795c6331e5539f61708e7c9d4f072c753502787c2409a801c03920053f2e2618fcaa06300dc1a44f7d86263df2817c1cb1d8d39ee2208e7a9feb12bc7fa5015823240527d7c03d1f5d3c8622c8f209d2b071474a4ec983a23b2270cc1d51c31390e1978e4285af40bc16b87f305aa1ec216bc2d705de1e62817c7e7101a0b8c3cd502d83ca078c815c3030616053c1664fa989423ea2814c37307c60d1a813c4ab06e60d1a812c18f0205408e06681029df7164c77d502189961334316457d8afa0a3280fc27b04fe2d9a80ec06706b9406e0da81b103294066268835e8c5718ac313811b0802405e03181bca02b07e414c4c91a02a09c41378c90a02b31641438d4c8f1f3b5c12e478d8f1a1e3c24d5013838a072c0e4884e919f233c0738976a023404480989c501c62422809c0e901ca2382808c8c71286039c4b0500f875e11046494ea98a3a02b436586c90cca1bcc3968ea90181403628886330a5d402e056851d07553b7e0eb8edea013023410c5007839e0cb27a8c0391ea140160c58e5ca00709ec0f34fc5884e3f147ca500180020d1a7ffc18b1dd13f4601c8fd09ffb062c07f4ffb81a23fe60228100937f00f44df4ff7811a085a7c1c4b71f051b9e32e86e69feb00f41a24eb9807a3ae27f9c0471bcd3fc60c5830a9fdf0dc47734fed8ab22a127f5c02101f53b5625b85f51da93f3606880fa9f530dd439d4ec592ee027c45b470789f60862382c5f70ae51afe27d85188cdf109c7d4456181a209721aac4fb04a312dc2fa851883bf015c2648354801f14ec33784ab065e09cc38380c70ac615840e081451f9a077c128844308520b8c08487050e121aac35f867b051e003c7624fe98dd21d02078c0f10db53f9e04a850507113f962a3825c9fc7006c0524fe185760c0a7efc2bb06013f7606881009dab151c2b94e35815e3b52076ce3501d93f6e20d86fd8dfa1b4a7ecc63b0a3a072c7ebce83064d3f5631d83209d073a0c3644fd39d1a176a1e2c0d30789388e19e8e229fa30a1c0f34fcf80be0d72230c63f08c23cca757c6350b7a3aba7e6c53d0b7e077a772cee509c53f2e1b884a11f213da624f8f689f93015c0f74fc7843a2dd27e2c479076d3f0e267835e9f8309747dfc49104313ef62cd855c9f770aec10c4fb98b8e10ca7dbc2371e293ed6261805103dd094e04184f104a53ece260836f09c903c633780f09f630d941a24f298b263ca27d7c035005e2d12713ce2706913dae18b8315031e3daa216c42d1cad3eb601e84af06913eae257803d03cd27260e289c89d7709bc75d4f519ea203ca7d4c0cb0a7e0eda7d3cf7d0e353e9609380749f4712bc7d0c03d1d7519ae31c8326810b19ac079400f83b6021402a800e8adb12042b6466b8cd61b5c1a44f9f807a09ec75d4f9d854e0abc4f94f9b899e13b27bac4b109d9) (q (ReplayFast.packedGroup 6 0x2c65118247016104d60e590ee8163288c18d813508be0744237861d0c3e22ec07b80f90162423c0898ef71c8a0c9c05986b51e4a05440a68e571cee124403490e88163074422f813514461184237862f0c3a187c321861b016222b445d817901f203dc81e8779060640b40598f25203a27dc0ac820f012e0efc122838b071e08042bd90f31b423f1a2bdc56f0af6372c70f8a5b14ce295c2038a5c9c3f298c529840714b1296e52d8a550a220aac8784dcb93aa27444e78a5b8a2236ea456c1d11c7a0662058c1d108be04d4511846108de187c45d861b016206646e7814d00f607fc3bc8e7703c60912058c31b02f21a046fb80b10ef222b2511c45f137b3b7c12449b380c60d724d7c51f0f9922ee80d8136915b40b473b489d83960c9240dc1cb0c763aa419242358a3e14bc34d82348f9b18dc52d477986760cdc24984850a320e9a315c111026503ae01c81e71bde03aa310c6391d4918662a283bc869f122c27641358142028c22f81d11dbe11bc230861b0c42190c1cf839907221ab409a8339064e27dc1a7805f1cee04da1a7c3390142028c19389f721fe0d3c0318e76864f123c31541358c3a3bdc310861b0c5e02840518099064e04d430c87790f9a1f463e889c105da27523e8c2e505e628aa3e6c81b21b91de605080a3014e0d3c6e589f68c3307843b487d110221fd474c82e5015a186209ad0e3026a123c243902d09da42cc4d982e505da1f6209ac0a1014627dc09a834f01ee02cc1244761880a20ca1a7c0a10ea204d2193c61d1dee188430f861b0c5e028405189bd064e1de403d806d0132288c88081bd059e40b44fb87610f9a0d3c75247798ef20b3c17282f305b244040a78a108ef301ec03680a10146026444e88ad036a440481689f70ef23a944d947798ef2102c3b848ad81421d4409b489d83420d3c45688bb113a102c44f48bb917622fc4608511117b147487748bb85560c8c364872d081622f445d85111e5d22b6456840b115d0d3e0d080ad069e1d7e74b80c2869f1fec3fc8e1e864f18bc30e861b0c3e3bdc03d80b5207a01ec05a81bb014e01b404c8239026e141c0c580f71e1a15bc12b8dc911121d7c05e865f0cc626cc0e586f10d920c9c152834f136a402c4d7475f8ebe1d8473b49bd813207fc1248e990af6288c78880a7137a1862788c245220206f40f182cf13ee18646e5c76b015a204a511c1b502ee04da4dec2cf036e08e40cb82cb01ee095c4de856f1b96275230ccea51e223cfa2bdca29143e288c5138a2b144a27bc233851d0af616f4188861920193cfe75288a5114222a4288851d01e9206e3b587f71e7e206a881c0ad1e7d44066fb8196a1ff3cf480e8134a1fb11fc2448518a1f7088c66e50e984320912830c1c305ee027c8304f1985a6082c31d851f21d208cc0d081a51e3143a634e8e1d0d721b0c15c819f1d113a8671a83a90de61a8207ac63b1d420c82077c0f5000a03ba7ecc9e1138a22047ec89d6a05300b48144f5d89423d727d8c4a71f61090e27f8242a1b312bc87450678a124362435c1c710d5416e153905a9d63148475850278062409a790c02f0e25116e2e3845a9e27164c83345cd8b9a3c82736c2fd1e2534ce6048c0106ce2ffa201c05f0805304e1158ca897cf2f146094be597ca08ac1128cac97cb2f9c10f8bcc978b2f145f24cab99ee34cc6154bc5845a088c1148bc497cb32ac5e5821f17c932ae1158caa8997132c293474f8e9e39b41f183c9192d43e666e8c11043a348a87bc4b906953ae6223870d8e1a1b5273fc4af1d71134e73f90bc8487134c12150f599a6087c68c50f3a1c20ddc1b98d29043e339a878ccd51816087468d4cab844a08b465550e1a1c208941158b58a1df39fc74450d387ce0d2273fce7f21a53dfe0438f7ea1db0f341ef8db8967f086c59f50eb84422d62328c0570ca133ce1e48cf2a1d3129c2508cf6a1cf128c25484af1b59158e29d8562a1cb14e42b150e3a1c620cc202883ea1c7102c208882aa1c32cfc10f8b3c91e70a944794d33843a34ca7e3cb491f8e2d9286fcce91a56086c6c450dd93ee04ea829c73b0062414a6ddcdbb1b620f2c6d24dbb87920f846dd40dd8aa203725a9c03916a5436e25481e6a1b3129c09e4b6b96d6087c5ad50bb9a22087c664495992b2257c16f8a0c9d0718ec7418e8a92b30bac169895893e30a9c4f8505d9afa08ac6694d25982208ac66e4c139826349410e8cde94b7138429849179262245c82e8a550812296a649c62709a2424485247dd8fba42ea1eacc9307aa321a828c4af20a142f631d83268fbb42f415787dca1af306c1b48c20a1ab049c631509789863b4a733ce67212e3942869c63b0a5d43462de8145088610a285dd0bb0f25433e49c82a31415433602b81f08a67111429950cb836211ba749c2db05ba2592356c4551d251a7e34f86ac90d707240e0886aa1930e7476f50c793960a844fc50c598c634dc1378cc6a17f42fc48240dd81ba0f0a861c4530bf5430686090c3113e0ab442b50c385520aac43250c1911221ec15788509e233c4415582a510ed3c46788888886b3015c1ac4f7b807e01fa449c8931ef60abc153888c9127227c43282a3112542fe15689c0a17b1f741528780a177202c15187e4a173123c24a8526a16f034c07e50b58ae217ea4aec54704b5233e4ae88cea0e3) (ReplayFast.packedGroup 6 0x1c1622e87050f3a1f6c22f877c8fb710548124705867a454c3ce8497004e121419b801902be15ac07e874f0e091e0619c833d0f3a454c79487810fca10543f04705a04a1e2a354c43d06720cec19e82cf0e0a389c65e8f29211e0ff48a9879d0c4606d421d86a90fc220cc3c5882d20b61abc33b84610f4e051478346a98fc220cc3c5882d106e1f6c82d85bd0c62176c39a86a8997b389c3828497004e1214866882b08ba15cc8b1878b197a455c12d4cbda2b632f41438cbe9923125c013833903aa3b4412d88151a8e0d9464851638e0a20ac8b0c40d1029457e2c485aea2bb335c68e821d1819353e2de86350bb532fe19c833d1a9e0fc46a64cbd86720cf465f83f11979456e19c833d18b60fc462c515981563bca6a3c33706720cf46a383f11a89272604f89c8a2af044472f5025882e2052713c7d50e0b009c19b8019067a1c14812874e8e0b125c24287048cdf00f42578e270cdd44e62c48294a26f053c16243b988ca118c1dc47dd865a1f72866c0270032409281cd03900e92cfe311861b0b5d203e2138f6c900f132486644298b5a188c2fe43f387e610a2400d139226d194627886508ff7393c05247f7848e1d9a3c3cb43167e2cf23b3c7670f0e20023cec339067a044c1fe47878ff6201c28e80ad0fee01c43c380b10f3a4554779880ea2ab07546cac63f08ba11ba405c1d5115920063b388070ff614740568d950182197c33287f70de21cc474087cd1002202c8a9c587211d36560e181c70f3a02c43c34d2183660912302c6051b2a348410f8cda8c0b454c3028cf4a2a7086c1148d309b3b0dbc6ce51519d6a38d22a6c54d07793c960e68f2484db09b4141913684db4544620826d1865454613582851989453e26a85871edd13d627a84f70c59453683b88cd01d223a28a2c63d0b6523de47b914505460a7c4e3514b8a8a0f0a873c6270c3e16ca86cd0e721b233a424e8ce6a293159c2b4849aa28f1914896514591d20a74486498b853e262a8a1cd65079635b247bc9b511ee0aa44fa5141991a0f74643513f8316424a772c4a109863b92484ccd30b36335a307c60f121126fe25789bea1ff37046fd4f918226164e2c383fe823b164c08e4f7389863e421d8c0511ee50cd602983350c9619241d88f5489b313646fd81fc812b025428282168dc743fc37146e78dce3e1a89ec48b090613b289dc4bb0ae544e61388283050e315289bd13704de0a046a15137990209a46304f59838a3d6485e511b8b123a627acc6cb0cca072c056809f017d1d7e0e582eb013e1d7a16ac2d51d153a4e322911a89031204248857285a33d641688e9312ad44d61f39030a1173b5c12f4ef99b922222737c539019239ba736ce6d0592172c2b94eef9eca24d20d0c4af2061030e020908a817b02f40d080c2925f18d40a28443139123fe0568eef2015183e47f892a856f183c15b48ff848e236442e8ef91196027c0e18e311d7a3b1c47f866505f61cc43a3892e82ab0e140aa4e2f8b9238ba77ccef91255420e23f848b0ae53be6727892f1df224b432281cf065a0be447f82471cfa236277cce4f125e239c17990830c62091c42e892b11b23be447f913385f238c277cc5110b7e082c2ec8ef91c5944c632290069c9f073c17f8e4ea25f084c853c091214d44b62c485b29d7b070c75e512b89d213ac24d5069a0d206f25f7cbd504362fba872c22d1791369625784a31ad130961e483e1184934ae244848109d915ee0f1857a97cb2f946958ce9043a3072080c0cd0082408c080817b1bed322e64583e3079a3692328c1db0ca11ce6256873921c944a625885189e1b18d42888f0d01e9449e06483d9076f14e41db512585f63942891c31b0a4a18b2890c4cf06b504162298104a23f1c34224511d8c960d42776ceed0bb5446e0e9832c8e971d2c3668324a123133c7b743bb8776162c8484e8582b63a1288cc0491bcd445e00b802501f93fae0098feaa22b13342c5849a8007119c2318002a2271bbc3878448a2231a34380510f806e43cc3748344a21b119c231808709e60e0a885d1010e164412884d109068d000e370864b0dda1b441be80030689442637e8418a1e7119c23190f2a20f0634774510588c6175c22350e388ca049c1e6841b21c61bd437d510188ce118c278837a9ee3119c2328f70a1ff1bfc20d4b03a0062c0a879c08306f943a60b38448a1c7118c23280c9076942d61be870b8dba1c2a845c0d3005142163258f54a0db014c1a944e78b460ddc27343bf88620f0c1df858b1ded34a627883809a4f0c642c4862c96df01a484241a980ca07f2096cd271a520dbc5b740bb825a06a405d4b6196c241b4845508589b20d7a5b0cb6316be0d9c5b044018b1e1002784c2c11e112dee842907f139e155c52a4b7996f60d945bc47dba16a20dc42685590fb542d683f88330aae1f5283fc55520fd15262a685490c5940b62a185410c59406e0e182f7013e05c279fc5c905993cd60e582ed06493bc60e18ef09c9b02bc7264f118b0a160c24d4f0d8c22176274bc1cb1d2d38fe0e580ad0c76147471f4e979e6a030270fc3f700ce0d8203cc587080101de03c800100ed372e25a8de69b430d6c8528a5d89aa18b252dd02109d91de624084910ef1288e25c8de6915b190c237414d81f203dc18d80b3037a053473b47798b8a42d22bdc1e10489)))) (q (q (ReplayFast.packedGroup 6 0x15ec28d8625086e0e241d38509060e0a2c877833b85a60bac3cc428ba22e12640128deb0f5a20bc3c8883b0516210a183d117093200946f5879b0ffa1e143ff828b10050b5e3218017004602942438de703c611741cd830717ca0b5c16785ab09b608143d4837310220cec28e88188f53078c35842d783c61d7416b47a78c76072c7548e94860f005c01180a503ca07840f186230c4e09140db82cd060e0b5e16b8be68b57126424385730b551e5e2c3807920de06c4228846e8eff072c85e45df83ca078c0d781b30bbe0b323aec1e503c60b1416381b70bbf18942bd433b8f3e206474187f4867302b445e879b101218dc77842b7839622f2145c0e5201d092e04f9102823b1ecc125828b023a1ee415b831f0f8a18ec3ae87bb1d521ef215bc11d0f7207240e2877f01621e5a145c11d0f720b943d9424b823a1ee40f082a905560a743bf87c722361ed208ec339023a1ed419d81e50046078400b86450eba092c8038797014a027c5ee8bfd05162fd2125c11d0f6a0adc3bf824b053e1eca125c11d0f6a092c3db81e50f6609342ef8cb886731f1c15b83390efd047615b877f03ca078408e87c12272103c3e342b783ca078415b8e650f690ade15b87b28f1318cc28885d8856f1e24749824b0f6e093415b81e5004612540f180170f8a177c6628ca704a2330c28882250f961fec5e345df8f8a0adc0f28487004612540f180170bbe09ec3d487a70a3209447278d0d014a1ebe10e8bfa8f53079401181e3043e14441158c490f962f847278ee88f4f079401181e318be342c10e8fff17f1177e0f2849503c634fc68482510bbd1e2619d82b704961edc24c81e503c61f1c3d9824d054234fc69b8d09197238ec2efc21f1a790cee12587b705b21eca15bc7b3056e1f2c2ab87c704961edc0f28487092a078489c87b5049a1f1428c85111a7a09f466142b7856e393c3cb42b78f660cec3bf82b70f8e057c0128017055a038c07d81e518a609c461a433b856e1f1c0af824b0f6e079401181e103c6005c3d98e650f6a0a841268cb91a1208740528bf2856f07943d982b7050e09cc13f8cb8856f1ecc0af824b0f6e079401281e1002e040c15b911b0f6a0934619827d18a50ade12587b702be009400b877f01f60cea146c2b705190cee0f281e122721ed43d9829f049a038c6294339882a1efa125c1e503c6092c3d981e503c60ce43cb815b0f8605140128017059e0bec3e584430b7a1e243bf80fb1e0e038c33b87490f961ecc24c81e5090e078c3df85730ab60cec620821f0bbd1e2617d87cb0f6607940f183390f2e12640128487002e1efc2b9810301d2156c0f28c6103c2311c73287b5051631ca0adc15b0f11148e29182448f431e841e483cd18c91e8663583e31ac917862f086070bbd1e7616482c50a063fda05dc1c701751e4e26184a309c903b601d80ed068d1e3631a8fd306411e2e1f083cb1b450f1e1ee83db078e369a3c4c1e503c617441664781838a070c3b2477d8c763f5a3b8cea921791dbe0388e968ed712ac1a3476786de358a3b0cc0906ce30023a2cb8506ce2e223a1c36906ea35ba381cb6b17151aee22e880a8d6343847e3437f86fe3ad43a246878d621a1a354c3751a5918be32282488b77162414c449785f2401a249c1d30c820bec196448d806240e2242c2fb049110262dd85b90e29009e2338026867b2e745d2836717550cee6188c4904e2314219cc2f9226d051e0a38e2084970b1416381af0c360cb2013c5211f4d006619c833d00320ff40d8824b211e18742374019849600644058703004d0cde83e86ba804f20ac01387a90032092c24b848506760cf476f81d508de1d9c456862f0c3618fc0e2883f086621042b5883905de11142aa90ed210103f66e18c87079a368a013c0b10033092c24b848509261234204878d00323cdc354401988121ea4249848d090a125c3c6824b004e0cdc00c833d105603f40728dc3190e1c6e1e38c848e071c0c40e840710291c0e20587608d5f0bbc49746a9907e1054415467ba2860f841e48d78887707340c983f3836a04da1f8c42306871bf41a1424b887610241f8845d049619ec202840b087a20cc41b845f08a20a5c35786a90fc205142de831102161dbc4188821038618cc056851d07e519ee232845d08be114440f88150d5e1aa473d8407028a1c2440e82970fbe0c44085876b1026070c056867a881310243c484050f1510262049160887710ec3ce871b0e061e2a38dd1530e06205420b88328e07454c381841508262072381c79d22a61e4c208878888771c6c41e845d10821dc441180ad0a3a3bca1f8c43b07e21c0c38dc45f0f511c1688d813b040616ca381c3f108be1abe3d384050f411aa64168405102d0fc621d86a907e220ac0af8703004e0cdc00c86af0e0a040c63a43f18d520fc4381ce310e051a9e6128c190796307a1f8c6a902be1a9c382802700320ce419e845d0e361f540818c910f16038c63b83f118f51c6e24b84850ae51c160138019067a1abc1e4810318f51c0e17587668d5f0cdc19e83cd07c6360a353c33706720cf46c183f11b010fce23181ad0cfa1c6c38183f288771aa419c833b067a3ca484783fd22a61e742bb861d0c46041c0da81b108761f743c0828d0d5e1a9c36187050f262114414845f0f5e07040a28f7d0f921fdc3a1845d1099) (q (ReplayFast.packedGroup 6 0x54e0a980288f5b16bc2c1825a87f30fe47704319863204440de47058c8607542c481110e09162e400858b186d1eae7828e8f1c411ea615d8dc08f330f6c20d47958c7e114c237443187ea10bc21887918c5a1fd480c46bd888a1af23c1c555088a17823bdc1d5022604da3bac0b304891dce11b80948edb0f7c465476380a60dbc3b14765893e377a3b1c125005a01d23aec17703790f561ea875d192e0f9c642475d879e0f4464643d587aa32623adc5c905f617fa3acc1cf029e0be40c94755896e120428c47378b0e16ca2b5c56b0256049c61a456b96b604a45a6434f869e15aa35ec63121111ae60e688ba8d6f3d9c1c5860a8d5b1f142d7469d82ee411232cc1e10bc617ac28a84d70935194601a8033186917760c680fe8bb7122c2b845d3805e3cc432c85c1805e3e622d5c0111de915ee429829d10ad15de02081028ac71b7437a8fc48a6f12bc7cf4521895e098c7d040fb808203ea1dbcd29001a0eda263c4ad04e2158a078cdf5007603c2247c3970c011216056851d1d55116e255873720d510de1e185450b8617fa1fdc45f1e6d0e26617821d1a690bf628a85170f890b560c38de8822f0fec08b83fc85731444877415d979230341388bf282b70a1c62940e18b0e16ba012c22519f5008e0a2857a803f070c04f8e9a802f16ac0118017003e0094013c45f1dbd00963d886330bbe0b3c08e8e7d0a221d1c3cc872b02b61cd43d583891e09008e08e8023002e007c2ef82cf0b560bfc17d87990eba009c3d54023803e005c2ef811d0eb61db4012877b05fe0bf4011876304163c6475085b70b820de43568772804b16ac2ef811d05f21e5200fc017004a007c3b68763028604742ef82cf1cfa082c3bd8e350d3a387435c86c305720b542e087650ee6009e2298ede803f009400b81c3003e027c3f9401f802e0094013815d003e0382189c45d1dbd0c1621e8ede803f190400f848f06be0c540e1811d015608c485c851f0932027c75e8ec70fd6197c33286f10e623a043e687ed0fe2161c31685c720dd057608e8ebd0fcd03860e1811d0156027c05f865f1c3a38b408e820b0fd1009e08e80ab0bbe0b3c31d87de804b009401381c3023a056c2ef82cf013e3b1c330867301c2211c3ec8e33106903862ef811d04621212013c5df023a08c4242877a804b005c0ad811d0a3e456431985df059e04743b985bd088614444f440238bbe0b3c08e87f9101a0bf43f3820b1d4238d41bc869d08b61ae474e8802802f008c08e8231003e02d400b90b9104a1e0c42587750f5a070c233811d01560c4c24c8025004612543eb80e1062a075c32383050fde16fc0a1842b108605742e981bd0c5a041c2bb81ad004e1af431886b71092349c3f1442b88a23b7a182c1c3023a056c42181450886027c80d8e291d8d03863eb884b0eea1eb40e1811d0a42119c3ac85df059e0c4c182880502b618d421b88431d4e1b2c36186c50b7a110c04d809d0cee1b043798e1d0e6a1c642ed85dd01c21d542158eb11c9a131c29b86508f071dd400b87ad038620942ef811d0462027c763865f1c3a38d410584850fdd1a861b28c20802f047411885df003e121c24a801701621e443ba86a104920bfc28c807f103201c43d446a18132177c08e87830eea20943fd880505f21fbc1058e350d4202c43328791038e3b1a3fdc11d0156177c1678ea5205e18d432f884b1c3a0bf471a820b0fdd1e0e08e8231013209242ef811d05f20bfc3c1877b0f2b39f43b147838bbe0bfc17c87f3038e02c408e87951cfa1e0a3f9c11d1d8e3adc33287f30e621d1a3fbc4b30ae51fd603390168fcb110c83047e18c66155c15585d91d1a3f523efc09f1d49162e670827319750fee1fd8efb0b16096a3eec1c700e21f6e73187cc8fab01247a547cb805a3e92268c4d114b91b963728fc8803300648a440c38032030a3e4c01922551f1e00c9114829700640a547c580323c420a6c01902991f0e00c8eb28f83006486e406b803201aa3dfc0191ced1ef600c8e108f77006447547b980323b8a3a9c0190ea51ede00c8e24833b00640ce47b5803238523d9c0191bb11e9600c89f68f4700646ed4029803200a224dc01909351e7e74685e08d6f0b74707428d8d8e1b0c35586b705191e6e10f822b17b11e5e5e1822519411e2e67f821d17bd1e161ee878a8cdf0f3c337426d859e09b226cc06909b10eee24583ba8f03128c7c6443983aa10e23bbc4ab22691dc625190028ed3023478440b3803208c408e80b2801f118c0074533838214ca3aec1491dd5188631f8ecc8b5716ac08e45df823a38c42d5c231049115ee2218f06886f18d444e8e950eb50e2621f87a48677044c03c4339987e0994661430780da136c10342d79e7e0c02145c6351e6906fe0568e96823b047422f80b1003e005c03f81e1037e081a125c1cb0c761dc20dfc487091e3cdc276411d823a091c08e8327090e008c24780171bce029414581bf09da0b5c40887690f3e206412587f485af0b5c3b688250ff21e8c413863b013e138486b875e85af0b5c3ba87650eb61ddc28e84e11d050b5e0f182d7100a1e6c404851d0f02027c270833917da087c5e942d7815a206c3d68849013e1882145c2cf0eba0cec3cd82df0fcd06fe3218017004602942438de7064e126401284950f2e37ac16b846f101606fc0d781b30bbe) (ReplayFast.packedGroup 6 0x342e28889388a0713fc2818dec97b33fac7744bab97b233522b2c5651a162eac66a4d479236144448f429186560ca44c08f772142375c3168291104d34de1108ca8974b01246e543b78dae166c1db45659a162e94872455f8aca11d42af4d2f9e5e385c80547e58a2218cc3f24d2d8d921cb46634835906a3032691c08d1a3708ec8544d118b52169c68845438a8617943fb4b8586e60d945c24d118f6e40b43fb4cc78a2214b23c4c2f30a221e24715852c9007200c6634d0f87ae0972685cbfd0e37331c1158d5e858f0b6c17a8a1c82a70b1c164820f02a503f66e180fd07be1c6a5b5cb6b106130ae1138c2a99ff34946cb4caf9836339c1158dac97c312446574a0187a6360a423c4ad1b7d162e5e28be0879736fc1158c2c84db33ac1e58ce4831309b42c5417f831205fc0de417d830e05f40de48458c4e28021ebc0d510890f561eb83d507d6211a67ac6430c7e15ba677c643225933b66378cd304de34ea671c4b709ea178c28c4ccb92ba151c5f3c0d901aa2f9c12c4cc3922a273c07189688a0315cc84c902c89fb13f42804cbfa296164a65ec2f705d6272a658ccb11ad20d946b74cb186d60dc46b14bbd807a2ef2308c6111d7d300601b8c00977b00d401c8bbc903b18f440e4caf89061462653c4d7093503b61b980ec8cb3145c32c47df85d61f7a0a6c1cd0299250617289408eb719043ad4ca5807a3cc2352c4830785003e352800e87b30f64737447b829e39b219ac47b066927261768f0c877f0bac4e440db81b60efa141c281050631ca5b5c3db16d520c6418914096d70f845b54ca1a162258a423c3d3108e369a3e1d0950f8532661568a38992f0aac154892c93ff0aa448e4825904a0a744ff4c9186da358a643c54907fd321615782a511f523c67a4829d055223c263dc0190b5d211606c81bc87af0f5c4228e6907a930962c391448b1f163c316481d8f8a20742f1862c93a740b44e94c238c4a1802190c639064128c63118a3085af0b5c1854c219e760f042e844d79e9e135a60fc4d111752db610e8b6c81e70f4c079495191aa250c176895085bf0b7c4a14c1987821d3a4a0c2d305d6250260bcbfd198e08746874c1384b640aa600c03b17692fe66888bff043a33225f3c31703792f765f3822917ce087c6914b7596ca2f745ba4bf59a1e331c10f8d5e8f171e2c6524bef807a3b925f4c21f04562fb25accbe916b2088c5ae4be9843e08a45b64be7a1f632ca5f0cbe717de08841138cb497bf11fc7394bdd84362e5a508c80707de0a245084bd99a36086c6af4bd18f4a00a40668136979f140c3164bc396822d6c1158b8a9757089c6054ba584522e761158bfc971308ac6b54b7397a60894659498ba1e2262c1128c1293172f2410f8be28b2b044c2ca42d193160b42508c4cd0b29283600d8fc293170bac17b82df142125964b28a2b05c228324b2c2ed05a6285a46ac2e505e20bcc4b240f187da03c23f3c7e711aa0ab44c548d591aa236a1fac3f50c592dc625584af20ce33ea41dc4b30bce296a2e5c2cd0b9620ea5b5c83119312976313861f0b5d173e2e585cf0f91100626784009463141c3e34a018c462802413c827225d280e27a851891ab0a8446a49818a062602500c507105917462e8905493ef16140fe49e98a2e1454416498185820852497d077229a24aa475d0ff1be122f604f894c91771fd41b048b1804202d2429c4d70351213666b8cb904e630d2425c48b1bd520ae66a882b18e121261cd8ede822f383408b484787d20f52422c3d507da0f5a27bc4f70b96126a2c7ced90b1e126a421c9d5123e0a7c500484190f6214415188768d431a8460b836b18351a861b886a0907f20fc671836b19cd20fe1b8836519d90a9e1538a40907b102c458483b8b9e126a41cc549106f3c9c6f548358b363022419c1911bd120c61f183e507be36aa417c4d106bd20b62c8858d09350c6e118811d0636083c15f87a503791406280862c905709bc69e48299992334c1b38cca8bf317e4185411f9e3a060c0bc811e904f0afc0de482593de0a8451448138256204a1fcc06707f1208e04880b4902f205c2d1859f1b3120864108d8706d63602410c36506e2362a354cdb520862e841b38ba8825b04b441086a916e120861b3836916e5207e5d7836b175120763e285ac9033027c4af48179ac2166c6ae4815811a1e7410942a793f20a9c488481382522d42408d0d5170120366bf8d7b07d631c2404c6230c3616b23fec8090ffa257a404c2ed05d625ba3e5c7cb05da0bac4bc47cb94760bdc4b040ed87c6049c81480ed0db6002c32e87ca900b014c6c6411f823e06f2401cd61050e318a400c7c50f6d1ffe2f5902c8ffb0bdc51547fb84fe33823fcc14b03791fce06880288fe305142de8eec8fdf1fbc3f8885101d2213a3f8c0e501ce21a23f7c85d1102038c43747ed829e065208acfe504b204542b147eb8f6a17ea3f4c7a51c011f9e444898111a51f8e8a888f88faf0a9444447179eca41c4777466994620a8c50145638b760a6426684ec8a7312b47e8447d89f641ea1dbc6ff08310e1e3eb8387184608746974387843e08ac5f440f38192059c01985630cd203ca199c4a509e20ccc21385390e2e11f4376864f076d025e1c380968fb32f24668816718691f5e5e78cef044a32ba3d8ccb117a2089467a415782ae))) (q (ReplayFast.packedGroup 6 0x22226d7c0f716e91ace66286b3031639746868d4d843e1d8e1cf8d568d671acc0ff81388d6734fc1008d55198a07fc5bf8ffd18c20ac63b8827b024a1a2c344865b0d661d8c6a68f790512168c1584d6f83fe2dfa64cc3991a912ec66f780ee8d3b16ac02c80110d3a06043404ba399322ec41b88ba299330dcc1bb8dae992f163c1b047678ece35bc64b8c989adf222415789c48bfb177c31e84e909d617f22f6c5670f9117962f685e5205a35ba733c1f50491398e124823d040d27c62fd89f11cc51c3638683489cc720242fd49f18b8a170c3e4414d9092092442484b7096216c40a684831cc6145c1858951102e22244f88dc9050607cc06880fb040d398e0ea8849096e12c42d8814d09060e6c28b846f0616254430e8817207a27c44444d19843a3462484c9090b46167c67c44b99bd60f1a0a6c8490a2e11fc25884b709720e7c12485b1029a081c11b81f503e602c41af88dd0e862dec8ae414d84920e6c1cf814d03360c0c0a7848783a206520a6c48719ca01ec0a64ce5808230f67c2807e829b04bc0a643cd879a0f8c61e43cd99ca0f3461c4e41828a39e26eac0ab0a3e1f726d5c9031df506663a290b3044e08840cc837719652efe2618332971333245c48bfe852b425414a854709352ede7848daa976b2edc5df821f176930065de8c0098f718f417e851518f535d66ea8d67079235d2611c61f184532ae7a68caa900312c44008f749c770fa47d14e2988aa3cca713c8a7013e25b2712c3e1137d02d602c80b496db0dcc5b64e21882e183a4f7c311061a27ba5d3c96b10da259c15b895e96db0d945d347878f0e06660cc822716d926de4db83a69c2f1bd41da4e159cfe2d72165d0fd0d7e0b2a708c5d714ad383e5b983770d6107c626181f09c13104444449bb8b6245142b9426d937609b21b0c4d106c12d8e1b9837116c52dc60418d28827b2dc409e4a0187d22802700cd1719a2087c6bd4ddf89764462165c5df0595158624885608c5708b45ae41a99e9e18ac72081a89bb71ac45f2837516e5176e23f85da8587024c1618fbf1a1d254646a895092b3256472887fc94130b94178895e936b0a741558a088faf1f5c4da4dd9870e0d945f24dd78d622f941b4838699cf2d7c1bb8ce68c370d8c852824485bf188c30d8ce285b30b6416f4cab86c6081a24fc49f1f792df65be8b6504e22eca5f4c22d17a52dce6558b7317d232aa423c1e721b6211a5f8c21f17e1347e10f8d1e870b0e1424d41179df6045a65ec4a10681254665e89509b87027c4bf45918b22448a483d013118d23ce47989069b83135c0fe4db98b463fba61ec3c918790906120882292af190c2d940c981920f4c7a8466992ae19a234ec1b90d39121631984849b6b3bf414147378c861cda3f9c1e50fe5003e01d800e822b151c08a4a3183863a6a41dc62714611fc62f7883a87a3110c3f8433387a20cca1a7c4b3069d1a760d7869c8fc30ba43f04db38c16171c0ac870693e30a0c2ba8dc892af0abc4f84199a1d62d720a5c14b033125060fb824485b30bc44a082d912ad36ae68d862c8a9f03442ba854f04ad34de22f819a8a4f08ec2934cf3982e089c69b49bb87c233ca401c4fb1cce3b0a3fdc1f304910b7e4a082df13751d962b0857502223c9227bc1f31e250a162ce876485070a0c13ccdab04f21fec61b427984f209dc620428390060a0c66b828518690b2e27b82ca9b5709ec13a827d1901363e14a82930c3a432a217c42f1111060e0ea8f3c82f3060c0bc86809b0b017c80c41938202064a6a2c46f036201e2650c1b308dd256e203885e8d373d0434d8e2c85bb178c2f58a5a858f0b1c4bf82dd12b522c63ab90231162040a1fac54907e9321e018803b1699309e6c78d848f0b0dcc1b68d448c53289c53282ef12d510be6d98ca0837b0f5c84541858c520ffa0bdc18502f606f21face57085e0fd43c2454f8a9e3c8a2a6c5c70a99306e0b28c268f0b152472943c7878e1e146d583c91b7118a631186270c52163a5f3cbe704b52f2e66d8c3702ce2f2a503cc8718360aac14e8a069ad300c402890389ac3431c5204c87983627cc1508a38985b167c2d18c2c983722244e282a513612fd601d803116a117f63da85fc905b20b474c4825904a22244d682a513812dd600a9040968f421c4134b45814602843d245d1a15a3ba204ac5d1012a3a123b3c92d0c1e0aac473457b8af621023a2c745168e0dc45a2474586e60ddc60d47438ece1d0c3a24b61940e0a8c51c412d8d5204b410f8b6091e33d244788905053e27ba5acc197073a064a40cc819113127fe5ac8b748dcb2fd485189ff1111077e37281de979f3d8c5e7900897eb42fc5144bab94aa24541578a208ecf35a43b38b8291fb43d46be47c7a17635aa170cbab1ac22fd2169c2d312220b8447e44018802126c3e38c869b4f2e341438b4e9adb15241de4c919a7233241388d6c970b2e146488b828d0f0e5476f42b5856a1a1c0f345438a8637b26d1d05d1811240e5b7890292633c4c4984b9b86ee2e6a6c6c0130205362e0f18d108ea3078c022808d1ec61e943a84d83865626043164d79836638226b7d0210935358e416829892073c4c1ad901d09aa0a621fcc29507f20a4a169c2ed05a6240a65bc82d0529107e1a1841e804b2f5c0128cb69ac3088c1148ca8906320c41f083e318e5) (q (ReplayFast.packedGroup 6 0x9e61f3830683f707ec5a890f718c63d3c63a8c37073e2eec01a869b18fa128c2ef89b3068a39fc368821d04f2378462684b705be13ec35f83ff093619642f584bf188a13446208c770542201a4d9cc750d360dc463e41fb872e1a6c63e8c7506ea01b40fd49ab9eaa3e4c2078fb28d370e5c102820118ea2d446228373186e12bc5a88051091a04ac63141fb986e07ec34d8c4483f72d4461b8ff50db61a3479085df073e2eec10e8c4d1f6e08dc27d801b00423b0c631828304c612dc0fd8c548d372d447d486db17ea1b4c326865d0da21b746f083750a1230047da879320a2170431b8231135634bc34d8bbb07263c5c63c8f7f18991a6e10e869a935726cc36849559412270417589448f731ee44aa8ce10456366a4aac227045a33ea3dccbd7185e08a460a42779e9e1ee2130c27504c209dc619413380f604ca483c8ed05de230a479c8f3120e26ac17789b8920f0bd417389f891e7254c49f82e912a921ae4c380c0854b21ac7ce88f5054a183a435cb611259157e3b886890e4e09ec2ce83eb0bae157a334c66911e6249a200c40110d6241a623c07b00fa00a2620c4a11dcd306e13e8fa2982340842d94bfb97f6437a600c3751dc905a6600816902ce3042600cc1b1b2519ae0e2866a80e701441ba807297f72fec1148d1e97f732b41118cd8862b428418a4bd3a01a14443198e0a8c572cf43158b649783126c3da84f50c010ffe2fa83fe837306dc0dc44cb89fe132a34ecf4f0d390ac601882b08883110472045439ed6150a3decf4f0f792d5e7a78df8905b18fc41641e1808607825a2c2fb1c5d1d7619f8c008483018412040a5808a02941f6c1811e9e1d72007c3ed001d296e2598d10822b12cc08a4315862a360a2e8cf4f0ba1054e2ef815293ef12cc6c545438a8638e2416c5c721851ffe32185b319de27da3dcd0a7042d052e2ef81cd02951d9e0248ddc89ab18dc3198a66880307040e181c510ad0ef67b081e310921ee40d881d103aa0e6c26a85170c7e0e5c1c78db30ffe200c26d8f6109f6078c31186250b86338c2f48401077a03fc1e387c90ece0a0c7ec48038a2e296c8108c7a8fff212464c47b99b2a13560a686be83f7373424d81fb04b50ffe7b087ff0a8e08ec401422197a632cc11090f887fb3464669435f87fe0ff426a835e8ba7087c68e447d90fa027c4a243b19c92439c2834307860e327c6208bfb0762316c646837306e220b21d8cc410ba6316c6468307193e129c1a28e7f0db61b4c32e864d0762327423e87b916ad11f61838c9f188208a4640821f18a201b423e43b18ba608141008b57188e0ec4639447d98c211f22e9cc5b191a00f4620447d9eae2d146394307998a2d5c1838c9d0ba62d5a183c39f1782310462d8c8d06ea0c1c6398e7f043a09e41318c5108fa03aa662cc5b191a310401e8205193a07fc62384c31b7231ca23ec23708f9316e6208397193e0e645fdc22b17812d1613182bb01d526ce2079084905b2d5c1028c9c8f7307fc6398fcb188d174e1cb8c8d06e631cc0958201188e31042e9839b16d5186e4d9861a8eb30464149454f831a180a21dc9ed18461eda18dcff1073a17ea18bc88913720a944e542dd83f620b2042c3e9007602120c9c4b705b901960c98065058b081409c420f879a09ec1318c570792316a0c9c065027201f403281cd026e3b442d88e490376064c107843b0eb20c6c124420f802e2d120c9c14f17f50196032880a81ef005c3dc87c080cb063c7498065058a09240c6818f01f203dc0a78317039a005c059820f03261f02162c14f0a9e0b12032c0f901ee053c18b81cd2236374418c80650166208c1018e491e451eb66e987ac99330924630c237040d2fee66582cc96ff2e941034b478a06362c265c23b099506e60da81b9104d2be65c6827116ed232e29d82710b360f8422d481da1ce2072400c28311111ebe7f282828f3b19148af476383d23c4a359c7c91011149e0d981bb026d13660108013041e1dd21d1c13911950b06256802f1f19078602f807e81d73314075868b0db207846a48ff505820dcc5bf42c181d61a2c36c8cc503c235247fa820506e23552158c373076103ae00b80eb1aaa33141588bfb0456355c2588af9043a089c6868d4309f61afc2f885e92042149c40042b1998a0e646a484af0562350c1cf8d57043e34340468fff18c2400c69f42b1998a08a43b140eb83c235241b881e11a92331401e80eb1a02128c1a286d30c9a3f2c69f41e1998a0e645fd822b072e355a075c0eb046e343466287af01d608dc6868d4d198903ae6b780eb18c208046aa8cc5056234fa0c4c4d906c503ae57c80eb17f6062466282271a860874686822b1aae13ec7db824905820afc17c832906563fac5a3811110a50626662822b043a355c7618d0c81d7078435983a30312350c5ec8c6101d605a41ce8d5083132f640c443a38d6637240af8cc50d66350c0758177102a1e72075c1ff16fe08046aa8c6101d6049469f41e18d6608046aa812103c231840c483a302be35bc075ccc50072128c79080eb0d16002c32d807506ea32621d1c6b303c206241008d55198a07fc5bf8f210d161b647d48d49008e0e8c6f48d57043e34320f0c6b31a86080466281e11cba1e7610d8d0c83c336bc0228d5503c22be40e6817700ca1e740148089063216c46da8d3f0b46) (ReplayFast.packedGroup 6 0x1dac578caf116451dae223827907c211941b2876b0dae1bfc20c859f16012bc6233903b153e0dcc5214ae584562b5a55fc3e104f10ede1f083b6893f175424f4aa995da2a868868b10933b2b9c1018a94931b078c576821d15ad111e4ce8397073e09e40a6839b088e12ac1f0899b157226344d8cfad15491afe232859b06e2106437e8cbc888f05342318ab1162a0f7487986ef0e1e111c2ea8ad70d7e087457649a1a0020d4a4cec397071e0e7c13c8ab5162226741cd8b24933b267456d85d5029a1afc10e8af0876f11941db499f88c643a24c6c6d10dae1b74387910d131a2aa42ea86be933b118c3bb83e71d71266e87986e920610ede1b883b70ed5266655d82051519263e32180e0931b118c223498586ce3dc213ccae504f22ce44c68aa1072e2c6c1c78b2b073e2afc1b98984931b09e459c90f716362b944c68b2b07360e7c59a8abf21e61b7436883db0341263613c838f16712616257910e84f309e45724833894e0d1213cc98504f21a1436e91011065261e233846500a60da41a94279895209e40228b03060d26161158abe90670e44595427988ce118c10f822907222bd45868b2b1bd20e640c5883309e2057c58d8b3506f609e488945959c8a3bdc0ea86430862202a18ac215062a2d4424484910222165249dd04b19d523d62d1898a832f053c17c819691b31dfc84d900a90e70814410420f99060dac64441cd841e1e8207cc01701f204bc0e64845908a0dc45b64845908a0db41b58b9e908b2e6c6cf448f891e23644228873131a0aa44c246cd8d9a2272473cd2d05152116422898d10e721cc18989a090e7266443980ad091e23644c784e7133a18cc4c3484590e6123c46c81c7108a0c7c3658665131e01c46fe8998908b0b944c2448fa2aa26844ce848f101610f4321898f10e61444058893b073a027c17b8e13108a1cc426d8cc6908b16cc1ca839b0e8a453c83247b58652214a247c48f10e6266405687b5133a147418980b113423bcc49d47b5933e1ed44c747ff8fea3f0a3dac98d133221cc4ce84e1081638fc4cd806d1c3114961bc860a8997132c47a829d11cd132e15482a31361123e46c899f082e263a180c9e11fda2a0a152c4f70549090e11f82488423123c10885250bea30dc00b846108ba0c4c31f846f071606bc0d88de7002a0b5c2a3895d0ae221142d982010b7508462928f53091e149461b8017062618fc26582430c7e28242f384d708c2379c008849b0ae20c0452d82110ffd132e2f382070fe226dc2658a5a891f30dc22e863f091e0e5c30085c50b9208640098de6891f1ed422e83130c7e0924247862519420912247c45d0c7e123a3dac525186e005c22e83130c7e092411f81f714121ed432c860098af098c13e80ea8a4b30dc00b845d062618fc1cb86030bf61fac1248de700263c24650852498632ed4112822b1861211e3898846884f3334667842719a13156292824898a3117431f90ca909b11f4626415b909a056c183826f01d5056e138815a989b21f44e089d122062732622d15d050e312c4a0c21d177114962928940983f07fc60f4c378a2e117431f84bb0bf61724301846106260c0260fce9900fd30467a78c1090073d3c4014bc19e9e2f025a3cf4f168d03de7a780f6903b3d3c40e443b9e9e10ea0c9cf4f032505e67a78178982b3d3c85345e59e9e1792600cf4f192d0a467a78290976f3d3c5db43619e9e0d82161cf4f05850fd67a783f482f73d3c0bd48b19e9e22c20decf4f03792fd67a78d6c94b73d3c52d4bd19e9e343a4fbcf4f13ed140e7a7850287af3d3c1eb417f9e9e05fa501cf4f140520de7a7883682fb3d3c0be44fd9e9e13f22c7cf4f0b1d209e7a7882697773d3c60f4b919e9e2f423f8cf4f0fe122ee7a788ba823f3d3c08f482f9e9e20ba429cf4f10a510c67a784308f233d3c3c846599e9e19623facf4f0fe913467a784d089eb3d3c27a4b619e9e41a25a8cf4f225d04067a781008f1f3d3c3c74a139e9e42b2504cf4f205927e67a78da093a73d3c81146b59e9e1ad24dccf4f1bed26de7a7902093673d3c76b49ab9e9e3c9a340cf4f0d011ede7a787b690733d3c6f640cd9e9e0332316cf4f0c59201e7a788388ff30fec7f1427987d209e2390c8a314a6284c4b48ebd131d15267a790990a911be61b383868d3f312c1378d088d37098c13d8c5d18ae0d9c62c465584c609ec62e457d84fa0c1a295d009136d140604f896a89cf071c76044c980261be21ffc0411bc501961858065060507367a781cd0ff10ace7a7813900fa2f420fdcf4f0a01042e7a784b10b52169c27484f50032280a054c0a906da0d945c740a99b020dcc5c84077986e01cc63a81fb18fe0e641158bba80e701cc5a881ff00ed015e2648057007a076c253832f1fea2fbc6208e7f0da2143410f864b1bc21a0c39083571f92201c71a82a1049e042c34f857c80ef01cc5a88077015230dc01e8c4503f631fc2538c63068a07ec63f84a70da619347b940a980e62d441b88077840a31f2039cc37006207ec63f84a707fe31f41ba822b043e31347d486d10db61b4c3258de10caa197432689ab18ee01dc6228bef00e63ed42e080ab1c5a071c75a80be80ef07ec63f82371ef20a24631812b0b46139c159807500ee14ac0548ea487ff0dcc0fd8c7f094e318c09582011ad2311216fcf4f13a5))))) (q (q (q (ReplayFast.packedGroup 6 0x69c07b804b08c62c94566853f02ce112438786d71f5a2b6a171c45105c6119c2318a6a8a7f069c07b83e315990b8e0d380f70096094c1718acd21e60f2436e8acf07361b442a283c315aa3d747d8801d15a63f0c56544f5834e012c56a8167166510ce1ed8ad085c70f8c07b40cb8dee032a0d3c25308ce118c23282e303aa069c7a18a731f2236542b741a784a60b8c0ea81a70a8a394c22b87950add069e27a82e301be114474280b11f7210cc0d386231c89115e2c3859485c7119c231845708a20b8a22bc25319ea115a171c923148e104c53541a784a6154c3098467034e068c306846514d225cc53a82e3143113d61c6825319ea13d472c80fe89eb094c1c68cf51e6512563ab80b11f09121e67a842d0ade202c22bcf3301fd10b62308e5b01fd0b8e1718e9e832b15147c140f7809603dc1c5839704a6377c22b8395032a10b4115844d95be1dac56d442d96661dac594419587be14fa0b5c251092a042c69540f78096094c2168b15032a2c5c259820115ce03dc58890f30dde1bac38786df06b22c3c26784ed15ae16a42d3822b163205ac27a9128888f094c25984ed0b52169c10284fd152a0db424d8a5b161e151464940f7871e03da0b5c25308c617542fa844d02d62c120cac19501ee012a0cac19506ee2a541b58b0f0096094c02f8d85131a111c87e903288b3453c2d94447896e17ac28a85e3180110b6216839b163110b6572804a82a311540a88486832b10b422c8ac9009606542a18b1502ce111a2a1c46708c61144523419588be10b40ca4459885a150c21e8459032b07440ca81510be7119c2318a468a870e540258adf072e08ac599445980960e5c1ca8459088e059c29fcb0d166511661cb845795aa08ac560444788ce259a216c2530096377c56b822b044e087458c8b0506aa2bb213cc3590d7e267207bcae51631036e7b886bf1539012e12982791546012c6ef8ab0809703dc55980db15e6012c13c8aa304a60f6c1e48ab9156e3d0c22c80fe81ef09e4551825301ee1b84376844707b60f2455c842d156d111e07b864b0da20d9422340f786ca0d644c38f71154e03dc546404b88ce1194090804b15720f6c22b8ab306ca20b43cc8471223a1bea22bc04b15720f6c090846501b61e6437f86d7088f329455240db86e20dcc55d903b1519012e025837106e62662025c46308ca012c55d84a101b61bec37f86dd0dea1b5c2238ab707920d1c00283b4888f09e45518253085b15142168ab522020e6c55e40db84a609e4551812108ca106c21083c90b2e2adc7a184570add012e06d8ab30242094c23284b3099e012c38084210773165c276404b81b62acc090868d088e2a34018868d0cba09e4551825300ea012c80c83b8888f036c55982791546094c6c283b9955a150c5528aaf04ea3eaa06dc12106ca0ee454680db0df6192c1ac8f71154e03de1018aba81b709e4551812107722a34556813100820d941a68253002e119420d84210792165c2d18ab71576253c2a280d301b612cc77b86b5085a17cc07b809110750ee61b280310dce261a065c53f01960ee21dbc37109420d1a13cc27915720f7c1db8ab1088e2aec371c37115e5111e10283b7156209e455c83df01be11945468373024e293c0c18914876f09e455c83df04a63d4c25d8a8d0dc62acc6f3801115e60ddc7e18aba84f309e41ca8ab084f30f8c1ca8ab100760e6c1c68abd094a2ad2129c781076e094c223870d157a09e41ca838b1572442c55a47818e1a0edc1298279072a0f7455c470d87320eda371c465024e0db437186bf88ce119483643b784f20edc35f870d07ba2c52386cabf0d7f1afc1db82790f0212ac0188b0313620d2438686db0d1a0b024d8c3b70f021afc01889b1088e2bd4599470d84f2111c3868b009607111c13c8adf0e1a2b8a3c0c279088e2c641db8b1522162c44129839115611afe1db8253088e09e435f8ab116322c543c0910b07222c423c0c6bf076e1e0458a46bf84f20f8435f4a7180b601641f646bf94e20edc22386bf16662b7c01e8af5894a2aa61c88b248d7f111c13c86bf15c6306c58046bf84f212ac882870d0d7e1c3c01e86d706820d945708a9120762b62538c279076e094c55c83e7136200f4552470d89561c324d8c2790956094c2238abd15721c3638691049343023c0468aa8933700c401d8a8e905b119c232836508361bec37f864b0dae2682252cfe922010ede1298447073a0e3455e8ab1156a440436e86d1157e26c2129cb0304a609e41db882d071a12944cd8a7095e7119c521482d806e12941a48b1b0dad08961128af284a70edc129882d071629c61158ada905b094c5888b03076e111c13c846715ea2c542eb822515da3f9c4168a7095eb094c57a47a98f522bda129cb0304f20edc23382530dde1c3c8828b23162a119c231845114d52c8e1ca846704a61bbc58dc70f220a2c32581c3b70f022c0c586c22b15bd2c0e1db827907c20e545724af5871a2c424cfca9b040a2cba1acc46708ca0d623c0c3dd04f11dae041846708c642d44cf43b7888e0edc58c876b088e09e41ee8af48ed7111c1db8b1907162ca458184b5166e2b8c3c0876b0d091e0601a844704f21e045804b038106111c1db8b1908ce118c1be86ef0e1e446456a899f15eb0e54599476b8dba43ca1dbc44704f200dc1f083b7166e) (q (ReplayFast.packedGroup 6 0x6000867e82cb000433e4159800206b20a8c0010ca503de000874c81b7000438c40cb8bde179c31640c58c7a27c2047c05b1e0502262e381588097062c2a7402d8fbe06941df400586be0d72001c4b31412126a000c005000600ec1f1802d06e61194093841b0dfe1b5c1a384a70002012c1cf8ae2805b00040168a90800302240168001000600141f1825308ca12bc0478a9d152604a400485972006444420e408f800600141f18373024e069a044c0030112049c0168129152500b6016820500960004006812115c20226001800507c600ec23283711fb60eda016c04b072208140258001000600141f1803b001a04840d38371164e12941cf8b3680030004044802d152e00141b88205164102260008003000a0f8c01d846515fa04a41a1841a805b0004001800507c60dcc09381a715b10016000804b000a05440168a950006081456b8afb162e023c3b8402d82a2000c0258253005a022458b84b3099e2b5c0658afb04f60e7c5a3801716322bb486d8685018a1b742238aa081970024129408982a22b5c0a8800306ee438c589804b018a02241cf8b18818b054400181270d16196c2e08b6f15cd023e34286dd02c9022610f8f2115da0a0413787a91609000e025825300060224564808b89763fca044c0030112012c0c0825303aa03da044c003018a012c06d80170112022c0bb87f50f7d022e00180db002e012c02280890f4a1742044c04b04a60224047808b06321ad46e9894f031a0e844d08b1301962bda0c6c46708c6119421a8a7281b7094c06d80f79bbe012c0228f4b1f9a2c4c57b80cb02c9036e0258253031a121a062c001009600161cc8b0e8007000402582530006151400280451ca6031407b8a1301b6044c1fb8b07031642da07bc04b008a005c06984950051036e02582530a8a394c000808d14260fdc56c821b15dd03160ea81d1216d00160028a8f06e603140008acb0006119c2318a47148610cc235846908610316233846514890016002820515a500160258005073a10ca002c37100960004565800d0242069c56040038002012c231846500062b3c56583c9018a003409080db15a60dc40d1841b000a385c37d40db800240ec56540c580062b3c4cd8a8f06e6068c0958ac6801b017c7bd400989663e6a001c0090006048402583c90405002612980090966000c0d58373024203dc0008465194a1b4436b86dd0dea1bfc38784190b2e00347cd8b1e801b119c2318465076a0ecc00680c508f214d41c1804b04a6118c2ee90931cea057c2ea844b1551002600181ab06e6048407b80090096118c2328b2f0792329436886f501b506ae00480f7000604840d580010096089454e8a971f86006c171422580023c0c02f8279163d000e07b800900060dcc112899f04f200f40258391073e2a642528a9e85c7019c03180a484f3005c025804516ae0004025846708c611941c88fad0da21b7437a83b5001a03141be802900be2c72112c373001206ae1e4899e800703dc01e804b0346000c0d3c4651fb632920d1c4650792068c20d40f7801200042328ae115b22b7426783c9040a2a4401883730346106c20c81210b2e03dc7ba864f15c61b5c3a041a388c6119437d86ff0dea1b5c1d98475068d00261b8800915ba0f245794009807a00241b884a108ca04841a286d70dfe106c21083c90b462bfa004c0090096002e022869d00fd00261b8804b08c611940048a9b07922a4465286d10dae1bd437f83b5083603140908ff880130dc42508465006200241a386d10dae1bd437f841b0242002c07bc04b08c6119456e80db876a03147fc400b894200c41a386d30c9a1b5c38786d10dea012c04c861708c6068c0d5860d08ca036c1da83b30016031423b8f8b227e424c7ad84e302be37fc22482291615036e0258ffd161208a40d3400980960f24001c3db073a2cb2000c00102a20d3400488450006036a004c00104f203dc112800884f300244c2822586ca000a101c3db0bba2cb2001c009009608941ce8391000503de1ac81ff15d500260008151162e0dac7b886e10dda0592000c1510002059437586df01ed00060258391073a089400083650007192c36880090dc21bb42338463000611cc1bd400996522c9425383db06810006025839108ce118c232898706b20d941a983510012000423883450da21b741be8a9904062ba2112c39f0095069e025839f16610596025839f07222c648808b1082a30e6402540f786b22b9c07b8f7104f22c5a07bc36d06d62a541018b1680970b8c1c681a701ee0544025837106ca0dcc5698acb20762a3a025c5f3034e054422682e301ee012c0b28ad3071e2b5472186d10c96089429f8aca844b094c0d3815102ca2b4c25982e3064e448426783bb0709059607b844d0dc5054676f844d034e03dc025861708ce08940a88af312e228b40b28a6c844b13d476f82e301ee012c30b846708c63f9c5238a2f14ee08940b2c16506e23a0a112c44d01ee012c72186d70e1e118c22482248a870a8c3b744f58a8613d41c782e289eb113402580f7006e118c5998b3709ea447c1db4543889a0b8c07b8463071e2ccc27a84490e1e1b5c367836515e114fe4c38359151e080c561444d834e10cc07b42e3834e03dc171844d08670f8c219444d80960b8c29f90f30dba1b440d380f71f5a1134560453f85c6) (ReplayFast.packedGroup 6 0x2fcc0ae8bff181a12ac7a38835040a0d7a078cbff1f5a2f22007c4f3010e301c6068bff155600c46fa86d10db61b5c36e87270702203c2128c0501ba2fcc0638273001e03c210dcbc9096e0e3c60184f3010e0e6c1cb8c0717fe086c257803d17fa0f6c1a486d10dba0e044078425180a3d0c0188419009e2fca20cc03d095e0f6c75d43f38c6a1d2c6a743eb83a22d621e9c1431dfd088687c82210436089c5f643bf8bbe3974046817703021fcc0148815047203320bdc8170b6220020a5cf531e8a16c41cc8f451ea6010c511814b050622243dc85650b3a33fa0a5c0431ea63d140a588170b62040c0688ef88297177c0a5818102ee028434087bf0015052e021817b00f60e540a5417b811e010c03f805902f63d147a980431bce120c6e78c3d0eca205c2d88ef8809b013481343bb80ee431413d826519750ede67f83b5185633da1dac22917d10ac603d8b908467147c05588f91d6a08ca027c547034e15ca026c6db0cba0ac2000c04d009e00021c1c1d307060ece2938cca8753008426c825c874b03fc01880e581ca330a1c9c0ff202200c21c2c56f20fe0c1a05ac0170f7602d21becf4d17090d7e5a08bc917fe0dcc712434195f22d6a196ca7f028a0efa193c03d190d00e601d8039208d0b7633384e6857f30c45da8c3f043a313a127c93514c601c445f4055850e0b8c02a41f18492080429141ed96ea37a43ba40f79272236c73e890081e702ac0608e55075103be3cd878a8197032c0778399179103be1ca839901de00c40658c07180a0f4c1938f5300a903be01880cb03fe3d1487b8f5300aa03bc07986890e4e0e6460383eb0bae131c5f980dd07823c4c35b40f3850e00e442340efa1ee0e6460540cb9e8a43dc0188f5300aa0e54065822b101a0a1c0198d7d1af61c4c1be81670d160dac3368d7101de04840f040cb872a43dc66a838b01963d4c02a8099006233443ec8ccd07d6175c041834b090603cc7cb83c3084a34a4385844e81e7026435c821112f1032e7a980cb03fe3d1402a8395071603cc1158cd119a6328c66681db177d03ce1158cce819700c47a9805521ee35dc1ca838b1af635cc079828719a9015666b8399181a457411580931afd00c602a8bb9073a00c45dc8055986a08ac0658c7080630e7c02a8c6f073231c40188c3480ab31b41cc8c6507b631c41b882dd057e165c2d08599065a137463885290a1a30d41cc8c6518e2129c1a086d11bc20cbc56281d90452087c4df868318c6312c16a8c530a7a093c07b86a306be310c0f881ed00aa08ca1afc08d0d1e08dc2b68213168a0922196c3db094e0dc41a086d50e4a0e4463484f10a26175461a821f17de312c621856d0d1d0afe1cc8c6d18ca0cb426d8e4918e20f6c253837106821b4c3268c350f26310c114821f18c6312c04682370426092431782bf228e1ed2196c39918da31941ed909c85bb136c18385b11f1100c61148c63006208145a741cf802e11fc24482dc819708740498c4a80630cb40e78c4b06be319401884af068a1b440e78c4b019639fc0ad8c45074a31b436e839318d23db4407842501ba31aa0e7c0cb065a073c0498c7086ab0aec0ad432d86e631920e7c22b039e2ee2065c32d06aa032a196cc4b065a25021afc21f18e10cb61cf835e819731c463280310402310c1b9883304561b445dc864b1bc202343b48d1b107200240658c670a82284470341cf986a319473f821f065a312a0cbc1cf032d0cb6141815b05ab0aec804808d0922069412e8bd1002a0b52179c037006200f459e4215842a0b8c6d3421596b6407c5a640e5870a039446440c5802e03120fcc1f90eb1078e2e78e48835740341798e2b1e5506760d783f2812706ac27d8093029a1462049cf150126092427d82150c82067489241ab877a13ec0a685190736078c31f81aa83c713ec0a685190e0e396c81b41ab847605342e481e309f6163c31687c5073606aa0cec5c909f6078c15d832d049208ec316839b0bfe12dc0ce432d8576172419683a1873617fa196c2bb065a06c427d81e3096e151c32c8d63048e3c54010895c81cb039407488e2870b039407389448707074c768437d8b3600e414385391da61a2423b87271ed10dee4ea851113a10d7e61a8c71043e312a065c0cb0add0d661ac837306e22eba1accdad06ee2e821a9cb6319cd0d467a985b0868f2d2459e822916850d0e3c28b78805f00bc5a94327807214e4345866d0d0a1bd41438739224e110c6f942fda06e00fc7bd82fba09e1c4434042e384f615f213cc1d50631094e25590d2844b06343c78021034a0f5a101c08d1e15069e2f38203034e17bc69385470ad207943dd824905f6451c1008114834f17dc2f385f5040638342a390350b263d7c112856904b600546f38dd301fa17bc00e8361057611840d38f971bb21ac44518969122a027c0938bb4844b17dc2f78e588407151c2b882031ebe0bec15d85f71c1a374c2fa84bb034e03f4503898a840717dc2f781ad9b5606ae72c8916834f151c23081a716ea096c17d82490ff63f8c0d58f0b007e13643138c1e8357069c17d82490a8e11845ba825b0ff63f8c15d85f71b8a0e4430580dd0bde179c4178f290bde179c2c885f703ca11bc6e381b30a46006448b41a78a8e11845ba825c834b08e410941a385fa18b208ec231023a1eea0c6c23b2141))) (q (ReplayFast.packedGroup 6 0x27845418313146e18e415582db1cb6093216dc28d12ea22d421e845306590a361468a5307f6105c541428d816224aa0b8c8b5038605c433a86631d8e0212126c0ff125e00c2084c143055207141738109049a0a3419186070c120cdc16d441d913628dc26d8a21145a147405684350c1e107420684e71466197c33286f10e62402c6f2834d1476314403c443583aa10d46ca8a3a886b02b428e84db1bca1cc437982051d02386451944338162378a218c7d501621d9a214c821206642ca1b0c05f06c1109e16c85c912a10e162ea8384884b12d47cd4369842a0b8c49d827f18760da461c44218b8a170c359437f8c7a17f4214434581fe1fbc01842af9ede38f445d41938ba635fa085c4b302160d3c2d385a91405042e0c985f50bbe042a152c2af14590306060806d04460a94247851f140e02ac20e83450ec60dfa20eca3914421f7430742a5854a0d1451c8e2114410d161a2892d14fa103452a4345855e24542058928844722dc42e82af1135030650380c1114622dc4818efb107903061a281cb00da18ec20e80c10cc61b2474486650e62197c70e8421091e38b41118f4088430d140e5806d0c76107406086630d923a2416780170162281c088903f0f9611744f489ec883b02c403680ad0ebe25c21a2c89b068a02b45164345913602c44b081c300da28b451c8a210a3a1f6a12ec0df0271095e20a8a56843b00941158bf082cf3e5c781817901f500f601e8395007a3d146df821d06d636dc6bf81e102420d146178cfb1b7a095c18382e30ee20f7c0b38bb084af00f47a28dbf043a0dac6db8e032231087667d8345185e00d401e8f451b7e010c6bf8f2d03fe341c84b87b9043a0b8c62b8d3501a20aec12e82c30122095c2c689b9202a01fa1a2c399007b36c401e8371083900f667d8db1007a04f41a286d30c9a08140ff8d7f1b7e3dcc683441d840a36fa1fac81310210f4e2678f7484cb034478d80b10205056e21c83f481d7056c075827d04c90f0e6858934810b091c24740838106021213cce3d1af209e21dac415091d001e261800718810bce3d882f3043e08ac5f54317862e358414e82ab14150bd61da8d2485b70b6c1e9402385ea008a099c10f02650a462c28c1084e708dc14840d781ae09ca0d2c013078500ce3ae8032812302440d2402f807a00ba0dcc1af03710b0e0db82c28837052c5008c2688330b3c4ac43fd89661792161c1af05850fde0568a6c86ab0d54141426584ce09fc61940eb860e03ac132815a84e70fdc4258e1e82bb057462b827317ad0fa634d883e87cf184487743cf8af2036a0cfceaf033e1eaa1e2c8f516e50d1e1a3862b0456089c5cb43c3804202343ba43b987c600c21c0c0310502357a039c27b04ea01ca1afc27f04fa30fa1a4c03f0406401453883be865f074422f8e4a85430cbc4fa89c7054228fa197c9b50fad0bee0e281cb10d10bce614821d1a6109ce1338bc684a3190c27588390d59086e1ee8e1080570bcc7d78b5f00562f320eec01703b9068e31e81a2811f04bc04740f980fe26e407c80cf0205079623f848b0b0a26ea0eec4e914b506863ae803316763d143ae803306a22cea019cbbd179a00cc61c4195898231020a6cfff002e3c2c01f87e905f903c65c582290e062e04078814d169e0e645c1816b87c63e8a0a6c703171608a48028b8081e30b545bb826f200a00c206ec1cb07e5031e3168e4913ee16ba043c5890f8502162a483c2810741e44d540378036004417d400f801e33cc4c58087001e0e5c5fc80c7043a345c01b915d04a206541c784ef1aea345468981a10dd23e5201bc98b010a0e5c5fc800f010e031c10e8d17095e00dc1f387770da21b7406e83fd01e213bc24884f91a26020c7ca83811a2a10941e283ef06e2166c88440f18eee1b4c32686d70e4e0f9c10e814d11960dc42cd80f10a3234243c985e90be207946538cfc81bb0e3c68980830eee1b5c39386d10dba0f9c06e8d151f2a19bc2778d09225207942f485f1100503761c78d130dba05ac277849107020374212853b078a086c684416b896244a42ea85e90be2131c4db908d1a110376258838f1a261b7425781d9065e0e043418425097e0ee4257845b0aba09c42ea8d0917c2086c71140c7931602141cb8bf9065e021c0078ca919a20e3c66684f3018e0374667819522ba12ac3bb86d10dba3db4212816b03ba122c24c8be118f613b20eec19501a632a40ee83c5043632e46fd853b0d0612fc27680e1167e0cac2f88c12843715d408b8f1300d23f0a0b5cccd19521ddc36886dd1eda109436b872707ce12ac01b83fd12120dc407883c507de4422078c535093e2f8206ec037079e203c36e86d10692094c250816b22b9031e666808719a2003c4c5839717f232a424184b722ba1ddc36886dd1eda109472b8426810b262c1cb80311316021c0078bf901ba12bc10e8d1707d240c436d868d010a14e48ae40858062087468b8167096e013c68480c704de021206ec98b01e20372042c085094205ae0b583fc81bb2fe4007808719a232a4328803113164574129872f0da232e436e838f199a3db421280dd084d03c612884911f05021e1cd898a801f262c1cd898b17c60e5c5ff821b181a301c1f3838f1806021c279800f01e21b4436b87270dba0e04139880f084a30142a88e230aea045c5b78f1284e7) (q (ReplayFast.packedGroup 6 0x1db2030c119073e021c6cb80610732361a030c33f21660182043c00b076e002c04342218a6e3372030ccdd1cfe01845ee4119876e021e049822080c30bd40468cdd077e01146ae826304fa35046cc87f31ba6046472e80a508c239c403080870ad90efe66e807704f635721ddc045077d0de63d7826086eb33045fb822b1aa50c560e98314844b0aec112435196d6281a1a5cb7306d60e1a1a0cbe506e22dca158c07d03aa0ac2079c37901e5002e00580b116ae3c2a19ec4bb1e1d0996024826486733b1c330867302e20bdc222817301d22742161c4d514ca18c453142ab814e09220a3cdeb028d041648288591236244c6a382b6814f1b940588955104a1b9427b81d5016207cc73283c1207a189c19c82c31e3e029c0db810505560cf452541059132289c4af8819143e288419a851d1de602fc5158661020a19cc7198a24858720943728e65058608e418c433d8556229c5318e2722050ce637280b11099097612e8172866f121450f43358386072c4af433183960a2c7438dfc865b0cf46d483751b3909ae45e888684c30eec1308031050209ac65c432387c2108a173cddf0092372c2d8405580aa00c2169c2d30b62377c25d834b02710b4e25a911902723d141a8415982860562162cc9106e60d0214ec601084e01da14accef0b12000c79c428d844e08ac645873f1b120f246c841479b761a9c115826c81df1e2c077879680a713c42608331093a1a0c02983310dba192419a81471a5109de2198fdc83f716d46d78ffc83bf15942d183b683bb1a946f3415386723352097c22b105604ae13d826318bd04560988d94820718f414640cf8ade02d605880b50082040c01087570e0a374c098812f0ba2005c08a40b58162010408180210262274c00b85670ad202d406785e30345033e0588131025e17443828dd30082274c08180cf0b163944048411589021d542c582770432078c0a9410b8e9e007a066c0cd1286230c151893e819b0334463829d11890336154829f12a5013e4ad88648013147c0ef40038006042c25984ed099a44f40278009019a0d3c48b862120dd013e00187f1069d000e00b800309d208142d385a9019a12cc08a824905ce0fec0274115848e3b7c71885f703f5031e358812b1315013e185895101fe0fd2001c00309d2169c25983fb009e432400b824905ce0c2a027c3fb009e3b7c18580170216169c2d485ed042213f41d3404f87f60b3c08585a9019a12cc2a984db087a1cfc2fb839508d611440d0804f03ba146c08a8401018e0a5416289371d062342162c63507e60c9449988611d52248a14ac90d1222183c4858de51c56391a08ac597063a091c00f8083191607341e687a109520ad2063c91f12320fcc4824003800613a408584b30902177c22e843a8007045416285df1c62031c27482010b4e16a406684b30aa6136c2f687c9052a000c2a3851b06460cb44888de50e561cd419b82d308f641d219bc60f1c62391c1dd890b1c5203fa196c63b053a14c447d873305d21b32191c8ed11ce238208ac0c71c6213a410085a7019a12cc08a82950af504560638e31040203342bd85030966158c89c81b51d9e0452162c0c71c6213a410080cd0b4e12cc47b856322720a540da81150a063b3a063c4e90216169c2d482e10aca348c06340cd858a0c1416280cd06461aec8574323819a0c8c69585c510710c8e066801707fa396a066c2051c7a02c4100834f223603341968322819b08041a7911b1ba613a42d385a91af238f405880170966074c71880cd0612172c6c68bb6865b18940858dd306160b240c6858a86470d3c2d48a090fed0c160588daf1b890c0605882d685cf159c08e87b6807300e461c42db82160b6c5c540f196b603c45e142db96b60b6c16ec22b16810b6e08580f116b508d61ce8b8682db0e641cb8bc2815f12e41e380d316d5025605b816c803f0fec057896902e20c7400f860f0626025411a87ef00e2071c1238f01091d02be0b8831d003e183c1898095046a1fbc0e380e3015d08d64bc80e313c5025600f8313063a183c71882cf012a25e445c8247091e02ac04f830114ad025600f831d0c1e05c404a886f048e123c055896905ba1d1a04ac171003e0c7430781c1012a2204057c09f090a275a04ac31d003e183c71880ff00620c4c14f8247091e0c2404a8891046a02bc455423582e2144418e801f0c1e18cc3a382350e6207a433b91391e26008c1e0909f116502560b882471d5a123a00fc6bb003e02c474981d30c8a091c04a8978851b29742d78b3f0346398200fc0851d26202c14682cf087a0c4c2288a8111720514055801e851b057c74981d30c8a091c04ac48f02e21444405839b087a1c1416782310a3e1d1c5e9872b0b6e16f439a82910bc2154c07085b11e720abc10283950b06417c09c8d790aea20dc390809514a105c616d828d12ea22d404f81c313c20bc4182880b087a384c3658171146e0b9c18f4171851a0b6c182880b087a25d44f082f1116a027c0b8814508a229fa182c28d12ea278417888b5013e24ac497824d05ce28dc123848f0156294c180c071017302e43308673060a05ca173c2db05520a74495870514090b6e146897505b60bdc54186310baa22d404f81c305ce28dc18083d1085629fa173c2db051a25d445a809f03860a2c365866507ee02fa16dca85051a) (ReplayFast.packedGroup 6 0x942079c259047e007c2b38569023a05c424781c5113628b40e180ab01e602fc518865f028605143788a0f146a2774229852481e7159c2b4801f038a226c516825903860474247801501321aec307845d042228841d3807101e5071612c823f0ace15a408e8171091e11840e28e8b0d961b0c33b8e1d04b622ac71a82090d7603fc3f7807702de39ac0d3813f1e7e225212dc259047e05c474586cb013e384a12cc23f003e05c4230886f12c209464b8881b12d108fe113801f08c208fc1728960847f0bc4113c01f08c225244e282eb044d05562c3815506b9089e00f8086839f188c31e822680af0d9c02b40f98a4e03e208fc0b1023d00160dd800481cf072c073404b802a012a0d9c03d176506b61be8844830b03443d64133829621ca07cc1330565018e02080f8800b018c00240d9891e3ac451640938f96021a045c51d1141021e4e781711102275c40d89c4803b024c0074015802a00742588201109209241028087192a34ac15883bd1a41021e59f8a5d04a213ec29181b30115005600a88490491005600e801501b2021c6e480eb02ce02c4424830b0bf2396a043c093003a16c406c8849010e008c4e080a710fa072c03690bd0d9619946fe89cc810f021c1cf800e810f007406c85b1111221241cb8015030a0e6c6c7835111ba0a84058811509c20c2c043418583fe036600e85b1002a0e5c1038c61048e07cc06c8ba306a60e7c3a2817b1112061446e8117033106162cd8d1882f7315c16240d9840e07a400e85b1002a008c41280d91b9203ac08b8ffd001d045e71e830081b316c44128889138221f44d681cb217a1b1c355828f11c638f4058841905ae205a00ec8490eaa17d400a83970bc617ac23084b70a2a0f041d6801d05b20364155882109a210a206cc7550bc617d42308015003a0b6404985f5073e305a00ec2c9035e365200ac01d035a005412d8be1035a005412d895d0a963ce424184911c1a365431f81b1030a245a00ec1ad002a096c0ea8d9517c1005600a801d047e03645f0863f1365036600a801d03ee036428b8515061d03660d68259003a005411e83d7048e080406c80d103a20c2c4a882cb096e05ea00ec1ad002a007412481fd1f02122c0e790fc802b005451180d101aa0c9c09c801d035a383410383d3022e0fcc5c283a507f6245a1e9c3d30b263d321f9c0d101aa0c9c09c81ad1c1a05a43a7884902310c9e72f8f96839f0e6c32c875a835b06b40e78cef08da36ac48b8279016204441ff8136835b073c677839b0359073e14a8f75039e0f4c08b89168563365489442a9985a20d214fc8410af60aa414f888c8093012466c4039918222e420888a8805f0c9c0178038802f005c15843df802e311a081c01702050f4600b84208347005c0d14251802e09420f1c01703c50f2600b86ac8567005c15943c1802e200a1dfc0171781055e00b8156875b005c40e43a3802e1faa1c4c017196d061600b818486cb005c5c84019802e0062061c01701850d7600b87c48673005c3e04335802e1eca188c0170f4500a600b8028861f005c24d42f592a2109c30042c38f3e3f52152d00909fe2f3a0c9c19319ad089e00185b283cf418c0f3422188be0e920cdca6f054a24820acc30f02b1054e0cd898e825720ac0958152843b377c065420f841e0d941b88c8e8437243c2068a3c83831dec1ae408b873622b2039c07304360d1a039c08b07322e3c5ae8073044d022e04581c117b1022e110839f172e022c10e8061170211842d180230a22299a138c5110045089e10e8399171e42cc70a407380e62e02045c08b16b9088610e83992165022e5c0821d073e2e5c4ff822122620e7472e808b1725088664c821d96ba088410e8b8e8443000c5cc8b5d17020f8460d41978492065c7ab408b80c201dc13d855f1c762e640458b8e843b0e641cb8b4304562e5a0e0c1391af207041cf821b81261e1a0e0c3470ea227fa0b2cd7f04e234f2012c025043a0e22083c0e914ad039e0e3833501622412011c0231236041c4e880e7144e0aa41fd824c81cf05c4011891b13a2039c0838e3102ca0704018818f1e6d070608389d10046246c14f829513f905960b28a650046246c4b581c1048e22944c985010671066e001873682cb0c4c51384610046246c4e882a90499008e08380b11016059453284510045059635d810782ca0aac531810712d60594513866b0d96199445281c5149202b428080be82cb0c4c53189d102e21564083896b114a14040e18e31059e299416183d10856297a083c0b120e6246a011c96b14be059448d81070e1219e401189d082cb25ac22181451492175445280ad02ca14045184165859e3a4c314410792d6297c86883ad0b7a29240b8844114b20bdc0e085bd028a14cc33986770e921af45318df10b2622944fe8107015a0c440b241698006081a092c229044e307208cc4cb0c1e27cc14f89c4809301241cb8cde8093052c5ae811900ee01246ef8dcb00c20ddc1ca8ce10a12086c66d4119823233841f280df072a0e6466d819b1796049208cc16909763fcc06f814b16ba10f408c421b8c06086a0b4c39519b5049628485530bae180c4bc41199796066c03b8cdb00da0f7c09383a280c3357408c8d8700c201dc1f181191b0e018411080768233052c5ca8061027201dc092839900ee0e546c981690336)))) (q (q (ReplayFast.packedGroup 6 0x18042e189ed01b2176c1df84bb18460b7c76d8621013201f45ba8dc5086e0a7401b8379010e313420d8a010659017600a863f1cb2118407f805d0032040a02ec31300d22374060821100ba18fc7898123034e363a060c211062601a41678171018a2eac50382230182066c481884510361072034c2cf08c20c4c20080ff068a09341c983a500620c7c31d80fd1d52055c0ac841707ca248202ec05d04220c4c10081330291017610880190fe210b431f85e709ae11840a8814300ba07d40348743074a07540d44143828600642168151006218fc2f384d70aa60b3c23081fd048e396c0acc401074a0e4c126831f0c761b1c364873d0e5a055c3e684e10c2a16920abc8cf1111054631f85e709ae00640a1815103fa091c72c88dc82a307d41898248829318fc25e83a2828707cc4de413383ee0922091c5fb0a9a0f52083c099090903ee1538c85219d03a607583551f81035e0ab82cc819725ec04f88be81870b4474981e88177262c13d82be80fb27b476d82a480f3219c288886280eb09c404a40018e761b6c32e80e302c60584829800100e900d61ad89f92242420c4044011822601e40c1400583aa190c3828095034600440028e19055e0b4c4228139030a035c4f3840513c500160ea80110162025403e803501f20d9406180051162091c07440358c86068c0ea82d30b2e048404a802101760abc07d831d002a081486490d9196220fc3508035056a09ec065820e81f7075432181a3004202ec15780b1012a03a64a8830b0265032e05884c88177115c089820c812b008c4548095123e02c44b780b7145618ec05d880b005b10f401640118022006c03d8338817702dc15580b71456025448f80b112de22a40658022816f22a404a891f048e265c71882cf016225bc04f864703aa00544ea80b714ae2dec2b780e9060e07ec012822502b902de45480ab012a247c058896f0386202c21e80bf0cc219cc0838172812b025409089d510860ab414a8a66812b048404a82211dbd025604a830b012a02ec0b681270062063c79b825714cd025645481c7017605b40938123012a28ac3e888a9004602dc4b780cb9eb2293205bc32f0046032c45440959152008c515877f0d96285c4b2809512de0c0c05b80cb8132440c52640b79152008c3bf86c3061a2ff476480b714c205240a840bb802a22a40118a2b0efe03ec4b280cb00da048436586650d8e19c401880bb02ce1c6a07dc1211f2e032c01880fb1e0607440a786808197032c52b40958cee050c04a8158841b32fc4c740098a3a0022101cdc3118107a6163888883cb0cd414941dd8b7e08320edc2e306be33ea0ecc3b90039073e2cd892c838b0ddc1a341af824a2f320cbcb4b036608ac5b3415f9fbe0aec069c4610605032e06f83b9024e0072064c59b13910226151888f056e27ea01bcb6f2156091200ec01d040a05b200ec04302da00dc1cf801c806f33246d28d6b17121f1c114803f069202341018d59073a00c40af8187006e359c0cb8029047226ac1eb8d651a7209bc0644043871605b47a2821d03fe032c1ca81af0086334c66b8cd1194633340ed84c3066610c4667404382da032c1ca81af07323d1410e85b103fe010c0ec81c5055230245ed8c0d1806301c26185d707ba0ccc1148c050296034c0b38a8703ba02241ef41c5845606ba0dbc287006106be0b690f701960e6460583951af6377c0d98f450b623cb41ee81af01623b120d7d0f701960e640b3856482db06bc0b68b82835f06bc00a8b8a835f06bc5ad81b7045201ca0dbc1b70a12401438141b7867e00c42848b8316b62f0c114870300e606dc11b8f5705762ddc1378e3b046906de5ad8b83040e0b6c10a8fa317060f845c641af85ba2d6a0adc59b204e1bf419140799016190c03c815b0b25035e0d683430006315c133893a815f281c41280af108a22ec06b8bdf078d02be89e834f015d068e27485850b6505560c283b31831042608489cb138221ec0aa89430386271c4e1851d0346379439886650de637f41b6900a8347271c08489cb0c66270443d81551286070c4e180ad06ee21aa084c9c1021227120aac9c507f602c44708415111104de18782550711042607e8e088203004400d85ab03aa0ce2062c019018903f600c8b3f14ba006431e845d034617ea079c0190b61036600c863d06fe0f441d0401980060c4c08480f308ba03642b385690c7a005408085e703ca30942d9801902aa326430c83b1071603f2080c01508ba18f4080411d9cc63152084c1090c464512084c0f308c203fc0b4845d002a1d5c31e8601034e0a5c6e0824718c2045a080ce490c0103ce0018f53184a117406c8461101603fc7cb8f8f01f903960d781b5036e04dc0808e3c81b3073c06c863d0c5a161c41c8d2708c203cc22e880b01fe132c018821101ca27e465840f3839e18f406c8d27003e118435d81190725036600f85670ad218f408e848f01e610f440581091136183c05581c50cbe1bc406c834d144210346a28a32838b007c44d84e71441042600f846101e610f440584010ad2159c00a81cf0c7a18040d382cf023a05c42478627044e18ec19286c31c3a071443788ab10ba393471a81e9041211bc0d781b11e7e0a6c44a8109112107162b48567023a071424781710c7602ac3ef41c5802a073c31e80f3087a1804167817108c2) (q (ReplayFast.packedGroup 6 0xc86c8bfb00ba02c45b7812d091a01d43fe8804808f092411b87fb07322fec170839d0c0a0f6c08c4029873200a4029806f049208dc0ff82010ff616c400a8bfb05c227fc1b98824805307fc10090c90492399c3fd8e63046e021c0c5819102fa01e406a8139002a00a45b580828053011c0508028810f4324042c05d0615020e2d88a070e0600c40c988fd024e073a03cc0eb000901a60d387fb0616061c665402b83fe00141c78773072208045b9898b07162f941c682f31bb600ac034836307de031c1ed85a3083d01a65f28b730d623ea436d865d00560e1c03482ad1f2501be00283051ffa2f648988e4f00de03442b78dc880df0c147fc405385060012027c05d126e013c46682f70042027c0e18053124a02b405f86610ce624bc0b9405380ba24dc0b88445119a013e1fd802302e2104449a4035848e0bfc17c801701ed008600f884f10c60174433807905ee216c28e8035002e2194806872b0e6a008201ac86310b6147400f884f00ba219c17b807910ae100487740218f06217200fc01f002e0174002886710ca155c027886310b213843c4401f90ba0174433800510ae0ba4027801f0042156c01a8861087e1e34475829e806b115402e88671e6e00d2027c05d10ce16fc42a9133003e217201ac865003e21542df800510ae218c28887e08043217c2028858803f09240e8801f087a10fc43085cd1e7600846108e710476201c321804e8043218c42d851d10ae0084124851107f600d427b8892806b03d4431401f806a054c0108249006a190c0e8885f003e218422a860b18423cec2828e710476201a00fc8630a220ebc00f403590c61444010885710ca155486082c280430bb442b401f90c618cc0cf8856800b007c00281708023070c71882cf1c6d001600f80050212005c4448011139e008401a860e8043001408480171112014c318801f002202c41238949091e070c01040538106007e02980050212005c444801f0c6e004402e806f128a070c123898308fa0dec765406f800a042400b8e0880a702c40028109002e2224029841511c5014e02e80150162007c00281090c8e014c4768497048e237c73e88d280a7007c0028109002e01742b78889002201c46ea8247131241fc28881b2803f001408480171112007c058841511d1007e00281091dbe09ac0028109073a005c02e801f0ade22241548205080e386c4f240359baa0212010c511013e3b2a002c05311120fec03780210c76004401a8071000a206c3af8946800b00d4090800500de0044010831d05de251c125840d019a36ac060403580a62224321831d00ba021c0ea880b0e0a0b4c049809b059e030c0f180e5006a0554164409b80a62224043880b08a210f4002806f004218ec00881cb103622741f3894713b61b2c28786af028a037433b86c1013a05bc1ec90d0810f01bc010801100ba2394483881a800b01744ef80110042014c444806f00ba001447683fb00e218ec0e5831d015a206c20688ff0a86279c1a68efb11e501be4e6805d13aa008400888e7010e238c3e787d300ba2754029802100220a2c056851d0c76072c18686cb0d861b2433286f30e5a37f41d58f2f00de1304287850b028213942dc871f01b6192c2bf8356810f01744ea80531112004401081cb063a0484058880b128a1ff421e8e9507ce1b2c28786650de6384c04e89cd0a3a02b46fe83ab0e463a0a029c0110042072c18e805d010e03143e789cd0a3a02b407e8121016225143fe8e951d060adc62686cb013a026c33286c10de637f474883ab1f0e195c36e805308862dc207ec011018a2734010851d0f9e1f4c04385970c76072c186831d0dca238c3bf81bf0efa236426986c309be1374285840f1eaa1b7c20483cf0e29031601080870022138447340c1802227643d3894a810f165c0088021063a017404a89df0496102c18b8dab13cd020e02e89e2804300840118889005b10440b8402180ba27ac31a8011004202c4405802d1299008601188e9082605c2008c0110042005c084805d05da222a008c887004221fc28e8011002e04240e4805d0572222a008c02110a2020c4418011040a1cda041c02110a2202c228802110a21c1443b8581110202c4434801702120c34443805d111618cc442871d0a3a21fa01ac1d50c860cec2c387908043017444580210106214405880348107222420b887c806b21a422288808043222401080871c62221c02e888b048e21c428f80350a22403417c872b010621a2043c021059e38c2041c7350f062202010c88700ba222c084851105da0f9c0e4802080fb39240018b3e803f03fc00f40359cfa21e2010c2fb039602c4428401f925e0e144f54017802e075c3238edf052a38c41cd839d048e054c2cb831d08a2117c1ca838d0106007c0158021000613ac59f8a5d1e721d3c09e826d0cf60f242c185750202315c15a85070242208c0dc8b608043068c1ad85971c92081c42981b900d1005e76f805d0c8e08142d885b30a8244ec873829507360e741238153063a114422f8bf5003e00d403e80211f2e41e400b407da1b216c403685970aee25740ec81a1191607341e6837b056a1a84090828c80d300ac6eb838716e606545f2405d88ba0054034805d0c0618fc30085c313da03642ed83bf09761de476d852b0b1501a631f805d08c226f412382f50c06) (ReplayFast.packedGroup 6 0x405080a313fe05a411c805307da0c4419a821b05da03ea00dc05d0042002400d82cf006a001c044830b000200545b4824904622ea47e48de10d0a1a4c36c845f175a00ec04980030136022a049c015103d022e00a800316ca06cc25681e6807700540c5839916aa2e84354803b04a6000c0d940898112022c45f8a3f06622a2a045c5111482206c460408994f2144453d402180120b3c003824f0112227c01088af03921474877805d01090226038890f1036249a042c511078601c4460401b806a0024124800102d2081c6958425003602141ce808b06a20222045ca0d1ffd022601a801501e202140008207084a0e740b480311062049c49640858012092401a8001040e34ac00d8425000e005446e808381e20dcc5c4401b80023c4c30d8cab00363eec0fc40778c3e075482c403580ee00d4004808480ef02c401a800905fa01dc02080d303a2117c3f64081803a0dc46d14077806a0bf481b8205001201b4003800100fe017c0bc807703ca005400288dd003a0cfc3b0812f105101de03f803505fa002400a807701020aec46e898a810300d417e90371f2e0b3c004800704be3d9c248854b0806086410d800f0e2e224c40d866880ef01fc02d8035001209247cb80b302fe000414c861d1e6500d60048249000e000401a800b00a6020c02480b112623e5c2a3825f029e0faa024c00b0106014c2a3803f00023c2c5ba8fe303da40dc31386251d321d4a01ac0350009011e0a5801e806b00540048565000e000401a80b1126223ba01ac009002a08141db80070022052c1b8801f802a0124607822b1b11004617282f112c5002612380070012004400f89a7019625ec45f81c31c620b3c76386610ce600140b8844502e9007e00280070012004476f843d006a007c49e851f0356156c4bb403590ea147c0d5855b116d007e28886330386027c3f28ecb08a22692008ce31059e01744d4897f040623040e180ab017e1984339801100da01c449c8edf087a0972008c05d151626a446081c3015602fc32f8e1d1c5a082433086732192001471882cf03ae007c49c8edf087a05cc00880df027e051407c8527012e2a2200fc0e301710026323805d000e02c424b801f001224e44d488c1143a082c03881c70465007e3238497016222fc02789a7049e286c0e3820b0fc629e2004ce310c8e125c0588007002a00042888009006a007c43a807102da1f9c789840d1345007e73e889700e2071c78040078046017404a8007002e191c00f8497142a091c73e8994803f001c00b88a700ba0254011896d1c4e070c2428a4a801338c432380b1092e011a003c00900ee0814124823100ba025403a8023000e1ff417689651132287c19780e7020d001e00a800119be0184682814b0946001c6c4400980ee0814124823100ba025403a8023059e024c0a98fcf003e00241ce880b05f90026319801500022dcc4c580ef070e130c7e480090d22378429786950e3e1cac3c9828509ca1cd45ea8cb50bb211cc04081dc803f0b3c0498077040a08244ab8589059e01b402e809500ea022c00f809f07f62e9a00fc0231132228428e8ea301ea21b404480b1003d022e011822f0d321a5c332872b017a022c806409380ba01d404e802280ef017404a80230056136c03b8093114e239c51440938006017403a8015000a0c2c03280330132024c04340778056000c02e8075002a00040568cdf1abe01cc68280771b3502b602e87d0813b229c51482b71495026e3588fe116f9026600a807519aa13a427580010fa223c466f91390ac60c0c7f081bb03e204da049c005002a062c7f0898b04fa0092043cc5702c901de0288e0480d309ec03b4047800a059c7cb80331fca04aa019c1db19aa06dc6bf402b840e000600a802b0aa6000411b8069049201e432381d71c6209cc4c081b905f2214c07f8241063100060ff80010d62262c015855304022dcc2ce85b1018e383c48e815b04f22f9434388248057024c000802b006600542c5898b004a021c02e80470ff6029c03288f0812700040158033002a009400181ff1c1d021e00a8001005600cc1248047004900ce02e8001046e01a41248017000a15bc0ae402b80ba00040158015006600944c5858b0006377c02382491cce1fec18581ff047a047c6ed81530555011e02e80170add00ce02e82370492005c2b78237000a07fc10080690312005402e8001032e00cc115807519f20dbc678403399f6315c6bf402b808e01a4000802b002a0092015c04700d2000401580030a8e00cc0ff84bb0d0e04741878087072e162a043ced507620cf2019c003008e01a40008033010e3b544c58b7317ca0afc2d1837107c604a41f84087808e01a402e80011c622f143fd8d3703fe04e40cc802310321ff460b8089020901a611b80691c620922034c05d057609cc7f0404780ba01e400a80470ade44ec00b864304862822023c1ff000a04bc09580790006017409c856b06a6351a017c1af181d00a610f869f043e098c13d8c48800300a41cf800303fe00048648c98800300a4001804703fe000472480f32192398c034902a80034324002802900060e6486c804703fe02643fd8e6300d2045c7fe88dd025600c438187c706e600bc03a80ed13de17dc0008e00808f4324023408384c20012023c39f008e04840ff8249046e00a41cc839f13fe))) (q (ReplayFast.packedGroup 6 0x1400a8011000600040068053008a09da006c7b904fa1592000c00d04ee004c00082bb0ac20862000c011001a07ec001800b00010046005802a801b002c00d8033002a001416a801e8017004400581ff002a0014036820500520094018801d07020a040308d0300ae356c006805f038100a6008800b002a001417e814d011a00d40178383005204aa01ac005003f0b8c01882870325004600f8ce5006a004402e80ce802301040084035806a007c6728131040a023c00a803b048e00f400383c5182a00fa01ec205002a001c154822b1e5900ee0588115061500d600f81ff011e01f42dd8ce5040a03cc2d88dd3016202d41848065008201ec123806301ae1204843401f800a01b401a8015000a00f4019803b040a0054002801f0a4e067401781d306560e0c35a812b001202ec09783151302124c5dd80750d3634ca019c015000a0b8c0198031050e08ac606401f802a00ec0029037003e00bc12380bb007f0ca41958225042e084c0dc91250ad9007e81b8f97000a0b8c074801e807b0094018838105022e7201dc597000d00d60218f5305c5009613a8068801f19546764001802a0004007802501de1ac40268be4802f001c1da800700ba123c00b84110129005e0038249000a155c00a801700ba123c2b78411080e008c46b89910a2200f470d401184ee0042017c009049100861718054803f005401282bf04fe262a004c02f0042002400a8001040e01b40408007004200bc01d8001048e081c0048411003e00542d1859f006a00fc6578049008e069c7f04049802a14840af8374808f001c00084110b2e20fc1fc8a06807f001c2d1859f1ea600d201dc015078900be0108007002a000c0178037804a167c4c5402f800e002420880090042091c102802f003e001c2cb913d1a5600dc5d2803b0002281c732893080770054041402f803e001c2cb8d2b000644f401b80788043007c0038597004234ac001802f200a402415d8078805f0e64010802f00763ff400f402f8006091c102801f002a000409c8d79048a187c312831a8043007c000802b029a0bf403b81a4803f001c010804b0732001c010801f009600fc024807f00be002c0048015107e083c41082290502011c270802f1b59012600f80070042012c0588048809700540ef4047803e002402480b10096001a00fc0210012011c00f90b28097105c027401f802a007c1ac4047801200841cc8015076e00540e24021800e005400180210aca167c3dc4021800e00241238205008e08e400180530b2e023472e83bb0042441c052818102ee012c08d806b073202bc5c24047802a162c4ff837307322fea01dc003000e165c695913d048e08140028009002a01e402982bd006e017418581d10ffe0da40c98031050e412201bc23b00020aec1d48218806b00541e58cf8803f08a41a94009848e017404a8009006a039c011801f10320cda00fc0b1120a001c20a8a208013002402e80948013002401180070b2e029c00f40358012001c2cb80a70046226402e8095003f0bb419086c90e5a1b1439a80c90a59002602e8074800f007c003805d06160fec004402f99ee05ac64d4007806a00bc03780090c8a001c00a803717ca00ec02380e11bb20dcc84886b0808f001c017806f006a00dc01d801517ca002432285ad1bb62dcc8a786f8807700540018340806f00d4017806f003e0ca40048645000e000401b8003000a089403e85b3040e00ec2c3836080770054658883f0d42098c115837506d6352a01bc0090b620814017801f00121e7432285af0b0615d403e829101c200d41948007048e06e445d904d02f6001201ac02f05ce0022017c01f06520024322802f006a01e415d8091031a1e740de4035806a006a017c035005e00040b48399002a262c15f802504fe001201ac01f0652002401782d3000e0054102905703c20bf402d8059048e209c1a5402f8076001401a802f0006007c19480090c8a001c11280370b6500ee01a802f0006002432284590006001c00a90c9069500de8a783e9196100d600d802f80120014075802f0aa2042a017c01f0652002400280eb000200bc3ce8be6805f06ec2dd8e0d0215007e00a801f040a00d41db8009000e0dc402385b11ea600540174035803e002400b8249009202c43fc8f7a803f001c00a801f006a00dc1a38373005f0494017822d19d100de00f8009000200dc058816900223fec029403781b2001486488d4806b0e640038015038a00d41db401f800e005400f8399038a018401ac003096a4464029401f80e6002400390b30152000c71884cf14ba014c124801f006e008611c803b1cb9007e1b9801e80130174004401b800205a2008cdc900090026004801b006a075409d4009803600d40048007002204e4089810f022206c40da8cab004202bc0d6402180022dfa008c01b006a044c087810d02220044004800719560e5400a81ad015221145038e39227a0e740a34011803602c4004801080370024003802100ba006c0288071113e0bb44604051921e0bb449c401b800e0084127805d010a006c0048249046200540008d0500a2019c030800319be366c6af82c10d0a37840f581ef051213144498071026a243a033c00706ee0082008c0110009008602e8009006a006c010403b83020fb403387bc8043001c00a834702da01cc2178249002a) (q (ReplayFast.packedGroup 3 0x1740008038800700bc00280070b2e01748648001004e00244be809f1fda15bc0014009805e001c02e8001016e43242cb8009002a26bc3948e1d0ade38b41048036800300bc76f843d1c620b3c0038009000200b40114001802a1d1c288872b00021cd42cf8f2a8013002400b400180023352001cbd700030014009800f002a0004037800b002100060028001002600646e48003001900660028013001e005400580190023006c00840198002002c7fe9005022d003e00080eb0006003a009c00b09b600aa008c00102ba08ac043400d80c209d41348d3a800300342a380012276006476e400d800a000413280208003) (ReplayFast.packedGroup 0 0x385970006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22048 : (runProg 6 (evenMask 217) (s22048,get4 s22048 0) p22048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4532,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5616 u100 100),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6973 u92 92),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3227⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1305,(R Z5846 u106 106),Z1305,Z1305⟩,⟨(R u113 Z2526 113),Z7127,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5000,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6487 u92 92),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2743 113),Z7331,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3732⟩,⟨⟨Z708,(R Z5418 u90 90),Z708,Z708⟩,⟨(R Z1896 u38 38),(R Z6818 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3037 63),Z7688,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4624 u103 103) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1084 22),(R (R Z5710 u100 100) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R u44 Z2267 44) u48 48),Z7006,(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1398,Z6027,Z1398,Z1398⟩,⟨(R u49 Z2544 49),(R Z7173 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3542⟩,⟨⟨Z565,(R (R Z5029 u103 103) u106 106),Z565,Z565⟩,⟨(R Z1628 u24 24),Z6591,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2826 63),Z7440,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩,⟨⟨(R u15 Z728 15),(R Z5493 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1968 102),Z6846,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u44 Z3088 44),Z7739,(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4692,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,Z5752,Z1167,Z1167⟩,⟨Z2355,(R Z7052 u82 82),Z2355,Z2355⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4903 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1482,(R Z6103 u82 82),Z1482,Z1482⟩,⟨(R u49 Z2597 49),(R Z7224 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩,⟨⟨(R u15 Z619 15),(R Z5103 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1733 u38 38),(R Z6719 u92 92),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2940 113),Z7585,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨(R u15 Z759 15),(R (R Z5532 u90 90) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2133 u106 106),Z6900,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3140 63),Z4346⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4746 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1289,(R Z5782 u100 100),Z1289,Z1289⟩,⟨(R u112 Z2390 112),Z7106,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3393⟩,⟨⟨Z465,(R Z4968 u90 90),Z465,Z465⟩,⟨(R u22 Z1509 22),(R Z6223 u82 82),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2664,(R Z7247 u82 82),Z2664,Z2664⟩,Z3645⟩,⟨⟨Z678,(R Z5141 u106 106),Z678,Z678⟩,⟨(R Z1815 u100 100),(R Z6755 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2989,(R Z7642 u92 92),Z2989,Z2989⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2150 44),Z6933,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3203,(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4546,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R Z5650 u120 120),Z1023,Z1023⟩,⟨(R u44 Z2246 44),(R Z6979 u92 92),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z4824 u72 72) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5868,Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z7134,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3493⟩,⟨⟨(R u15 Z518 15),(R Z5005 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6511,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2753,(R Z7411 u92 92),Z2753,Z2753⟩,Z3741⟩,⟨⟨Z713,(R Z5430 u90 90),Z713,Z713⟩,⟨(R Z1923 u103 103),(R Z6826 u92 92),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z3051 127),Z7695,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4644 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1094 22),(R Z5715 u100 100),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2318,Z7032,Z2318,Z2318⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z4867 u72 72) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1406,Z6043,Z1406,Z1406⟩,⟨(R u49 Z2548 49),(R (R Z7190 u82 82) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3574⟩,⟨⟨(R u44 Z581 44),(R Z5036 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u88 Z1646 88),Z6623,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2860,Z7450,Z2860,Z2860⟩,Z3826⟩,⟨⟨(R u15 Z735 15),Z5508,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2001 u40 40),Z6854,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3108,Z7763,Z3108,Z3108⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4722 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R (R Z5765 u100 100) u103 103) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7069,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3317⟩,⟨⟨(R u1 Z415 1),(R Z4911 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,Z6131,Z1496,Z1496⟩,⟨(R u49 Z2610 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3617⟩,⟨⟨(R u15 Z634 15),(R (R Z5108 u90 90) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),Z6729,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2952 113),Z7596,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3878⟩,⟨⟨(R u15 Z764 15),(R Z5540 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2138 44),(R (R Z6905 u82 82) u92 92),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3154 127),Z4364⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4754 u72 72) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1293,(R (R Z5817 u103 103) u106 106),Z1293,Z1293⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z7110 u92 92),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3412⟩,⟨⟨Z478,(R (R Z4976 u90 90) u120 120),Z478,Z478⟩,⟨Z1513,Z6263,Z1513,Z1513⟩,⟨(R u84 Z2682 84),(R Z7255 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3661⟩,⟨⟨Z690,(R (R Z5150 u100 100) u106 106),Z690,Z690⟩,⟨Z1822,Z6777,Z1822,Z1822⟩,⟨Z3002,(R Z7649 u92 92),Z3002,Z3002⟩,(R (R Z4010 u72 72) u100 100)⟩,⟨⟨Z917,(R (R Z5584 u90 90) u120 120),Z917,Z917⟩,⟨Z2154,Z6937,Z2154,Z2154⟩,Z3212,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4558 u100 100) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,Z5662,Z1064,Z1064⟩,⟨(R u44 Z2256 44),Z6989,(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z4831 u72 72) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1387,(R Z5963 u82 82),Z1387,Z1387⟩,⟨(R u113 Z2534 113),Z7144,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3501⟩,⟨⟨(R u79 Z544 79),Z5011,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6539,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u22 Z2768 22),(R Z7424 u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3756⟩,⟨⟨Z717,(R Z5467 u100 100),Z717,Z717⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6830,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3062 127),Z7721,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4664 u106 106) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z5730 u103 103),Z1129,Z1129⟩,⟨Z2328,(R Z7038 u82 82),Z2328,Z2328⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z4883 u72 72) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1418 u20 20),Z6063,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2568 113),(R Z7198 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3582⟩,⟨⟨Z602,Z5045,Z602,Z602⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6667,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7484,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3831⟩,⟨⟨(R u79 Z743 79),(R (R Z5514 u90 90) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2099,Z6882,Z2099,Z2099⟩,⟨(R (R Z3121 u92 92) u108 108),Z7768,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4737 u72 72) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1259,(R (R Z5769 u100 100) u106 106),Z1259,Z1259⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7081,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3325⟩,⟨⟨(R u65 Z440 65),Z4920,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1501,Z6155,Z1501,Z1501⟩,⟨(R u113 Z2632 113),(R (R Z7234 u82 82) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩,⟨⟨(R u79 Z648 79),(R Z5114 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,Z6737,Z1786,Z1786⟩,⟨(R u113 Z2958 113),Z7629,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z5548 u90 90) u100 100) u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2142,(R Z6913 u82 82),Z2142,Z2142⟩,(R u127 Z3166 127),(R (R Z4382 u90 90) u100 100)⟩⟩,⟨⟨⟨Z159,(R (R Z4799 u72 72) u90 90),Z159,Z159⟩,⟨Z1297,(R (R Z5822 u103 103) u106 106),Z1297,Z1297⟩,⟨(R u49 Z2509 49),(R Z7116 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3434⟩,⟨⟨Z483,(R Z4981 u100 100),Z483,Z483⟩,⟨(R u22 Z1517 22),Z6319,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2706 49),(R Z7264 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨Z695,(R (R Z5165 u103 103) u106 106),Z695,Z695⟩,⟨(R u44 Z1832 44),Z6784,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7658 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4028 u72 72)⟩,⟨⟨(R Z941 u20 20),(R Z5600 u103 103),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z2191 44),Z6945,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3218,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4578 u100 100) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u86 86),(R Z5681 u103 103),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u44 Z2263 44) u48 48),Z6995,(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,(R u63 Z3247 63)⟩,⟨⟨Z247,(R (R Z4849 u72 72) u100 100),Z247,Z247⟩,⟨(R Z1392 u92 92),Z5999,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2538 113),Z7169,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3533⟩,⟨⟨(R u79 Z555 79),(R Z5016 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6563,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7431 u92 92),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3769⟩,⟨⟨Z721,(R (R Z5481 u103 103) u106 106),Z721,Z721⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6838,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u44 Z3079 44),Z7731,(R u44 Z3079 44),(R u44 Z3079 44)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4676,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1158 88),(R Z5736 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2345 u111 111),(R Z7043 u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z374 u24 24),(R (R Z4888 u72 72) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1471,Z6087,Z1471,Z1471⟩,⟨(R u113 Z2573 113),(R (R Z7215 u82 82) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3591⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5056,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2920 49),(R Z7568 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3849⟩,⟨⟨(R u79 Z749 79),(R Z5520 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2109,(R Z6889 u92 92),Z2109,Z2109⟩,⟨(R u63 Z3125 63),Z7839,(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4741 u72 72) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1283 u90 90),(R (R Z5776 u100 100) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2383 102),Z7098,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3352⟩,⟨⟨(R u65 Z449 65),(R Z4959 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1505 22),(R Z6199 u82 82),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2636 113),(R Z7238 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩,⟨⟨(R u79 Z659 79),(R Z5128 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,(R Z6749 u82 82),Z1791,Z1791⟩,⟨Z2981,(R Z7633 u92 92),Z2981,Z2981⟩,(R Z3963 u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5560 u90 90) u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2146,Z6917,Z2146,Z2146⟩,Z3199,(R Z4418 u90 90)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4814 u72 72) u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1301,(R (R Z5835 u103 103) u120 120),Z1301,Z1301⟩,⟨(R u49 Z2518 49),Z7120,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩,⟨⟨Z496,Z4989,Z496,Z496⟩,⟨Z1529,Z6446,Z1529,Z1529⟩,⟨(R u113 Z2732 113),(R Z7291 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3703⟩,⟨⟨Z703,(R Z5177 u106 106),Z703,Z703⟩,⟨Z1871,Z6808,Z1871,Z1871⟩,⟨(R u63 Z3019 63),(R Z7677 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4044 u72 72)⟩,⟨⟨(R u84 Z951 84),Z5607,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2235,Z6969,Z2235,Z2235⟩,Z3223,(R Z4522 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1006 84),(R Z5630 u103 103),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2241 u111 111),(R Z6974 u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3228⟩,⟨⟨(R u1 Z201 1),(R (R Z4820 u72 72) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1306,(R (R Z5850 u106 106) u120 120),Z1306,Z1306⟩,⟨(R u113 Z2527 113),Z7128,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5001,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6491 u92 92),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2744 113),(R Z7332 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩,⟨⟨Z709,(R (R Z5421 u90 90) u100 100),Z709,Z709⟩,⟨Z1897,(R Z6819 u92 92),Z1897,Z1897⟩,⟨(R u127 Z3045 127),Z7691,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4628 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1085 22),(R Z5711 u100 100),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R u44 Z2268 44) u48 48),Z7007,(R (R u44 Z2268 44) u48 48),(R (R u44 Z2268 44) u48 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1400,Z6031,Z1400,Z1400⟩,⟨(R u49 Z2545 49),(R (R Z7176 u82 82) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3543⟩,⟨⟨(R u44 Z574 44),(R Z5031 u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1629,Z6595,Z1629,Z1629⟩,⟨(R u127 Z2847 127),Z7441,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3799⟩,⟨⟨(R u15 Z730 15),Z5497,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1969 102),Z6847,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u44 Z3091 44),Z7755,(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4698 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R (R (R Z5761 u100 100) u103 103) u106 106),Z1168,Z1168⟩,⟨Z2358,(R Z7056 u92 92),Z2358,Z2358⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4907 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1490,Z6107,Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R Z7225 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩,⟨⟨(R u15 Z621 15),(R Z5104 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1734 u38 38),Z6720,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2943 113),Z7587,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨(R u15 Z760 15),(R (R Z5534 u90 90) u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2134 u106 106),(R Z6901 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3151 127),Z4350⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4748 u72 72) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1290,(R (R Z5786 u100 100) u120 120),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7107 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3395⟩,⟨⟨Z471,(R (R Z4969 u90 90) u100 100),Z471,Z471⟩,⟨Z1510,(R Z6227 u82 82),Z1510,Z1510⟩,⟨(R Z2670 u20 20),(R Z7248 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3647⟩,⟨⟨Z684,Z5146,Z684,Z684⟩,⟨(R Z1817 u103 103),(R Z6761 u82 82),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2990,(R Z7643 u92 92),Z2990,Z2990⟩,(R Z4002 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5571 u90 90) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2151 44),(R Z6934 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3208,(R Z4458 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4548,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1025 22),Z5652,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u44 Z2250 44),(R Z6980 u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z4825 u72 72) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,(R Z5872 u120 120),Z1343,Z1343⟩,⟨(R u113 Z2531 113),Z7135,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3495⟩,⟨⟨(R u15 Z531 15),Z5007,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6519,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2755,Z7421,Z2755,Z2755⟩,Z3742⟩,⟨⟨Z714,Z5441,Z714,Z714⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6827 u92 92),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z3056 127),Z7702,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4096 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4652 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1095 22),(R Z5716 u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2319,Z7034,Z2319,Z2319⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1407,(R Z6053 u92 92),Z1407,Z1407⟩,⟨(R u49 Z2549 49),(R Z7191 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575⟩,⟨⟨(R u44 Z585 44),(R (R Z5039 u106 106) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u88 Z1647 88),Z6627,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2870,Z7451,Z2870,Z2870⟩,Z3827⟩,⟨⟨(R u15 Z739 15),(R Z5510 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2002 u40 40),Z6878,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3118 u108 108),Z7765,(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4170⟩⟩,⟨⟨⟨Z88,(R Z4726 u120 120),Z88,Z88⟩,⟨Z1235,(R (R Z5766 u100 100) u103 103),Z1235,Z1235⟩,⟨(R Z2371 u48 48),(R Z7070 u92 92),(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3318⟩,⟨⟨(R u1 Z426 1),(R Z4914 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,Z6135,Z1497,Z1497⟩,⟨(R u113 Z2621 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3618⟩,⟨⟨(R u79 Z645 79),(R Z5109 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6730,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2953 113),Z7603,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3879⟩,⟨⟨(R u15 Z766 15),(R Z5541 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2139 44),(R Z6906 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3163 127),Z4366⟩⟩,⟨⟨⟨Z139,(R Z4757 u72 72),Z139,Z139⟩,⟨Z1294,(R (R Z5818 u103 103) u106 106),Z1294,Z1294⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7112 u92 92),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3417⟩,⟨⟨Z480,(R Z4977 u90 90),Z480,Z480⟩,⟨(R u22 Z1514 22),Z6283,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u84 Z2688 84),(R Z7256 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3663⟩,⟨⟨Z691,(R (R Z5154 u100 100) u120 120),Z691,Z691⟩,⟨(R u44 Z1826 44),(R Z6781 u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z3012 u106 106),(R Z7650 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R Z938 u20 20),(R (R Z5585 u90 90) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2155,Z6942,Z2155,Z2155⟩,Z3214,(R Z4482 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4560 u100 100) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),(R (R Z5665 u100 100) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2257 44),Z6990,(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z237 65),(R Z4836 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1388 u92 92),(R Z5983 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2535 113),Z7159,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3505⟩,⟨⟨(R u79 Z545 79),(R (R Z5013 u100 100) u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6547,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2774 u38 38),(R Z7426 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3763⟩,⟨⟨Z718,(R (R Z5470 u100 100) u120 120),Z718,Z718⟩,⟨(R u102 Z1960 102),Z6835,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3063 127),Z7727,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4668 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R Z5732 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2342 u111 111),(R Z7040 u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4884 u72 72) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1419 u20 20),Z6067,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2569 113),(R Z7199 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3585⟩,⟨⟨(R Z612 u92 92),(R Z5048 u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6695,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7486,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3832⟩,⟨⟨(R u79 Z744 79),(R Z5515 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2104,Z6883,Z2104,Z2104⟩,⟨(R (R Z3122 u92 92) u108 108),Z7791,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4738 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1260,(R (R (R Z5771 u100 100) u106 106) u120 120),Z1260,Z1260⟩,⟨(R u112 Z2377 112),(R Z7095 u92 92),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3327⟩,⟨⟨(R u65 Z441 65),(R Z4952 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1502 22),Z6159,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2633 113),(R (R Z7235 u82 82) u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩,⟨⟨(R u79 Z656 79),Z5116,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,Z6738,Z1787,Z1787⟩,⟨Z2965,Z7630,Z2965,Z2965⟩,Z3884⟩,⟨⟨(R u79 Z790 79),(R (R Z5549 u90 90) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2143,(R Z6914 u82 82),Z2143,Z2143⟩,Z3175,(R (R Z4383 u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4806 u72 72) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1298,(R Z5823 u103 103),Z1298,Z1298⟩,⟨(R u49 Z2510 49),(R Z7117 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3452⟩,⟨⟨Z484,(R Z4983 u103 103),Z484,Z484⟩,⟨(R u22 Z1518 22),Z6335,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2719 49),(R Z7282 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3686⟩,⟨⟨Z696,(R Z5166 u103 103),Z696,Z696⟩,⟨(R u44 Z1833 44),Z6790,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7665 u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u84 Z948 84),(R Z5601 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z2192 44),(R Z6959 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3220,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4580 u100 100) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1081 22),(R Z5705 u120 120),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R u44 Z2264 44) u48 48),Z6998,(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,(R u127 Z3248 127)⟩,⟨⟨Z249,(R (R Z4852 u72 72) u106 106),Z249,Z249⟩,⟨Z1393,Z6007,Z1393,Z1393⟩,⟨(R u113 Z2540 113),Z7170,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3536⟩,⟨⟨(R u79 Z556 79),(R (R Z5018 u100 100) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6567,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R Z7432 u92 92),Z2806,Z2806⟩,Z3771⟩,⟨⟨Z722,(R Z5488 u106 106),Z722,Z722⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6839,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u44 Z3085 44),Z7732,(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4682 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1159 88),(R Z5737 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2347 u111 111),(R Z7044 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z375 u40 40),(R (R Z4891 u72 72) u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1478,Z6091,Z1478,Z1478⟩,⟨(R u113 Z2575 113),(R Z7216 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3593⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z5095 u106 106),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6713,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2921 49),(R Z7575 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R u79 Z751 79),(R Z5521 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2121,Z6890,Z2121,Z2121⟩,⟨(R u63 Z3126 63),Z7842,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4743 u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1285 u90 90),(R Z5777 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2384,Z7101,Z2384,Z2384⟩,Z3357⟩,⟨⟨(R u65 Z450 65),Z4964,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1506,(R Z6203 u82 82),Z1506,Z1506⟩,⟨Z2647,(R Z7244 u82 82),Z2647,Z2647⟩,Z3641⟩,⟨⟨(R u79 Z660 79),Z5136,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6752 u82 82) u92 92),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2984,(R Z7634 u92 92),Z2984,Z2984⟩,(R Z3978 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5561 u90 90) u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2147 44),(R Z6920 u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3200,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4815 u72 72) u90 90),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1302,(R Z5837 u103 103),Z1302,Z1302⟩,⟨(R u49 Z2522 49),Z7122,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3460⟩,⟨⟨(R Z506 u90 90),Z4990,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1530,(R Z6455 u92 92),Z1530,Z1530⟩,⟨(R u113 Z2733 113),(R Z7292 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3725⟩,⟨⟨Z704,(R Z5190 u120 120),Z704,Z704⟩,⟨(R Z1892 u38 38),Z6809,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3024 63),(R Z7683 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u84 Z952 84),(R (R Z5609 u100 100) u103 103),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6970,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3224,(R Z4524 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4542 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5635 u106 106) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u44 Z2244 44),(R Z6976 u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3229⟩,⟨⟨(R u1 Z206 1),(R (R Z4821 u72 72) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1307,(R (R Z5851 u106 106) u120 120),Z1307,Z1307⟩,⟨(R u113 Z2528 113),Z7131,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5002 u100 100),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1549 u90 90),Z6495,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2745 113),Z7351,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3737⟩,⟨⟨Z710,(R (R Z5424 u90 90) u106 106),Z710,Z710⟩,⟨(R u102 Z1905 102),(R Z6820 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3049 127),Z7693,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4638 u103 103) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1086 22),(R Z5712 u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z4865 u72 72) u100 100) u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1401,(R Z6035 u82 82),Z1401,Z1401⟩,⟨(R u49 Z2546 49),(R Z7186 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3561⟩,⟨⟨Z579,(R (R Z5033 u103 103) u120 120),Z579,Z579⟩,⟨(R Z1630 u24 24),Z6615,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2850 127),Z7442,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3813⟩,⟨⟨(R u15 Z732 15),Z5501,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1970 102),Z6852,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3093,Z7757,Z3093,Z3093⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,(R (R Z5762 u100 100) u103 103),Z1181,Z1181⟩,⟨Z2367,Z7057,Z2367,Z2367⟩,(R u127 Z3297 127)⟩,⟨⟨Z406,Z4908,Z406,Z406⟩,⟨Z1494,(R Z6121 u92 92),Z1494,Z1494⟩,⟨(R u49 Z2607 49),(R Z7226 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3615⟩,⟨⟨(R u15 Z622 15),(R (R Z5105 u90 90) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1735 u38 38),Z6721,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2946 113),Z7588,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩,⟨⟨(R u15 Z761 15),(R (R Z5535 u90 90) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R Z6902 u82 82),Z2135,Z2135⟩,(R u127 Z3152 127),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4749 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1291,(R (R Z5787 u100 100) u120 120),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7108 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3397⟩,⟨⟨Z472,(R (R Z4971 u90 90) u103 103),Z472,Z472⟩,⟨(R u22 Z1511 22),(R Z6231 u82 82),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2671 u20 20),(R Z7251 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3649⟩,⟨⟨Z688,Z5147,Z688,Z688⟩,⟨(R u44 Z1820 44),(R Z6762 u82 82),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2991,(R Z7646 u92 92),Z2991,Z2991⟩,(R Z4006 u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5574 u90 90) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2152 44),Z6935,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3209,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R Z5653 u100 100),Z1049,Z1049⟩,⟨(R u44 Z2251 44),(R Z6981 u92 92),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z226 65),(R Z4827 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,Z5955,Z1364,Z1364⟩,⟨(R u113 Z2532 113),Z7136,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3496⟩,⟨⟨(R u79 Z539 79),(R Z5009 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6531,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u22 Z2757 22),Z7422,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3745⟩,⟨⟨Z715,(R Z5457 u106 106),Z715,Z715⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6828 u92 92),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3057 127),Z7703,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4656 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1096 22),(R (R Z5725 u103 103) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2326,Z7035,Z2326,Z2326⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4877 u72 72) u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1410,(R Z6055 u92 92),Z1410,Z1410⟩,⟨(R u49 Z2550 49),(R Z7192 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3577⟩,⟨⟨Z586,(R Z5040 u106 106),Z586,Z586⟩,⟨(R Z1655 u92 92),Z6659,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7458,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R u15 Z741 15),(R (R Z5511 u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,Z6879,Z2083,Z2083⟩,⟨(R Z3119 u92 92),Z7766,(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4732,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1236,(R (R Z5767 u100 100) u103 103),Z1236,Z1236⟩,⟨(R (R Z2372 u38 38) u48 48),Z7071,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3320⟩,⟨⟨(R u65 Z434 65),(R Z4918 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,Z6139,Z1499,Z1499⟩,⟨(R u113 Z2622 113),(R (R Z7230 u82 82) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3619⟩,⟨⟨(R u79 Z646 79),(R (R Z5112 u90 90) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R Z6731 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2955 113),Z7604,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5543 u90 90) u100 100) u103 103),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u44 Z2140 44),(R Z6907 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3164 127),(R Z4380 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4758 u72 72) u100 100),Z141,Z141⟩,⟨Z1295,(R (R (R Z5820 u103 103) u106 106) u120 120),Z1295,Z1295⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z7114 u92 92),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3418⟩,⟨⟨Z481,(R Z4978 u90 90),Z481,Z481⟩,⟨(R u22 Z1515 22),Z6311,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7262 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3665⟩,⟨⟨Z692,(R Z5155 u100 100),Z692,Z692⟩,⟨(R u44 Z1827 44),Z6782,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z3013 u90 90),(R Z7651 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R Z939 u20 20),(R Z5586 u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2156,Z6943,Z2156,Z2156⟩,Z3215,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4564 u100 100) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1071 u86 86),(R Z5670 u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2258 44),Z6991,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z4842 u72 72) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1389 u92 92),Z5991,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2536 113),Z7161,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3521⟩,⟨⟨(R u79 Z550 79),(R (R Z5014 u100 100) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6555,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2787 102),(R Z7428 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3765⟩,⟨⟨Z719,(R Z5471 u100 100),Z719,Z719⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6836,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3068,Z7728,Z3068,Z3068⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4670 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R Z5733 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2343 u111 111),(R (R Z7041 u82 82) u92 92),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4886 u72 72) u106 106) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1420 u20 20),Z6071,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2570 113),(R Z7200 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3587⟩,⟨⟨(R Z613 u108 108),(R Z5054 u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6699,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,Z7488,Z2912,Z2912⟩,Z3847⟩,⟨⟨(R u79 Z747 79),(R (R Z5518 u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2105,(R Z6884 u82 82),Z2105,Z2105⟩,⟨(R (R Z3123 u92 92) u108 108),Z7794,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4739 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1274,(R (R Z5772 u100 100) u106 106),Z1274,Z1274⟩,⟨(R u112 Z2378 112),Z7096,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3328⟩,⟨⟨(R u65 Z446 65),Z4953,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z6163,Z1503,Z1503⟩,⟨(R u113 Z2634 113),(R (R Z7236 u82 82) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩,⟨⟨(R u79 Z657 79),Z5126,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,Z6746,Z1788,Z1788⟩,⟨Z2977,Z7631,Z2977,Z2977⟩,Z3885⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R Z5550 u90 90) u100 100),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2144,(R Z6915 u82 82),Z2144,Z2144⟩,Z3177,(R (R Z4396 u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4811 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1299,(R Z5827 u103 103),Z1299,Z1299⟩,⟨(R u49 Z2511 49),Z7118,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3455⟩,⟨⟨Z485,(R Z4984 u106 106),Z485,Z485⟩,⟨Z1519,Z6347,Z1519,Z1519⟩,⟨(R u113 Z2727 113),(R Z7288 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3697⟩,⟨⟨Z697,(R (R Z5175 u106 106) u120 120),Z697,Z697⟩,⟨Z1834,Z6791,Z1834,Z1834⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7674 u92 92),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u84 Z949 84),(R Z5605 u120 120),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2229,Z6960,Z2229,Z2229⟩,Z3221,(R Z4514 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4584 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1082 22),Z5707,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u44 Z2265 44) u48 48),Z6999,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,(R u127 Z3249 127)⟩,⟨⟨Z258,(R Z4853 u72 72),Z258,Z258⟩,⟨Z1395,Z6019,Z1395,Z1395⟩,⟨(R u49 Z2542 49),Z7171,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3538⟩,⟨⟨(R u79 Z557 79),(R Z5019 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,Z6571,Z1606,Z1606⟩,⟨(R u63 Z2814 63),(R Z7433 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨Z723,(R (R Z5491 u106 106) u120 120),Z723,Z723⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6844,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3086,Z7737,Z3086,Z3086⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4684 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1161 88),Z5741,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2348,(R Z7047 u82 82),Z2348,Z2348⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4893 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1479,Z6095,Z1479,Z1479⟩,⟨(R Z2593 u82 82),(R Z7218 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3595⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z5100,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6714 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2930 49),(R Z7576 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3860⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5522 u90 90) u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z2130 u106 106),Z6891,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3127 63),Z7851,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4744 u72 72) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1286 u90 90),(R Z5778 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7104,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3359⟩,⟨⟨(R u65 Z452 65),(R Z4966 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1507,(R Z6211 u82 82),Z1507,Z1507⟩,⟨Z2652,(R Z7245 u82 82),Z2652,Z2652⟩,Z3642⟩,⟨⟨Z669,Z5137,Z669,Z669⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6753 u82 82),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2986,(R Z7640 u92 92),Z2986,Z2986⟩,(R Z3990 u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5564 u90 90) u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2148 44),Z6921,(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3201,Z4428⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4816 u72 72) u90 90) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1303,(R Z5841 u106 106),Z1303,Z1303⟩,⟨(R u49 Z2524 49),Z7125,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨(R Z507 u106 106),Z4991,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1536,(R Z6459 u92 92),Z1536,Z1536⟩,⟨(R u113 Z2738 113),(R Z7295 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3726⟩,⟨⟨Z705,(R Z5191 u120 120),Z705,Z705⟩,⟨(R Z1893 u38 38),Z6816,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3025 63),(R Z7685 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4052⟩,⟨⟨Z969,(R (R Z5614 u100 100) u120 120),Z969,Z969⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6971 u92 92),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3225,(R Z4526 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4544 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5636 u106 106),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u44 Z2245 44),(R Z6978 u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1308,(R Z5852 u106 106),Z1308,Z1308⟩,⟨(R u113 Z2529 113),Z7133,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨Z512,(R Z5004 u103 103),Z512,Z512⟩,⟨(R Z1550 u86 86),Z6499,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2750,Z7397,Z2750,Z2750⟩,Z3739⟩,⟨⟨Z711,(R Z5429 u90 90),Z711,Z711⟩,⟨(R u102 Z1906 102),(R Z6825 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3050 127),Z7694,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4642 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1093 22),(R (R Z5714 u100 100) u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2300,Z7031,Z2300,Z2300⟩,(R u127 Z3257 127)⟩,⟨⟨Z300,(R (R Z4866 u72 72) u100 100),Z300,Z300⟩,⟨Z1404,Z6039,Z1404,Z1404⟩,⟨(R u49 Z2547 49),(R Z7189 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩,⟨⟨(R u44 Z580 44),(R Z5034 u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1631 u24 24),Z6619,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7444,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3823⟩,⟨⟨(R u15 Z734 15),(R Z5506 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1975 102),Z6853,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3099,Z7758,Z3099,Z3099⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5763 u100 100) u103 103),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2369 u38 38) u48 48),Z7067,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u1 Z414 1),Z4910,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z6123 u92 92),Z1495,Z1495⟩,⟨(R u49 Z2609 49),(R (R Z7227 u82 82) u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3616⟩,⟨⟨(R u15 Z631 15),(R (R Z5107 u90 90) u103 103),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1736,Z6728,Z1736,Z1736⟩,⟨(R u113 Z2947 113),Z7591,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩,⟨⟨(R u15 Z763 15),(R (R Z5539 u90 90) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z2137 44),(R Z6904 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3153 127),Z4362⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4750 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1292,(R Z5788 u100 100),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7109 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3399⟩,⟨⟨Z475,(R (R Z4972 u90 90) u106 106),Z475,Z475⟩,⟨Z1512,Z6255,Z1512,Z1512⟩,⟨(R Z2673 u20 20),(R Z7254 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3651⟩,⟨⟨Z689,(R (R Z5149 u100 100) u103 103),Z689,Z689⟩,⟨Z1821,(R Z6763 u82 82),Z1821,Z1821⟩,⟨Z2992,(R Z7648 u92 92),Z2992,Z2992⟩,(R Z4008 u72 72)⟩,⟨⟨(R Z888 u20 20),(R Z5576 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2153,Z6936,Z2153,Z2153⟩,Z3210,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4552,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,(R Z5656 u106 106),Z1063,Z1063⟩,⟨(R u44 Z2252 44),Z6982,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z227 65),(R (R Z4828 u72 72) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1366,Z5959,Z1366,Z1366⟩,⟨(R u113 Z2533 113),Z7142,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3498⟩,⟨⟨(R u79 Z543 79),Z5010,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6535,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2764,(R Z7423 u92 92),Z2764,Z2764⟩,Z3746⟩,⟨⟨Z716,(R (R Z5466 u100 100) u106 106),Z716,Z716⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6829,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3061 127),Z7719,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4662 u106 106) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5727 u103 103),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2327,Z7036,Z2327,Z2327⟩,Z3264⟩,⟨⟨(R u15 Z320 15),(R (R Z4881 u72 72) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1413,Z6059,Z1413,Z1413⟩,⟨(R u49 Z2551 49),(R Z7193 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3578⟩,⟨⟨Z593,(R Z5041 u106 106),Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6663,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7459,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3830⟩,⟨⟨(R u79 Z742 79),(R (R Z5513 u90 90) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2084,Z6881,Z2084,Z2084⟩,⟨(R (R Z3120 u92 92) u108 108),Z7767,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4733 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1239,(R (R Z5768 u100 100) u106 106),Z1239,Z1239⟩,⟨(R Z2373 u38 38),Z7080,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3324⟩,⟨⟨(R u65 Z437 65),Z4919,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,Z6147,Z1500,Z1500⟩,⟨(R u113 Z2623 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩,⟨⟨(R u79 Z647 79),(R Z5113 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R Z6736 u92 92),Z1770,Z1770⟩,⟨(R u113 Z2956 113),Z7622,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2141,(R Z6908 u82 82),Z2141,Z2141⟩,(R u127 Z3165 127),(R (R Z4381 u90 90) u100 100)⟩⟩,⟨⟨⟨Z146,(R (R Z4761 u72 72) u106 106),Z146,Z146⟩,⟨Z1296,(R (R Z5821 u103 103) u106 106),Z1296,Z1296⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7115 u92 92),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3420⟩,⟨⟨Z482,Z4980,Z482,Z482⟩,⟨Z1516,Z6315,Z1516,Z1516⟩,⟨Z2700,(R Z7263 u82 82),Z2700,Z2700⟩,Z3666⟩,⟨⟨Z694,(R Z5156 u100 100),Z694,Z694⟩,⟨Z1828,Z6783,Z1828,Z1828⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7657 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R Z940 u20 20),(R Z5598 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2189,Z6944,Z2189,Z2189⟩,Z3216,(R Z4502 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4572 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u86 86),(R Z5671 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2262 44),Z6992,(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u63 Z3244 63)⟩,⟨⟨Z244,(R Z4847 u72 72),Z244,Z244⟩,⟨(R Z1390 u92 92),Z5995,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2537 113),Z7162,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3528⟩,⟨⟨(R u79 Z551 79),(R Z5015 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6559,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2796 102),(R Z7430 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3767⟩,⟨⟨Z720,(R Z5472 u100 100),Z720,Z720⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6837,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3071,Z7730,Z3071,Z3071⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4672 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1156 88),(R (R Z5735 u106 106) u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2344 u111 111),(R Z7042 u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3269 63)⟩,⟨⟨Z354,(R (R Z4887 u72 72) u106 106),Z354,Z354⟩,⟨Z1470,Z6079,Z1470,Z1470⟩,⟨(R u113 Z2572 113),(R Z7201 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3589⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5055 u120 120),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6703,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2914 49),(R Z7567 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3848⟩,⟨⟨(R u79 Z748 79),(R Z5519 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,Z6886,Z2108,Z2108⟩,⟨Z3124,Z7796,Z3124,Z3124⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4740 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1282 u90 90),(R (R Z5773 u100 100) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u102 Z2382 102),Z7097,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3351⟩,⟨⟨(R u65 Z447 65),(R Z4956 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,(R Z6195 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2635 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩,⟨⟨(R u79 Z658 79),Z5127,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z6747,Z1789,Z1789⟩,⟨Z2978,Z7632,Z2978,Z2978⟩,Z3886⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z5559 u90 90) u103 103) u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2145,(R Z6916 u82 82),Z2145,Z2145⟩,Z3194,(R (R Z4410 u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4813 u72 72) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1300,(R (R Z5829 u103 103) u120 120),Z1300,Z1300⟩,⟨(R u49 Z2515 49),Z7119,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3456⟩,⟨⟨Z486,(R Z4988 u120 120),Z486,Z486⟩,⟨(R u22 Z1520 22),Z6411,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2731 113),(R Z7290 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3701⟩,⟨⟨Z702,(R Z5176 u106 106),Z702,Z702⟩,⟨(R u44 Z1838 44),(R Z6806 u92 92),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z3018,(R Z7676 u92 92),Z3018,Z3018⟩,(R Z4042 u72 72)⟩,⟨⟨(R u84 Z950 84),Z5606,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2230,Z6968,Z2230,Z2230⟩,Z3222,(R Z4516 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4588 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1083 22),(R (R Z5709 u100 100) u103 103),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u44 Z2266 44),Z7000,(R u44 Z2266 44),(R u44 Z2266 44)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u22 Z261 22),(R Z4857 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1397,Z6023,Z1397,Z1397⟩,⟨(R u49 Z2543 49),Z7172,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3540⟩,⟨⟨Z562,(R Z5020 u100 100),Z562,Z562⟩,⟨(R Z1627 u24 24),Z6579,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2815 63),Z7434,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3793⟩,⟨⟨(R u15 Z726 15),(R Z5492 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6845,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u44 Z3087 44),Z7738,(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1162 88),(R Z5750 u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2354,(R Z7051 u82 82),Z2354,Z2354⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4901 u72 72) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1481,Z6099,Z1481,Z1481⟩,⟨Z2594,(R Z7221 u82 82),Z2594,Z2594⟩,Z3596⟩,⟨⟨Z618,(R Z5102 u90 90),Z618,Z618⟩,⟨Z1712,Z6716,Z1712,Z1712⟩,⟨(R u49 Z2932 49),(R Z7577 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩,⟨⟨Z758,(R Z5530 u90 90),Z758,Z758⟩,⟨(R Z2131 u106 106),Z6899,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3128 63),Z7852,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4745 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,(R (R Z5780 u100 100) u120 120),Z1287,Z1287⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7105,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3392⟩,⟨⟨Z459,(R Z4967 u90 90),Z459,Z459⟩,⟨(R u22 Z1508 22),(R Z6219 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2658,(R Z7246 u82 82),Z2658,Z2658⟩,Z3644⟩,⟨⟨Z671,(R Z5138 u100 100),Z671,Z671⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6754 u82 82),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2988,(R Z7641 u92 92),Z2988,Z2988⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5565 u90 90) u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2149 44),Z6930,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3202,(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R (R Z4818 u72 72) u90 90) u103 103),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1304,(R (R Z5844 u106 106) u120 120),Z1304,Z1304⟩,⟨(R u113 Z2525 113),Z7126,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3464⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4995 u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1542,(R Z6471 u92 92),Z1542,Z1542⟩,⟨(R u113 Z2739 113),Z7305,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3729⟩,⟨⟨Z707,Z5192,Z707,Z707⟩,⟨(R Z1894 u38 38),Z6817,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3030 63),(R Z7687 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4062⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z5615 u100 100),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6972 u92 92),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3226,Z4530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22048 ok22048)
