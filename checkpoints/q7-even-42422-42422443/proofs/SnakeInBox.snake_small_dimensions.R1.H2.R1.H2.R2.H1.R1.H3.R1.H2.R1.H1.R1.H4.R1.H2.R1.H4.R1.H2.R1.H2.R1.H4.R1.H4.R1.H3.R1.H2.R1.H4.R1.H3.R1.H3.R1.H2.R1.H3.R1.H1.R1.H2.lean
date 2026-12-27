import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33973 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277173) (lf 114360349851686) (lf 90117)) (node (lf 10805813401) (lf 702645109585575960) (lf 10805813401) (lf 10805813401)) (node (lf 129206509478091) (lf 1062924286098661384) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248952553) (lf 765686708007419912) (lf 17248952553) (lf 17248952553))) (node (node (lf 83572078723204) (lf 1008895936929988632) (lf 1062947375842558002) (lf 83572078723204)) (node (lf 15906152589) (lf 819740898920677404) (lf 15906152589) (lf 15906152589)) (node (lf 12618104422856248672278) (lf 14966226964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 6789140486433576091660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224988445433233416) (lf 837769597188259894) (lf 111058459639868) (lf 1224988445433233416)) (node (lf 101716973740197) (lf 1008905279020531764) (lf 101716973740197) (lf 101716973740197)) (node (lf 2105569) (lf 114362028589112) (lf 2105569) (lf 2105569)) (node (lf 3293453) (lf 1062926485658894348) (lf 3293453) (lf 3293453))) (node (node (lf 12416393353) (lf 1135026965952036954) (lf 12416393353) (lf 12416393353)) (node (lf 1126004372998078634) (lf 1008923970718318664) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16846266603) (lf 15570960479) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 1044926384021225508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1062963872409681958) (lf 1597587)) (node (lf 3557072901) (lf 8264952076524132401176) (lf 3557072901) (lf 3557072901)) (node (lf 130306155323595) (lf 76972189777932) (lf 130306155323595) (lf 130306155323595)) (node (lf 13724918087124272316468) (lf 7305739390291907379208) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476885643) (lf 918823944650850332) (lf 1062963873214988338) (lf 11476885643)) (node (lf 1433745) (lf 1134992876326420508) (lf 1433745) (lf 1433745)) (node (lf 136354475983000) (lf 105014366978084) (lf 136354475983000) (lf 136354475983000)) (node (lf 974959) (lf 747674511742386188) (lf 974959) (lf 974959))) (node (node (lf 14027071633) (lf 918836589504331834) (lf 1062960569982206020) (lf 14027071633)) (node (lf 135802102669479) (lf 9150593965840568942644) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 13959422012) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 93466273333268) (lf 3375389) (lf 3375389))) (node (node (lf 14698111115) (lf 684626313029550096) (lf 14698111115) (lf 14698111115)) (node (lf 4094107681) (lf 8265123241897275113548) (lf 4094107681) (lf 4094107681)) (node (lf 13429788191944845590604) (lf 129757942218847) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342667) (lf 7305739405685070168100) (lf 3342667) (lf 3342667)))) (node (node (node (lf 90169349832837) (lf 878300893047848976) (lf 93463052255274) (lf 90169349832837)) (node (lf 1035927981531652258) (lf 927825091357114392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405666967751) (lf 1062926485121916940) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880247) (lf 127552476184584) (lf 16577880247) (lf 16577880247))) (node (node (lf 13758472331) (lf 878300895061114926) (lf 101160573239352) (lf 13758472331)) (node (lf 100617462112403) (lf 6862999539014284247086) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794253) (lf 122606687125542) (lf 1794253) (lf 1794253)) (node (lf 9445859000902036996286) (lf 828739301813977100) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182728842672787832836) (lf 123151745351715) (lf 114362497794118) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 9150512902146787754038) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241445) (lf 6376013892) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 4563894292) (lf 3326245) (lf 3326245))) (node (node (lf 87971467575436) (lf 7527082309176361648144) (lf 87971467575436) (lf 87971467575436)) (node (lf 11953940561512800755778) (lf 15570821215) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584211047) (lf 7453115184498247565320) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 936857585150640164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 1135014318145765392) (lf 8707773023381373927466) (lf 7305658333200028598407)) (node (lf 10994520702000933650442) (lf 9298167903037351002136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 132506252353681) (lf 6375899156) (lf 132506252353681) (lf 132506252353681)) (node (lf 17249018041) (lf 127552476577800) (lf 17249018041) (lf 17249018041))) (node (node (lf 5301723143) (lf 1135002774548742190) (lf 1062977067757174840) (lf 5301723143)) (node (lf 33538661834789) (lf 8855446057362144362542) (lf 33538661834789) (lf 33538661834789)) (node (lf 1135030266031079580) (lf 105014769909802) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 1157563659344281824) (lf 127552744620044) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14429905047) (lf 981897981551394894) (lf 129756331671660) (lf 14429905047)) (node (lf 136351858475188) (lf 9150593969139103825978) (lf 136351858475188) (lf 136351858475188)) (node (lf 15503777959) (lf 1062958376529264710) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 127556636950548) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 1116971880478736400) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 105012487749640) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8855513644349823500462) (lf 6789140484234552836104) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309923) (lf 936842192121839654) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 114360349917222) (lf 1106053)) (node (lf 15100813457) (lf 9150287705672744402968) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 122604674252808) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 8707628889501600137224) (lf 1990771) (lf 1990771))) (node (node (lf 1006739467) (lf 1116999920173121560) (lf 97862038356018) (lf 1006739467)) (node (lf 61026049810471) (lf 9297978754052024352796) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650839) (lf 860288694903832612) (lf 16577650839) (lf 16577650839)) (node (lf 68727329366077) (lf 1044925282898968588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731956877) (lf 927848737836482614) (lf 13959594044) (lf 9731956877)) (node (lf 101167217918116) (lf 7600977391653600460852) (lf 101167217918116) (lf 101167217918116)) (node (lf 876645) (lf 127555697631288) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 90164517175316) (lf 3440913) (lf 3440913))) (node (node (lf 3959660571) (lf 1117015865977405536) (lf 3959660571) (lf 3959660571)) (node (lf 4094124085) (lf 1080983764853276744) (lf 4094124085) (lf 4094124085)) (node (lf 16040943787) (lf 129757339058284) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 765702100633337892) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 127554489843750) (lf 1409359877)) (node (lf 1026919682161262724) (lf 6863008534118911098904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906513101) (lf 122604942295052) (lf 15906513101) (lf 15906513101)) (node (lf 8121147507) (lf 8707691939896383438856) (lf 8121147507) (lf 8121147507))) (node (node (lf 1155085) (lf 963877533110681628) (lf 1062977067354521650) (lf 1155085)) (node (lf 16107552912) (lf 8265060165114212745244) (lf 16107552912) (lf 16107552912)) (node (lf 12765696389844703002650) (lf 127558315442212) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105583) (lf 7453250294686092181516) (lf 2105583) (lf 2105583))) (node (node (lf 1812111379) (lf 981886984287633466) (lf 129756331606084) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 9298276004821570879540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 15570821180) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 114361155076116) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 8855121781696298680336) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441222253529727008) (lf 9298167931624653324364) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16980484331) (lf 15571083380) (lf 16980484331) (lf 16980484331)) (node (lf 3490127) (lf 828752499174735908) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 107212047974416) (lf 93466273480746) (lf 2617319431)) (node (lf 3825524773) (lf 1134990677303164952) (lf 3825524773) (lf 3825524773)) (node (lf 8191291231262545068174) (lf 105014366601236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150697582724241866934) (lf 936859782294880264) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13758505101) (lf 918829992434565166) (lf 936857586492817464) (lf 13758505101)) (node (lf 102816619585683) (lf 9297969756748374245422) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698520733) (lf 127558315458598) (lf 14698520733) (lf 14698520733)) (node (lf 1056893) (lf 1044936278015410188) (lf 1056893) (lf 1056893))) (node (node (lf 10182836931263069331460) (lf 136352529055816) (lf 1062958371496099910) (lf 10182836931263069331460)) (node (lf 3825639449) (lf 9150666024534118629430) (lf 3825639449) (lf 3825639449)) (node (lf 7449927719) (lf 129755190755396) (lf 7449927719) (lf 7449927719)) (node (lf 3457321) (lf 15569747988) (lf 3457321) (lf 3457321))) (node (node (lf 221207) (lf 9297969740255699828752) (lf 221207) (lf 221207)) (node (lf 11953940561512599404548) (lf 105012487421960) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927759) (lf 8707493781512778776584) (lf 7449927759) (lf 7449927759)) (node (lf 3539291) (lf 8707773020082839044132) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40133315338247) (lf 878297595049787416) (lf 1062977066817650730) (lf 40133315338247)) (node (lf 12550791339) (lf 6641611578635998052380) (lf 12550791339) (lf 12550791339)) (node (lf 8855446076609906966672) (lf 111063492804628) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389615707) (lf 765688905285664780) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 878304193998700596) (lf 111055641018428) (lf 11745239183)) (node (lf 64324987412517) (lf 7527091336166825705524) (lf 64324987412517) (lf 64324987412517)) (node (lf 778327) (lf 105015306387506) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 1044943974596919308) (lf 3260675) (lf 3260675))) (node (node (lf 31337759285257) (lf 1117005970372755534) (lf 31337759285257) (lf 31337759285257)) (node (lf 136351858458776) (lf 9298276008120105762874) (lf 136351858458776) (lf 136351858458776)) (node (lf 1117024664621465828) (lf 122609506795594) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 111058459639828) (lf 3424567) (lf 3424567))) (node (node (lf 1564815) (lf 9150503874056812068880) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 1004411577682149384) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713644) (lf 1044925282630533128) (lf 202317723713644) (lf 202317723713644)) (node (lf 3260781) (lf 801731997700866086) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 91267250290726) (lf 1597573)) (node (lf 319523) (lf 7527055291976643887128) (lf 319523) (lf 319523)) (node (lf 8634058123378647646346) (lf 860277698176778252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 7453286321284087955464) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033287691) (lf 810737553593761820) (lf 936857586090164274) (lf 5033287691)) (node (lf 11745452199) (lf 8855274910680699322396) (lf 11745452199) (lf 11745452199)) (node (lf 1761433) (lf 122606552907812) (lf 1761433) (lf 1761433)) (node (lf 16980599021) (lf 6789149493632830849036) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731940489) (lf 1008906383028650038) (lf 15570206780) (lf 9731940489)) (node (lf 31339772796967) (lf 8265069185507607035956) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 12818350140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 91263491948564) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 1135039058432458864) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 1117024657037197384) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224444023324234301610) (lf 15570821202) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 6789203550022498926628) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 107212852977692) (lf 7453286339975785627690) (lf 2483134469)) (node (lf 6912663591) (lf 8855256894083166552088) (lf 6912663591) (lf 6912663591)) (node (lf 61028197556295) (lf 114358605307916) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896983) (lf 114358336585736) (lf 7986896983) (lf 7986896983))) (node (node (lf 9887580933094851559428) (lf 1008913529384468508) (lf 891813885987225656) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 9298086840443081441308) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698504347) (lf 105014367256612) (lf 14698504347) (lf 14698504347)) (node (lf 2056431) (lf 801717703512834060) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 1116994973108994106) (lf 129757942218820) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 918834384642572342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 7785406524) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 101159096746004) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 6862891436130552741904) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 9150593980134220103758) (lf 565315) (lf 565315)) (node (lf 16980517101) (lf 6051162634893771505672) (lf 16980517101) (lf 16980517101)) (node (lf 3227987) (lf 127554355167268) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10134560903) (lf 927848735286345744) (lf 127554757885994) (lf 10134560903)) (node (lf 1333096278577676296) (lf 8855355973274968883224) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 123709085573325) (lf 122606955347988) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583224) (lf 114358336765960) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7526974222789667537028) (lf 963877534318641198) (lf 936859785516105784) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 918829986596061230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843357) (lf 122606687518758) (lf 1843357) (lf 1843357)) (node (lf 8657969249) (lf 891789696731414540) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838675991) (lf 927853686511222860) (lf 127556905484362) (lf 5838675991)) (node (lf 991289) (lf 1116994970222919738) (lf 991289) (lf 991289)) (node (lf 16040927463) (lf 7785406532) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 13959200788) (lf 3260715) (lf 3260715))) (node (node (lf 1319067) (lf 7527109330774125920272) (lf 1319067) (lf 1319067)) (node (lf 47833655336967) (lf 738665112055087112) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175194343) (lf 828737101985120264) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 114360216092708) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899086345) (lf 878304192119652376) (lf 936849889508655154) (lf 4899086345)) (node (lf 8633913991695749628042) (lf 6862999529118679597084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 6376013844) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599019) (lf 76970377510924) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 963877534721294388) (lf 7785185340) (lf 11745222791)) (node (lf 64325524332597) (lf 837768491569725492) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827031) (lf 122607492546610) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 909804098328018956) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345598984) (lf 1008923977362178134) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67623924949035) (lf 1008918473160097864) (lf 67623924949035) (lf 67623924949035)) (node (lf 136355549880550) (lf 127558315753546) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506491) (lf 129757942218772) (lf 3506491) (lf 3506491))) (node (node (lf 270365) (lf 8855446040869469945872) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 122609506254856) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192107241) (lf 747672308961034248) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375473) (lf 828753595465138214) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 936859784308146214) (lf 1597575)) (node (lf 1368227) (lf 810731500642664472) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 860280996711710732) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867123) (lf 8707664918298619166728) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 891810590539431986) (lf 11476770955)) (node (lf 16040452263) (lf 927827290380369948) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 909817291058266148) (lf 2040033) (lf 2040033)) (node (lf 1056879) (lf 936839991353720844) (lf 1056879) (lf 1056879))) (node (node (lf 14026940557) (lf 1116999922186387510) (lf 1062958370958917700) (lf 14026940557)) (node (lf 101717107957927) (lf 8855401024664405458996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 108858027065404) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 93462515236884) (lf 3375385) (lf 3375385))) (node (node (lf 14698127515) (lf 6420151563962208682000) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 9150512914241415659596) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930637) (lf 12818743378) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490121) (lf 1044932981091090468) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630814725) (lf 878285499884830736) (lf 828755794488393770) (lf 4630814725)) (node (lf 100617059360903) (lf 7527109335172172431384) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 127556167761932) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130791) (lf 74774575808520) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797112474035109892) (lf 1116999920441557020) (lf 101162854875192) (lf 9887797112474035109892)) (node (lf 92487031319406406334308386) (lf 9298167905236374257692) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1843419) (lf 860285396503117862) (lf 1843419) (lf 1843419)) (node (lf 2023647) (lf 1044932979480477708) (lf 2023647) (lf 2023647))) (node (node (lf 29139004465171) (lf 112163272884296) (lf 909835981883523142) (lf 29139004465171)) (node (lf 3825655833) (lf 1116992771199664182) (lf 3825655833) (lf 3825655833)) (node (lf 7852564549) (lf 122609103093828) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 114361557778452) (lf 3195173) (lf 3195173))) (node (node (lf 10478020865789331144716) (lf 9150287701274697891856) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630403) (lf 9298240000213807661152) (lf 1630403) (lf 1630403)) (node (lf 16980484301) (lf 6789032397843495747592) (lf 16980484301) (lf 16980484301)) (node (lf 3359063) (lf 114360215699492) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 1080953530431176720) (lf 936857585553293354) (lf 13355835527)) (node (lf 162731479302152) (lf 9150512885654113337368) (lf 162731479302152) (lf 162731479302152)) (node (lf 123709085573265) (lf 12818284564) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905775456441) (lf 127552476299272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154255887) (lf 1080959579020197934) (lf 127557308973112) (lf 3154255887)) (node (lf 33538930286643) (lf 9150503890549486485550) (lf 33538930286643) (lf 33538930286643)) (node (lf 2072781) (lf 122606955495466) (lf 2072781) (lf 2072781)) (node (lf 17249050865) (lf 1062926485121630220) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282175639) (lf 1080976071694614604) (lf 15570960466) (lf 12282175639)) (node (lf 136901614297269) (lf 8855355991966666555450) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911047) (lf 108858027163718) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 7785185300) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 927820693310603280) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 860280996443275272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 114358336258056) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 6789167522324991524902) (lf 3539297) (lf 3539297)))) (node (node (node (lf 84122371432581) (lf 927848735823216664) (lf 891810587452342322) (lf 84122371432581)) (node (lf 11476967565) (lf 8855247889082935050268) (lf 11476967565) (lf 11476967565)) (node (lf 12470512453668770955282) (lf 129755190755348) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315707) (lf 127552744226828) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 1116991674574110772) (lf 108859436351548) (lf 1187857)) (node (lf 33538661720085) (lf 9150422829054728552500) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585337444088922144) (lf 105015708975160) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326217) (lf 114358605479948) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 1135024766928781398) (lf 12416393367) (lf 12416393367)) (node (lf 138001260109995) (lf 963883575726948424) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742795) (lf 13960208466) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 747687702123823140) (lf 3440961) (lf 3440961))) (node (node (lf 6509830169) (lf 6420169582758764707864) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 127556167729160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507057856721) (lf 747672312719130632) (lf 132507057856721) (lf 132507057856721)) (node (lf 3506545) (lf 828753598686363686) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 127554489384998) (lf 155653)) (node (lf 10805813393) (lf 7526974227183351070744) (lf 10805813393) (lf 10805813393)) (node (lf 113813212455051) (lf 1062972116733624328) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175145169) (lf 7453250292487068925960) (lf 16175145169) (lf 16175145169))) (node (node (lf 83572548509830) (lf 1008913529116033048) (lf 97864319991858) (lf 83572548509830)) (node (lf 129753781928076) (lf 7527091322972686172188) (lf 129753781928076) (lf 129753781928076)) (node (lf 12618104422856248573974) (lf 860278799299035172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 738667309266403340) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971784716) (lf 107214598111286) (lf 13959315516) (lf 1224996691971784716)) (node (lf 101167217918116) (lf 1080962874132201524) (lf 101167217918116) (lf 101167217918116)) (node (lf 1843361) (lf 114361558097976) (lf 1843361) (lf 1843361)) (node (lf 3326221) (lf 801730896981164052) (lf 3326221) (lf 3326221))) (node (node (lf 828750302635278472) (lf 1080987066810892384) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004372998078618) (lf 1080981565829988424) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906726091) (lf 15571083472) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 8707610890496253411364) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 114360350310438) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 8855247886883911794712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724082829) (lf 122604942229516) (lf 114912724082829) (lf 114912724082829)) (node (lf 13724936101522781798452) (lf 7453313342881852227592) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624369291) (lf 918841536836894748) (lf 114361155616818) (lf 13624369291)) (node (lf 1974447) (lf 7600977378459460927516) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 122606553022500) (lf 1794139) (lf 1794139)) (node (lf 14093889000144529899614) (lf 6789167508031340363788) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 7674566190327676371080) (lf 927843788759089210) (lf 111058459639876) (lf 7674566190327676371080)) (node (lf 100617327796375) (lf 9298167918430513791028) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 12818464828) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 828760191729549332) (lf 3391773) (lf 3391773))) (node (node (lf 14698373275) (lf 7526956208386795044880) (lf 14698373275) (lf 14698373275)) (node (lf 8657543225) (lf 9150566957436944203852) (lf 8657543225) (lf 8657543225)) (node (lf 13429788193594314358860) (lf 129757943160940) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359055) (lf 936849888569131044) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 819744752043212816) (lf 909820588183748650) (lf 1105927)) (node (lf 1035923583015338118) (lf 1008889885857742872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858267791) (lf 105012756643852) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577781975) (lf 1062924286098440200) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 819750800632234030) (lf 127555697410104) (lf 86321394720901)) (node (lf 133602945179827) (lf 7527082325669036064814) (lf 133602945179827) (lf 133602945179827)) (node (lf 2072795) (lf 122609506500646) (lf 2072795) (lf 2072795)) (node (lf 8658067577) (lf 7305739392490930634764) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182836931263069331474) (lf 123158389325896) (lf 127556637048902) (lf 10182836931263069331474)) (node (lf 466997) (lf 8265105215404137693238) (lf 466997) (lf 466997)) (node (lf 15906676901) (lf 14965948484) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 108856349261844) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 8264952072126085890064) (lf 270363) (lf 270363)) (node (lf 11953832472922519257092) (lf 860264503768612872) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584211023) (lf 936825697433911304) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 1044943976207532068) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 734172511369134104) (lf 909820591002435626) (lf 1122313)) (node (lf 10994736881380318601250) (lf 9150666008041444212760) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1080987069898670284) (lf 14965833748) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712016057) (lf 1062924286635638792) (lf 16712016057) (lf 16712016057))) (node (node (lf 5301985295) (lf 1135014320159031342) (lf 127555697803320) (lf 5301985295)) (node (lf 33538661834773) (lf 9298167915131978907694) (lf 33538661834773) (lf 33538661834773)) (node (lf 1826911) (lf 122606955954218) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1062926485121695756) (lf 3162371) (lf 3162371))) (node (node (lf 7896026202252887867526) (lf 1008919577168183374) (lf 129757942218834) (lf 7896026202252887867526)) (node (lf 1116994424628740248) (lf 9298167921729048674362) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9076870068535266164902) (lf 1062958370959122502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 108859436351508) (lf 3309875) (lf 3309875))) (node (node (lf 1237135) (lf 1134986279256653840) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 74773166522376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 738665109706276872) (lf 1974385) (lf 1974385)) (node (lf 3539303) (lf 1044928583178731558) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 91264968589350) (lf 1138821)) (node (lf 1008894837687255184) (lf 9297861658262689251352) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8634058124478226456770) (lf 105012755857420) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679251) (lf 765686711228645384) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885787659) (lf 1134996726496591896) (lf 127555294756914) (lf 2885787659)) (node (lf 1360112928808026126) (lf 837755297430192156) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1108007568553853078) (lf 105014366797860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227619388) (lf 8707601870102859120652) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9731956873) (lf 963877534855512118) (lf 15569928252) (lf 9731956873)) (node (lf 12148162724) (lf 8265060178308352278580) (lf 12148162724) (lf 12148162724)) (node (lf 942181) (lf 127558315606072) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 114360215437332) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 1135030262339436640) (lf 6107144219) (lf 6107144219)) (node (lf 4094124061) (lf 1080987063388209224) (lf 4094124061) (lf 4094124061)) (node (lf 16846250187) (lf 13960208500) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 7453250307880231714852) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 1062940779310055462) (lf 2483101701)) (node (lf 1368103) (lf 819738699897421848) (lf 1368103) (lf 1368103)) (node (lf 14027432077) (lf 891789698409218060) (lf 14027432077) (lf 14027432077)) (node (lf 8121147495) (lf 828737106011947016) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944059559947) (lf 981874339434151964) (lf 127555295150130) (lf 15944059559947)) (node (lf 1466419) (lf 8855355975473992138780) (lf 1466419) (lf 1466419)) (node (lf 12765696389844702937114) (lf 1062954526426628132) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105567) (lf 936842190377009164) (lf 2105567) (lf 2105567))) (node (node (lf 3422724115) (lf 1008908582051905594) (lf 13959594052) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 7527109351664846848054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 15571083324) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 97862038208532) (lf 3522845) (lf 3522845))) (node (node (lf 33537051025429) (lf 9150269686876188377104) (lf 33537051025429) (lf 33537051025429)) (node (lf 175930450870304) (lf 9298239989218691383372) (lf 175930450870304) (lf 175930450870304)) (node (lf 15906726093) (lf 129750157590623) (lf 15906726093) (lf 15906726093)) (node (lf 3539279) (lf 90164517371940) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 918823943845543952) (lf 909820588183814186) (lf 4764803079)) (node (lf 2617548809) (lf 7600977376260437671960) (lf 2617548809) (lf 2617548809)) (node (lf 8781650092566125297806) (lf 122606552645652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2039929) (lf 1044946173351772168) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 918841538044854318) (lf 1044943977549709368) (lf 10537246853)) (node (lf 133603213631667) (lf 7527091332868290822190) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980336797) (lf 1062954526560845862) (lf 16980336797) (lf 16980336797)) (node (lf 8658034801) (lf 8707691942095406694412) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237015) (lf 138549404860488) (lf 127557309120586) (lf 1237015)) (node (lf 8120639541) (lf 918836583665827898) (lf 8120639541) (lf 8120639541)) (node (lf 7986798663) (lf 129749620613188) (lf 7986798663) (lf 7986798663)) (node (lf 3506473) (lf 129749620326420) (lf 3506473) (lf 3506473))) (node (node (lf 221199) (lf 7527091316375616405520) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 74773166194696) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 630578722407284744) (lf 7449927727) (lf 7449927727)) (node (lf 3318163) (lf 114360215814180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209159) (lf 878300893584719896) (lf 1062942978333311018) (lf 40133852209159)) (node (lf 15772016811) (lf 7527055294175667142684) (lf 15772016811) (lf 15772016811)) (node (lf 1080987069898670224) (lf 111057050353684) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389615675) (lf 801717702841499660) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 107214463893556) (lf 13959200828) (lf 13892722831)) (node (lf 64324987412501) (lf 8264961099116549947444) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 122607492431922) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 891789699818504204) (lf 3285391) (lf 3285391))) (node (node (lf 10330320810210796666888) (lf 1135020366734786638) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 927853678659469384) (lf 1531963) (lf 1531963)) (node (lf 1117024664621465828) (lf 111063492870218) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359035) (lf 15570960404) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 9298077826646756917264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 180324806475784) (lf 1004413776705437704) (lf 180324806475784) (lf 180324806475784)) (node (lf 1657395039200723052) (lf 8707601867903835865096) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3309933) (lf 7453286337776762372134) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 936857585284857894) (lf 1138823)) (node (lf 352291) (lf 8264925054926368129048) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 738667311078342668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 936846588155150344) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 878300893853155356) (lf 891810588257730610) (lf 5033517067)) (node (lf 11745452175) (lf 9150422815860589019164) (lf 11745452175) (lf 11745452175)) (node (lf 16711950551) (lf 891817740586237988) (lf 16711950551) (lf 16711950551)) (node (lf 17249050861) (lf 747674507984289804) (lf 17249050861) (lf 17249050861))) (node (node (lf 114908697043081) (lf 1008913531129298998) (lf 129750157590588) (lf 114908697043081)) (node (lf 11437233557518980268054) (lf 8855364995867386429492) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1892581) (lf 6375899196) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 91264028819476) (lf 3277077) (lf 3277077))) (node (node (lf 10537361555) (lf 1135043456478969976) (lf 10537361555) (lf 10537361555)) (node (lf 4094074909) (lf 1135039055815114824) (lf 4094074909) (lf 4094074909)) (node (lf 1941613) (lf 15571083346) (lf 1941613) (lf 1941613)) (node (lf 3375433) (lf 801730897652367396) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630618117) (lf 107214597963811) (lf 1044932981493743658) (lf 4630618117)) (node (lf 56628540203047) (lf 9150404799263056248856) (lf 56628540203047) (lf 56628540203047)) (node (lf 43435743043599) (lf 105012756365324) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798647) (lf 74772294107144) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000833945388945089052676) (lf 1080953531236483100) (lf 114361557811256) (lf 81000833945388945089052676)) (node (lf 63225610002451) (lf 8265105201110486532124) (lf 63225610002451) (lf 63225610002451)) (node (lf 16846119067) (lf 90167738884132) (lf 16846119067) (lf 16846119067)) (node (lf 2056415) (lf 801717704049704972) (lf 2056415) (lf 2056415))) (node (node (lf 12013756563) (lf 1116999922454822970) (lf 15570206788) (lf 12013756563)) (node (lf 1515577) (lf 963870381587365942) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 14966227004) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 101159633616916) (lf 3490079) (lf 3490079))) (node (node (lf 10477894764999764770828) (lf 702640711539064848) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 581699) (lf 8855446079352376918102) (lf 581699) (lf 581699)) (node (lf 16175177933) (lf 6124949611188743929864) (lf 16175177933) (lf 16175177933)) (node (lf 3277139) (lf 1062939679261163556) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208302727) (lf 981891930814890000) (lf 1062942977796112426) (lf 11208302727)) (node (lf 162731479318564) (lf 9150503878454858579992) (lf 162731479318564) (lf 162731479318564)) (node (lf 132505178595533) (lf 105015306240020) (lf 132505178595533) (lf 132505178595533)) (node (lf 1693423836756623416) (lf 127557308579848) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1171471) (lf 981880387217866798) (lf 1044946176572997688) (lf 1171471)) (node (lf 8929061900174174208146) (lf 1008901980485648430) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980385997) (lf 860288695306485802) (lf 16980385997) (lf 16980385997)) (node (lf 1056881) (lf 909804095509331980) (lf 1056881) (lf 1056881))) (node (node (lf 5838921751) (lf 963882483530252364) (lf 1062977068965134410) (lf 5838921751)) (node (lf 8120639513) (lf 1135009369000837178) (lf 8120639513) (lf 8120639513)) (node (lf 16577798375) (lf 14966227012) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 5503483924) (lf 3309867) (lf 3309867))) (node (node (lf 1319063) (lf 8264979093723850162192) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 1004392885984198664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194319) (lf 74770817384456) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 1062977066414997540) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4899151881) (lf 107212584845336) (lf 1044936280565547058) (lf 4899151881)) (node (lf 1400997) (lf 810733699665920028) (lf 1400997) (lf 1400997)) (node (lf 12470512453668972421186) (lf 14965948436) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599003) (lf 891789696731086860) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 981891933230809140) (lf 114362497417276) (lf 13892706439)) (node (lf 31339638464533) (lf 7527109350565335220276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827023) (lf 127556168073266) (lf 1827023) (lf 1827023)) (node (lf 3482023) (lf 114358605201420) (lf 3482023) (lf 3482023))) (node (node (lf 10330428900450345582600) (lf 1080981571400237142) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11585104750433446281242) (lf 1080976068271767624) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 136355549880548) (lf 1062960569982378058) (lf 136355549880548) (lf 136355549880548)) (node (lf 3350935) (lf 15570206740) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 9150593946049359642640) (lf 6509830173) (lf 6509830173)) (node (lf 58829979623499) (lf 105012487929864) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 936839991085285384) (lf 16175194349) (lf 16175194349)) (node (lf 3441009) (lf 936849888703348774) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 8707773021182350671910) (lf 1204363)) (node (lf 1400995) (lf 7527082313574408159256) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 860285394758287372) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 801715508247674888) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624254603) (lf 878304192388087836) (lf 909824986767245362) (lf 13624254603)) (node (lf 96218744414351) (lf 1008892084880998428) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843353) (lf 114362028425252) (lf 1843353) (lf 1843353)) (node (lf 1056863) (lf 747674509460684812) (lf 1056863) (lf 1056863))) (node (node (lf 10805715081) (lf 1135007172595253302) (lf 108859436351556) (lf 10805715081)) (node (lf 101717107957911) (lf 9150548929844295155764) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 122608834625596) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 909820588183601172) (lf 3424537) (lf 3424537))) (node (node (lf 12550627475) (lf 6641512492847125954576) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 9298086866831360507980) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 7785406546) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 801730901410463780) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 7453313361573549899818) (lf 9463472261)) (node (lf 127005875364007) (lf 8264979098121896673304) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 127552744841228) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130775) (lf 909801896486141960) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797112474236461060) (lf 1134996726765027356) (lf 891813885987291192) (lf 9887797112474236461060)) (node (lf 92487031301390908245950482) (lf 9150666010240467468316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101288653) (lf 860288695038050342) (lf 15101288653) (lf 15101288653)) (node (lf 2023615) (lf 8707664920497642422284) (lf 2023615) (lf 2023615))) (node (node (lf 15944596496389) (lf 113262784528456) (lf 909835984165224518) (lf 15944596496389)) (node (lf 8120639543) (lf 8265060179407863906358) (lf 8120639543) (lf 8120639543)) (node (lf 7852564517) (lf 13959422020) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 127555697311764) (lf 3227941) (lf 3227941))) (node (node (lf 10478020867438799912972) (lf 9297861653864642740240) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1663171) (lf 9298276037806919712880) (lf 1663171) (lf 1663171)) (node (lf 9298240007368016167116) (lf 630578718649188360) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424599) (lf 127554355232804) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 1080971122617221136) (lf 1044943976610185258) (lf 11208417415)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 6375833620) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130745) (lf 1062924286098554888) (lf 16712130745) (lf 16712130745))) (node (node (lf 5301739535) (lf 1080971124630487086) (lf 1062963873617641528) (lf 5301739535)) (node (lf 31339638579237) (lf 9298077843139431333934) (lf 31339638579237) (lf 31339638579237)) (node (lf 1679517) (lf 105014769516586) (lf 1679517) (lf 1679517)) (node (lf 17249018097) (lf 891789696731480076) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282159251) (lf 1117004870861127756) (lf 129756331606098) (lf 12282159251)) (node (lf 136901614297241) (lf 9150503897146556252218) (lf 136901614297241) (lf 136901614297241)) (node (lf 16040911015) (lf 122608834723910) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 909835981346619412) (lf 3522863) (lf 3522863))) (node (node (lf 1269911) (lf 981863889644355600) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 860285394489851912) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 127552475791368) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 765703200144965670) (lf 3162467) (lf 3162467)))) (node (node (node (lf 684626317392527492) (lf 963859940656201752) (lf 114361155158066) (lf 684626317392527492)) (node (lf 1351821) (lf 9150395794262824747036) (lf 1351821) (lf 1351821)) (node (lf 1761367) (lf 129749620613140) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 1062926485121302540) (lf 16846250203) (lf 16846250203))) (node (node (lf 9346855575561) (lf 1116999922052169780) (lf 114362765885500) (lf 9346855575561)) (node (lf 64325524299813) (lf 9297996781644673400884) (lf 64325524299813) (lf 64325524299813)) (node (lf 1585337444088922144) (lf 105015709040696) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178765) (lf 127552744734732) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349897) (lf 1008926176385433690) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109979) (lf 1008919572671742024) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315742763) (lf 13959422034) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 747687702660694052) (lf 3473729) (lf 3473729))) (node (node (lf 270353) (lf 6641530511643681980440) (lf 270353) (lf 270353)) (node (lf 99740291179273090748661770) (lf 127552476405768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177961) (lf 6567806576947399835656) (lf 16175177961) (lf 16175177961)) (node (lf 3539313) (lf 91264028999718) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155659) (lf 3342709) (lf 1062940778772791334) (lf 155659)) (node (lf 10805780625) (lf 8264843990133075312664) (lf 10805780625) (lf 10805780625)) (node (lf 129207314784459) (lf 105012488208392) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952529) (lf 936842190108573704) (lf 17248952529) (lf 17248952529))) (node (node (lf 83572548509828) (lf 1080971123154092056) (lf 909824986230325298) (lf 83572548509828)) (node (lf 1433647) (lf 8264961085922410414108) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 860280998322323492) (lf 16577650887) (lf 16577650887)) (node (lf 68727732084845) (lf 7453223273088327909388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224996691971784712) (lf 918841538581725238) (lf 15570960444) (lf 1224996691971784712)) (node (lf 101167217918116) (lf 1116991671688036404) (lf 101167217918116) (lf 101167217918116)) (node (lf 17248821457) (lf 122607895199800) (lf 17248821457) (lf 17248821457)) (node (lf 3375377) (lf 828752495148040212) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 1135024762163740744) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906726059) (lf 129756332286060) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 747687705881919524) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1062940778772971558) (lf 1089541)) (node (lf 12148056197) (lf 9150395792063801491480) (lf 12148056197) (lf 12148056197)) (node (lf 15906480331) (lf 105012756250636) (lf 15906480331) (lf 15906480331)) (node (lf 13724936103172250566708) (lf 936849886690082824) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13624500363) (lf 927831143905607708) (lf 127555294871602) (lf 13624500363)) (node (lf 16174669969) (lf 7896125283639350624284) (lf 16174669969) (lf 16174669969)) (node (lf 67626072694859) (lf 127556167958564) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 765688906493804556) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 927848738104918074) (lf 13959315524) (lf 1204243)) (node (lf 135801968418983) (lf 9150666023434607001652) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 6376013884) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 97860561813524) (lf 3440925) (lf 3440925))) (node (node (lf 8043618171440365453450) (lf 8043465042451602014224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175925887434784) (lf 8855446073854818779212) (lf 175925887434784) (lf 175925887434784)) (node (lf 139104396091627) (lf 15570821236) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440975) (lf 1044936279626022948) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1006706695) (lf 878301992559493136) (lf 114360618287146) (lf 1006706695)) (node (lf 1035927981061849222) (lf 1080947480969412632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 76973599350796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 74774575874056) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940485) (lf 837765199141748782) (lf 1062950674377506872) (lf 9731940485)) (node (lf 102816485367955) (lf 8264952088618760306734) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794205) (lf 105014501195814) (lf 1794205) (lf 1794205)) (node (lf 8658067569) (lf 7453313345080875483148) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836929063844724740) (lf 131954482479176) (lf 1062977068696698950) (lf 10182836929063844724740)) (node (lf 3825639449) (lf 8855446061760190873654) (lf 3825639449) (lf 3825639449)) (node (lf 129757943210148) (lf 15570821188) (lf 129757943210148) (lf 129757943210148)) (node (lf 3211559) (lf 111055640952852) (lf 3211559) (lf 3211559))) (node (node (lf 270359) (lf 8855247882485865283600) (lf 270359) (lf 270359)) (node (lf 97926681079912863791333380) (lf 630578720997998600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584210991) (lf 630578720125583368) (lf 7584210991) (lf 7584210991)) (node (lf 3440987) (lf 936859784173928484) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13745036271623) (lf 878287699444989976) (lf 127557308858410) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 9298239960631389061144) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1008921229322190992) (lf 108858027065364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315186360) (lf 738667307118788620) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9731956875) (lf 878301994975412276) (lf 1062950674914705464) (lf 9731956875)) (node (lf 64325524299827) (lf 6863008549512073887796) (lf 64325524299827) (lf 64325524299827)) (node (lf 794719) (lf 105015306321970) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 76973599129612) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 1008919579315667022) (lf 129757942284396) (lf 1253401)) (node (lf 1116994424628740248) (lf 9150666026733141884986) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 136905372803303) (lf 108859436556358) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326259) (lf 127556905418772) (lf 3326259) (lf 3326259))) (node (node (lf 1564823) (lf 7600977371862391160848) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 122604673794056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657395039200723052) (lf 738665110243147784) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178861) (lf 8707628905994274553894) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 127554489450534) (lf 1204357)) (node (lf 1335331) (lf 6715398552731947221016) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 76972189450252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 801715504489578504) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 1135014318682636312) (lf 1062947375842623538) (lf 5033271307)) (node (lf 1360147563759878158) (lf 7527109337371195686940) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1843415) (lf 122606552842276) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227553852) (lf 6272640659568023879692) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 114908697059465) (lf 981884785264377910) (lf 129749620506684) (lf 114908697059465)) (node (lf 12349513892) (lf 9150503893848021368884) (lf 12349513892) (lf 12349513892)) (node (lf 942183) (lf 1062954527768805432) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 127554354970644) (lf 3490065) (lf 3490065))) (node (node (lf 3959644171) (lf 1135030264486920288) (lf 3959644171) (lf 3959644171)) (node (lf 8389107771) (lf 1117015860944044104) (lf 8389107771) (lf 8389107771)) (node (lf 16846250155) (lf 13959594079) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 936842191987621924) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 801734196187250730) (lf 4630585349)) (node (lf 3691372583) (lf 7527091320773662916632) (lf 3691372583) (lf 3691372583)) (node (lf 1062963875027697804) (lf 909804096918732812) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147479) (lf 74771354583048) (lf 8121147479) (lf 8121147479))) (node (node (lf 42333143932939) (lf 981891931620196380) (lf 1062947376379822130) (lf 42333143932939)) (node (lf 32439284441139) (lf 9150503880653881835548) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825607806998102042) (lf 1062939679261450276) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105535) (lf 1044928581433901068) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 15569928260) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 129749620613180) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 127555294609428) (lf 3359007) (lf 3359007))) (node (node (lf 18143888187405) (lf 9297843639466133225488) (lf 18143888187405) (lf 18143888187405)) (node (lf 175930450837536) (lf 9298276018015710412876) (lf 175930450837536) (lf 175930450837536)) (node (lf 139104396091621) (lf 129757338304620) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162451) (lf 909817289648865316) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 114360618352682) (lf 4765048839)) (node (lf 3825524745) (lf 7896125281440327368728) (lf 3825524745) (lf 3825524745)) (node (lf 8781650092566125265038) (lf 105014500835348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693423836756623476) (lf 8707773004689676255240) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13758472325) (lf 927848737299611694) (lf 8707755016679445807160) (lf 13758472325)) (node (lf 6863008549520194945170) (lf 7527109347266800336942) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843405) (lf 105014501474342) (lf 1843405) (lf 1843405)) (node (lf 8658034785) (lf 828739305035202572) (lf 8658034785) (lf 8658034785))) (node (node (lf 1677910023) (lf 138551552344136) (lf 1062963874825601098) (lf 1677910023)) (node (lf 66524279119897) (lf 1008908577555415098) (lf 66524279119897) (lf 66524279119897)) (node (lf 6912794663) (lf 129757338239044) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 7785119764) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 9150404794865009737744) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 122604673466376) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 738665108095533064) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 127557308809252) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1677860873) (lf 878301993096364056) (lf 828760191998033970) (lf 1677860873)) (node (lf 12550758539) (lf 8264925057125391384604) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069898653840) (lf 122609103093780) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8255135803) (lf 828739301008375820) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 918841538447507508) (lf 15569813564) (lf 11745222795)) (node (lf 33538930286629) (lf 9150404814656219037748) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843423) (lf 891817741525762098) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 936859782563315724) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345598996) (lf 1135020368882270286) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 963882476215304264) (lf 33539064487979) (lf 33539064487979)) (node (lf 131957033582820) (lf 111057050419274) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391803) (lf 129756331606036) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 7896134284241535614992) (lf 2214830105) (lf 2214830105)) (node (lf 180324806459400) (lf 114362028195848) (lf 180324806459400) (lf 180324806459400)) (node (lf 202318730371182) (lf 738665113464373256) (lf 202318730371182) (lf 202318730371182)) (node (lf 3342701) (lf 801732000922091558) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1044943976341749798) (lf 1204359)) (node (lf 417827) (lf 9297942723055982067736) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 860278797688422412) (lf 1679437) (lf 1679437)) (node (lf 16846315699) (lf 801715505965973512) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 1044943977147056178) (lf 9597722763)) (node (lf 16040452267) (lf 9297996768450533867548) (lf 16040452267) (lf 16040452267)) (node (lf 15101255833) (lf 1004411579561197604) (lf 15101255833) (lf 15101255833)) (node (lf 140754468946156) (lf 7305658327697637818380) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10805715085) (lf 1080963977066709046) (lf 909835981346619460) (lf 10805715085)) (node (lf 11437512781245968695318) (lf 9150512901047276126260) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1925349) (lf 14965833788) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 114360349671444) (lf 3293461) (lf 3293461))) (node (node (lf 10537361547) (lf 1135043458626453624) (lf 10537361547) (lf 10537361547)) (node (lf 8389107765) (lf 1135043453861691464) (lf 8389107765) (lf 8389107765)) (node (lf 68726792478797) (lf 129755190755410) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424585) (lf 801730898189238308) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 123158389325859) (lf 801734199945347114) (lf 2483200005)) (node (lf 56628540137479) (lf 9297978751853001097240) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322848423038629232654) (lf 76972189958156) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986667575) (lf 127552476119048) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797105876965343236) (lf 1080971123422527516) (lf 127555697344568) (lf 9887797105876965343236)) (node (lf 63225878437907) (lf 8855446047466539712540) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407790235) (lf 122606553301028) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 936846588423585804) (lf 2056383) (lf 2056383))) (node (node (lf 97866870866067) (lf 1135009371618508858) (lf 129750157590596) (lf 97866870866067)) (node (lf 3825655861) (lf 1008906378532159542) (lf 3825655861) (lf 3825655861)) (node (lf 7315693637) (lf 122608834625604) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 891813885987192852) (lf 3522847) (lf 3522847))) (node (node (lf 10478020867438799962132) (lf 7526974222785304559632) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 614467) (lf 8855446081551400173658) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 6272523563778688778248) (lf 16980484325) (lf 16980484325)) (node (lf 3293523) (lf 90167738597412) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 1008895936393117712) (lf 93466273546282) (lf 13355786375)) (node (lf 162730271342600) (lf 9298077831044803428376) (lf 162730271342600) (lf 162730271342600)) (node (lf 114912858316945) (lf 105015708942356) (lf 114912858316945) (lf 114912858316945)) (node (lf 1693423836756607032) (lf 1062963870396416008) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1140973579) (lf 1008901984982138926) (lf 8707773031077955321912) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 1116988373153153070) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101173917) (lf 105014769451050) (lf 15101173917) (lf 15101173917)) (node (lf 1056865) (lf 114358605021196) (lf 1056865) (lf 1056865))) (node (node (lf 10268893331) (lf 1008918477656555596) (lf 127556905762890) (lf 10268893331)) (node (lf 8120639513) (lf 7896125300132025040954) (lf 8120639513) (lf 8120639513)) (node (lf 15638257863) (lf 114362498408518) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 15569813524) (lf 3359023) (lf 3359023))) (node (node (lf 1319055) (lf 9150422809263519252496) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 747672311309844488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194287) (lf 74771354255368) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 127554355626020) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 918823944382414872) (lf 828760195756130354) (lf 79791760533807327459983364)) (node (lf 1400973) (lf 7527082315773431414812) (lf 1400973) (lf 1400973)) (node (lf 12470404365078690807826) (lf 15570821140) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980598971) (lf 909804095509004300) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 1008913530995081268) (lf 127556636950588) (lf 13892968591)) (node (lf 64325255864357) (lf 8264979113515059462196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843297) (lf 105015306780722) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 127557308612620) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462601) (lf 1117010368419266646) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104750433446215706) (lf 1117004865827602504) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925227) (lf 111063493148746) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 129750157590548) (lf 3375425) (lf 3375425))) (node (node (lf 2214797329) (lf 9298167898639304491024) (lf 2214797329) (lf 2214797329)) (node (lf 50032947060747) (lf 74773166702600) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194345) (lf 1044926382142177288) (lf 16175194345) (lf 16175194345)) (node (lf 3457393) (lf 1044936279760240678) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 909818391979180070) (lf 1335435)) (node (lf 1466531) (lf 7600869289869380583448) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 860288693293219852) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250681444) (lf 828737102253850632) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 89620667236380) (lf 114361155338290) (lf 11476787339)) (node (lf 131403384971431) (lf 1080949679992668188) (lf 131403384971431) (lf 131403384971431)) (node (lf 2039961) (lf 114360215920676) (lf 2039961) (lf 2039961)) (node (lf 1007735) (lf 1044926382410612748) (lf 1007735) (lf 1007735))) (node (node (lf 114909770817673) (lf 1135014320695902262) (lf 114362765885508) (lf 114909770817673)) (node (lf 135802102669491) (lf 9150566944242804670516) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 111057050353724) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 114360618139668) (lf 3490073) (lf 3490073))) (node (node (lf 14698111123) (lf 6715299469142098378768) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 8265105227498765598796) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144652) (lf 14966227026) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244363) (lf 828752495416639524) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 878287698908119056) (lf 936849888971784234) (lf 11074084997)) (node (lf 127005338427527) (lf 9297996766251510611992) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405666967755) (lf 127558315245580) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130743) (lf 114358336651272) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940491) (lf 1135014318951071772) (lf 909828284765208632) (lf 9731940491)) (node (lf 92487031319405306755432466) (lf 9298239962830412316700) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980386011) (lf 105014501015590) (lf 16980386011) (lf 16980386011)) (node (lf 1958111) (lf 801717707270930444) (lf 1958111) (lf 1958111))) (node (node (lf 29139004497941) (lf 117660831105096) (lf 127557309087814) (lf 29139004497941)) (node (lf 3825655833) (lf 9150503894947532996662) (lf 3825655833) (lf 3825655833)) (node (lf 6778560549) (lf 14966980676) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 1062950674377408532) (lf 3260709) (lf 3260709))) (node (node (lf 10537361549) (lf 783705504831881232) (lf 10537361549) (lf 10537361549)) (node (lf 55530505183301) (lf 105012488036360) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 630578719186059272) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 1062939679261229092) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355901063) (lf 1116999919636250640) (lf 936859784576581674) (lf 13355901063)) (node (lf 32438747488267) (lf 8855446045267516456984) (lf 32438747488267) (lf 32438747488267)) (node (lf 132506252353741) (lf 14965768212) (lf 132506252353741) (lf 132506252353741)) (node (lf 17249018089) (lf 74774575988744) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301723147) (lf 1116988376039227438) (lf 114361558270008) (lf 5301723147)) (node (lf 31339638579221) (lf 7896134300734210031662) (lf 31339638579221) (lf 31339638579221)) (node (lf 2072733) (lf 127556168007722) (lf 2072733) (lf 2072733)) (node (lf 17249018081) (lf 114358605086732) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159239) (lf 1135019267223158860) (lf 129757943038060) (lf 12282159239)) (node (lf 136901614280857) (lf 9298077849736501100602) (lf 136901614280857) (lf 136901614280857)) (node (lf 16577781959) (lf 127556637941830) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 114362497417236) (lf 3162419) (lf 3162419))) (node (node (lf 1269903) (lf 1008885487811231760) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 860288693024784392) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911023) (lf 1062924286098046984) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 765703200681836582) (lf 3195235) (lf 3195235)))) (node (node (node (lf 684626317392527492) (lf 963877532842246168) (lf 97862038290482) (lf 684626317392527492)) (node (lf 1941669) (lf 9297969746852769595420) (lf 1941669) (lf 1941669)) (node (lf 65426781003847) (lf 129757338238996) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 76973598736396) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143082815497) (lf 1135006073083625524) (lf 127556905418812) (lf 18143082815497)) (node (lf 64325524299797) (lf 918833285130944564) (lf 64325524299797) (lf 64325524299797)) (node (lf 1585337444088922144) (lf 122607895085112) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3244301) (lf 1062977064804384780) (lf 3244301) (lf 3244301))) (node (node (lf 10805780617) (lf 1117012567442522202) (lf 10805780617) (lf 10805780617)) (node (lf 138001260044443) (lf 1080977167783411784) (lf 138001260044443) (lf 138001260044443)) (node (lf 7181262891) (lf 14966980690) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 7453232293481722200100) (lf 3506497) (lf 3506497))) (node (node (lf 6509830161) (lf 6715317487938654404632) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 127558315212808) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17248952557) (lf 6789167505832317108232) (lf 17248952557) (lf 17248952557)) (node (lf 3178869) (lf 891803990382575654) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 91267250225190) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 8855139800492854706200) (lf 15100813465) (lf 15100813465)) (node (lf 129206375243915) (lf 74774576095240) (lf 129206375243915) (lf 129206375243915)) (node (lf 9445818464107210014928) (lf 1044928581165465608) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1138699) (lf 1116982327987077144) (lf 114361155223602) (lf 1138699)) (node (lf 25841409253391) (lf 9150404801462079504412) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430036119) (lf 860285396368900132) (lf 14430036119) (lf 14430036119)) (node (lf 70926889558125) (lf 936838891842076684) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1224996691971768328) (lf 927841589735833654) (lf 129756331606076) (lf 1224996691971768328)) (node (lf 12349513906) (lf 1135006070465953844) (lf 12349513906) (lf 12349513906)) (node (lf 15101206689) (lf 127556168122424) (lf 15101206689) (lf 15101206689)) (node (lf 3408145) (lf 90163980304404) (lf 3408145) (lf 3408145))) (node (node (lf 1946378259) (lf 1117015863829921888) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 1008926169741606984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943819) (lf 129756331606111) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 6789167521225479897124) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1062977066549215270) (lf 872488965)) (node (lf 15369412773) (lf 9297969744653746339864) (lf 15369412773) (lf 15369412773)) (node (lf 13758980237) (lf 76972189843468) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 1044936277746974728) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 927848736091652124) (lf 1062947375842738226) (lf 7453250302387237781643)) (node (lf 1974417) (lf 8043699236229295472668) (lf 1974417) (lf 1974417)) (node (lf 50033349713947) (lf 127554355453988) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105591) (lf 765688907030675468) (lf 2105591) (lf 2105591))) (node (node (lf 1543675923) (lf 963877535123947578) (lf 15570960452) (lf 1543675923)) (node (lf 135801968418967) (lf 9298239976024551850036) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925315) (lf 14965948476) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 97861098684436) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 8264825971336519286800) (lf 1286173) (lf 1286173)) (node (lf 175930450870328) (lf 9150593979034708475980) (lf 175930450870328) (lf 175930450870328)) (node (lf 16175177963) (lf 15570206815) (lf 16175177963) (lf 16175177963)) (node (lf 3457359) (lf 8707691955289546227748) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543577607) (lf 837759150552727568) (lf 127554757820458) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1116976278525247512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 122604942688268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 1044943974328483848) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537279629) (lf 107214061240366) (lf 101162854940728) (lf 10537279629)) (node (lf 133603213615283) (lf 9150395804158429397038) (lf 133603213615283) (lf 133603213615283)) (node (lf 16980336845) (lf 127556167974950) (lf 16980336845) (lf 16980336845)) (node (lf 8658067553) (lf 936849886958518284) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182836931262867980292) (lf 136347495497763) (lf 127556637327430) (lf 10182836931262867980292)) (node (lf 8120639541) (lf 9150593966940080570422) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 15571083332) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 13959135252) (lf 3424553) (lf 3424553))) (node (node (lf 270351) (lf 9150395787665754980368) (lf 270351) (lf 270351)) (node (lf 11953940559313576148996) (lf 1004379691844468744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960495) (lf 1044912088490803208) (lf 7449960495) (lf 7449960495)) (node (lf 3490139) (lf 1044946175230820388) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1140924423) (lf 783715955561054232) (lf 114360618745898) (lf 1140924423)) (node (lf 10994736881380117200906) (lf 9298275989428408090648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080978823360118928) (lf 122608834625556) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056315) (lf 747674506507747340) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 837768497676632116) (lf 108856349327420) (lf 9731956871)) (node (lf 29140480991253) (lf 819754093060210740) (lf 29140480991253) (lf 29140480991253)) (node (lf 778331) (lf 97862910705714) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 936857583540027404) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 1080977173353726030) (lf 13745439023113) (lf 13745439023113)) (node (lf 136351858475160) (lf 9298239979323086733370) (lf 136351858475160) (lf 136351858475160)) (node (lf 136905372803301) (lf 122608835002438) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 1062960569982205972) (lf 3359031) (lf 3359031))) (node (node (lf 1826967) (lf 8265060158517142978576) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 122604673859592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723052) (lf 936838891573641224) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3244397) (lf 801731997163995174) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1062940778772856870) (lf 1335429)) (node (lf 303139) (lf 783709902878392344) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 122604941901836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896979) (lf 801715505026449416) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885804043) (lf 783715955829489692) (lf 97864320057394) (lf 2885804043)) (node (lf 1360147563759845390) (lf 8264979100320919928860) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 2040023) (lf 105014366863396) (lf 2040023) (lf 2040023)) (node (lf 14020102025498824900668) (lf 6567788564747913576460) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 14026940559) (lf 981891933365026870) (lf 129757942218812) (lf 14026940559)) (node (lf 1499191) (lf 9298077846437966217268) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 122607895478328) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 90167738400788) (lf 3522833) (lf 3522833))) (node (node (lf 6107127819) (lf 1117024662070427760) (lf 6107127819) (lf 6107127819)) (node (lf 33539064504349) (lf 1135030259721961544) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772246187) (lf 14966980724) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1044928583044513828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 801734196724121642) (lf 1409392645)) (node (lf 6912598055) (lf 8264961083723387158552) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 114362028228620) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 909801896486076424) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143965709) (lf 1008895937198424092) (lf 101159633649720) (lf 42333143965709)) (node (lf 32439284424723) (lf 9298077833243826683932) (lf 32439284424723) (lf 32439284424723)) (node (lf 16846119115) (lf 1062972118612672548) (lf 16846119115) (lf 16846119115)) (node (lf 2056439) (lf 765688910251900940) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 1080966176089964602) (lf 129749620506692) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 12818743356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 97864319909908) (lf 3408159) (lf 3408159))) (node (node (lf 33537319477261) (lf 6641530507245635469328) (lf 33537319477261) (lf 33537319477261)) (node (lf 1597507) (lf 8265105228598277226574) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 630578715964833800) (lf 16175177957) (lf 16175177957)) (node (lf 3195219) (lf 114360215633956) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597689991) (lf 927831143100301328) (lf 93463991844906) (lf 9597689991)) (node (lf 3825508361) (lf 8265060162915189489688) (lf 3825508361) (lf 3825508361)) (node (lf 8781650092016033906830) (lf 105014769303572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 909801899304763400) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13758603405) (lf 963865988708352046) (lf 891813889074315320) (lf 13758603405)) (node (lf 8929061901273753084066) (lf 9297996778346138517550) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2072801) (lf 91267250511910) (lf 2072801) (lf 2072801)) (node (lf 1056889) (lf 76970377838604) (lf 1056889) (lf 1056889))) (node (node (lf 3691192343) (lf 927853684363739212) (lf 114362766229578) (lf 3691192343)) (node (lf 466969) (lf 1080966172667084858) (lf 466969) (lf 466969)) (node (lf 13208400242012120989734) (lf 12818743364) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244331) (lf 111055641018388) (lf 3244331) (lf 3244331))) (node (node (lf 10551960966120767406094) (lf 837748700360425488) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 56630687899719) (lf 860277697908342792) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194347) (lf 747672307484491784) (lf 16175194347) (lf 16175194347)) (node (lf 3408225) (lf 1062963872275464228) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852274697) (lf 837759151089598488) (lf 828760192534904882) (lf 40133852274697)) (node (lf 15772115115) (lf 6715425576528734748700) (lf 15772115115) (lf 15772115115)) (node (lf 63228026216531) (lf 14966980628) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599027) (lf 76969840640012) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 927848737702264884) (lf 129749620391996) (lf 13892706443)) (node (lf 33538930286613) (lf 9297978767246163886132) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827035) (lf 105015306502194) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 1044946173620207628) (lf 3318163) (lf 3318163))) (node (node (lf 10330428896601853558792) (lf 981902379597906006) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 32439015923739) (lf 981896874993221704) (lf 32439015923739) (lf 32439015923739)) (node (lf 136355080093924) (lf 127556906377290) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440955) (lf 13959594004) (lf 3440955) (lf 3440955))) (node (node (lf 2214830097) (lf 8265123208911926280208) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 114358336872456) (lf 1663051) (lf 1663051)) (node (lf 202318730371180) (lf 6789149491433807593480) (lf 202318730371180) (lf 202318730371180)) (node (lf 3285391) (lf 828753594928267302) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 8707755006783841157158) (lf 1335431)) (node (lf 1351843) (lf 6715425574329711493144) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 747674510333100044) (lf 59928551710789) (lf 59928551710789)) (node (lf 137455464243378) (lf 1044932979212042248) (lf 137455464243378) (lf 137455464243378))) (node (node (lf 10403029131) (lf 878301993364799516) (lf 8707755013380910923826) (lf 10403029131)) (node (lf 11745419407) (lf 918820090991411228) (lf 11745419407) (lf 11745419407)) (node (lf 16711868569) (lf 909832139095752740) (lf 16711868569) (lf 16711868569)) (node (lf 1056887) (lf 7453232280287582666764) (lf 1056887) (lf 1056887))) (node (node (lf 114909770817677) (lf 1080971125167358006) (lf 127556636950596) (lf 114909770817677)) (node (lf 11437512781245968597014) (lf 8265105214304626065460) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1990885) (lf 108864469516348) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 828755793682972692) (lf 3326229) (lf 3326229))) (node (node (lf 12550643867) (lf 5756068777307456864272) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 8265069198701746569292) (lf 8389107741) (lf 8389107741)) (node (lf 68727060930661) (lf 129749620613202) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457353) (lf 936846590034198564) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 123156241842243) (lf 828755793951522858) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 837753098406936600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12322920488879339945998) (lf 122604942409740) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130803) (lf 1062924286098374664) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797112474236461066) (lf 1116982328255512604) (lf 1062950674377441336) (lf 9887797112474236461066)) (node (lf 92484965266054652776169490) (lf 9150593952646429409308) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1126021967331803290) (lf 860280998456541222) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023663) (lf 801717704989229068) (lf 2023663) (lf 2023663))) (node (node (lf 15944596496403) (lf 112161125400648) (lf 936859786455629894) (lf 15944596496403)) (node (lf 466999) (lf 1080963973643829302) (lf 466999) (lf 466999)) (node (lf 7315693605) (lf 111063492804676) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 909828284765110292) (lf 3178789) (lf 3178789))) (node (node (lf 10478020867438799962124) (lf 8264843985735028801552) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 680003) (lf 9150666047623862812768) (lf 680003) (lf 680003)) (node (lf 15906676941) (lf 6567671468958578475016) (lf 15906676941) (lf 15906676941)) (node (lf 3342675) (lf 909817289648930852) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 7453376411968333201450) (lf 11208351879)) (node (lf 162731479318536) (lf 8265069170114444247064) (lf 162731479318536) (lf 162731479318536)) (node (lf 132506252353743) (lf 122607894986772) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130793) (lf 114358337044488) (lf 16712130793) (lf 16712130793))) (node (node (lf 1140973575) (lf 1008913530592428078) (lf 114361557991480) (lf 1140973575)) (node (lf 1482805) (lf 8265060175009817395246) (lf 1482805) (lf 1482805)) (node (lf 16980385949) (lf 93464864194602) (lf 16980385949) (lf 16980385949)) (node (lf 17249050873) (lf 127552744554508) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268893319) (lf 1008918479804039244) (lf 1062960570519355466) (lf 10268893319)) (node (lf 101717107974297) (lf 8265060181606887161914) (lf 101717107974297) (lf 101717107974297)) (node (lf 15638257831) (lf 122609506762822) (lf 15638257831) (lf 15638257831)) (node (lf 3440943) (lf 129749620391956) (lf 3440943) (lf 3440943))) (node (node (lf 1564833) (lf 918813493921644560) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 1004393985495842824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943823) (lf 891787497707831304) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 1062939679798427684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 84122371432583) (lf 918841536568459288) (lf 97861098766386) (lf 84122371432583)) (node (lf 1941675) (lf 8264952078723155656732) (lf 1941675) (lf 1941675)) (node (lf 12470512451469747699730) (lf 15571083284) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315739) (lf 114358604693516) (lf 16846315739) (lf 16846315739))) (node (node (lf 7600842263877932630150) (lf 1080971125033140276) (lf 1062958370958917692) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 8855274923874838855732) (lf 64325255864341) (lf 64325255864341)) (node (lf 193522637217886) (lf 122607492825138) (lf 193522637217886) (lf 193522637217886)) (node (lf 3211529) (lf 1062963870664851468) (lf 3211529) (lf 3211529))) (node (node (lf 10268893321) (lf 1135024764781297750) (lf 10268893321) (lf 10268893321)) (node (lf 102816351084699) (lf 1135019264605519944) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449976939) (lf 122609103437898) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 6272640672762163413028) (lf 3408193) (lf 3408193))) (node (node (lf 270361) (lf 9298275985030361579536) (lf 270361) (lf 270361)) (node (lf 99740291233317385855918146) (lf 122604673974280) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194321) (lf 8707610875103090622472) (lf 16175194321) (lf 16175194321)) (node (lf 3482023) (lf 8707691956389057855526) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 127557308825638) (lf 1597579)) (node (lf 1351717) (lf 8043591147639215128600) (lf 1351717) (lf 1351717)) (node (lf 14027432139) (lf 105012756185100) (lf 14027432139) (lf 14027432139)) (node (lf 13724936103172250681396) (lf 828737102790721544) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13624270987) (lf 107212853280796) (lf 127557308923954) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1116978477548503068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711950489) (lf 122609506484260) (lf 16711950489) (lf 16711950489)) (node (lf 1007727) (lf 8707610877302113878028) (lf 1007727) (lf 1007727))) (node (node (lf 14026940553) (lf 102265520717882) (lf 127556905418820) (lf 14026940553)) (node (lf 101717107859607) (lf 8855446060660679245876) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 13960208444) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 127554757672980) (lf 3522841) (lf 3522841))) (node (node (lf 12550627467) (lf 6862873421732043227152) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 9150548943038434689100) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408012) (lf 129757942898796) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293515) (lf 828752495953510436) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 783715955024183312) (lf 1044936280028676138) (lf 11074117765)) (node (lf 819750800901554310) (lf 918817891968155672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912858300559) (lf 1062954524816015372) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880279) (lf 74772294172680) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246859) (lf 810743601377476654) (lf 114361557876792) (lf 10537246859)) (node (lf 102816619602099) (lf 9298275991627431346204) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101288605) (lf 105014501081126) (lf 15101288605) (lf 15101288605)) (node (lf 1958079) (lf 828739301277106188) (lf 1958079) (lf 1958079))) (node (node (lf 83417800140907063963435012) (lf 119859854393416) (lf 1062963874557165638) (lf 83417800140907063963435012)) (node (lf 8120639543) (lf 9298077847537477845046) (lf 8120639543) (lf 8120639543)) (node (lf 15906709733) (lf 12818464836) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 101162854842388) (lf 3309861) (lf 3309861))) (node (node (lf 10805813389) (lf 810727102596153360) (lf 10805813389) (lf 10805813389)) (node (lf 42336097181701) (lf 105012756471820) (lf 42336097181701) (lf 42336097181701)) (node (lf 7584211051) (lf 7305541231908302716936) (lf 7584211051) (lf 7584211051)) (node (lf 3490135) (lf 90167738662948) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 1134996725959720976) (lf 1044946175633473578) (lf 13356032135)) (node (lf 58827831894059) (lf 9150593950447406153752) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556881) (lf 12818350100) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 1062977064535949320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3154239495) (lf 1116999921649516590) (lf 127555697524792) (lf 3154239495)) (node (lf 64325255864371) (lf 8265069182209072152622) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980222109) (lf 1062942977796333610) (lf 16980222109) (lf 16980222109)) (node (lf 17248952545) (lf 76971317428236) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429642887) (lf 1135019269370642508) (lf 15570960500) (lf 14429642887)) (node (lf 101717040857240) (lf 8855446063959214129210) (lf 101717040857240) (lf 101717040857240)) (node (lf 16577781927) (lf 127558315720774) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 108857154650132) (lf 3227955) (lf 3227955))) (node (node (lf 1564827) (lf 1080943082922901520) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 1004403881100640264) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040714415) (lf 74774575480840) (lf 16040714415) (lf 16040714415)) (node (lf 3260771) (lf 7453250308979743342630) (lf 3260771) (lf 3260771)))) (node (node (node (lf 79174032212100) (lf 981891931351760920) (lf 127555294691378) (lf 79174032212100)) (node (lf 1941645) (lf 6863008536317934354460) (lf 1941645) (lf 1941645)) (node (lf 47834326425623) (lf 12818743316) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 6125057699778824273932) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035172900632860393480) (lf 1135014320561684532) (lf 1062960569982206012) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 927840484519903284) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843409) (lf 1004411580903374904) (lf 1843409) (lf 1843409)) (node (lf 3260685) (lf 127552745013260) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 1135026963804553306) (lf 12416458905) (lf 12416458905)) (node (lf 855786745484361882) (lf 1117005965339246664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040960235) (lf 15570960575) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 936839992964333604) (lf 3522881) (lf 3522881))) (node (node (lf 794657) (lf 6862891440528599253016) (lf 794657) (lf 794657)) (node (lf 99740291233317385788735498) (lf 1062954524547579912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177937) (lf 765686707470549000) (lf 16175177937) (lf 16175177937)) (node (lf 3228021) (lf 909818389160493094) (lf 3228021) (lf 3228021)))))))
set_option maxRecDepth 524288 in
private def p33973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10461dd8410896f13bc25b50e9877643a2943c3b9250d49fe1ad927ea36f0e748db45a38432168a954c12b0576488c0a352a78fa21c6e406871a8e5f1cbc0e752a5806e0f1a951c147254348bc1e3529f825a499a3a3c80d0e8d1efe3eb87be8ed320343b4529d8046015c0f5529ba51e188294cc26906fd4a5e0cb81c0a52b08fc12080090a2608a2949c62125230f1c947c78b10054a360959266a51713345904e9f83623a7a944c715100516b62af85570cc916962d285ad0a5d4a1e02f856107cd4a1610e86750cde0b52941c0f101da008a1e3c3b1078d4a062908019240149fe1ce863d02b20cb227cc4e50daa13e2515c34f145549f60f8838b031206d293dc53f0add1cae3c0872aa4f307fc92e5277840a060a93ac675070113f627284fca4e7155c2b745cf8ba2173c2975271873a0564194526f8fa2202e406880aa4db38d46e381b11bb549ae2ab856aa4d3105c20e8ef0a4cf0ec401b8145245e0f1a519c34f146549960ca80bf0381498e36c85b10d294986523806d13c1497e1a78888a4bb139436a84f923d20eaa92dc3bb0b1e14ba1c1c39b070549660e881db0305373e6f88dcf036236ca92bc1d903ce060a519c33714654956008801900f5494e0298244a4a3157c2ad86c08577085415d524f8402060a926c6750705492e556838b16b528ae19b8a2aa4930cbc0ac815d0101462e10c855704811d562f6918b0ea9491e06c828e870b0e6c1c25245873619d41c252438d86186c3455241811615ec058923fa47648f22eec5dd0bb214ba91ec2130116099a372c6e5217d48ee3d986faa2d745ac91d833906a62bb291dd16b144a0cec50b5183876a15f48c19236a47300cc1e452378426024c13343c98a6a0f22372c41d0a6a15ec1d88213011600cc372478b8f961e2a91ac12d006a0bfc8d591a302891c563e58714a46718042fa86c0a4630d54310522f8f1a1c5e3b98716a3c3147428f86808fab1b541c587cd0faa209c3eb876b0efa47848b382ab06660c1a40cc561103108f635a86b1047a0a7a916c5c501b20a32915c6c9075113ee27286d109f548a613d8ecea3a714cc8e952278a6e15ec109808b239e0994912c7b30e6d488e3ae8710a443481436b86c08cbf0ee427984f107cd196632c865f0d81487e04982648ebb20543ae521d840a486e0758122a4334864127824d1ef548667f8824b1f3d485e90b853b0a6e44d290bcfbd0a663efa3c2c785225214e48b047858a6614d489546f7805a0f1403a86f70f09485601683c4a4270ee402c80f507cd090e10c805f0532090a908c09b0819483e0cc81950819483636891e523e2482e3ba9209904e1d52903c1d703d2048a0d9c4e509f606cc3e78723903a1c8a902c6710cde14ba901c5870bc1480610c8242a3ff026c2074819843220628fad1fd225247d488e51fda3fa106420b8ef6a3fb453420e8eeca3f7092c7e74e499c7a395420b8e48a3f3072c08151f7831612aa8fac41b082e3b728f9c5c50bd947c62e2822d051d112e27980f5089547be04d8410a3db38f472a841d1b8547ae27281ff23c613ec8f4c77d23cf1f5c3ea51e5866e478e0ff83aca3c319b40c88372a3bf0e6c33e85cf0d814776277839b0cfe1b028e8c51123a216828edc2eb0256051a40bc54d009a0f5a37bc8170ded476633a86c0a3af1f9c39d51d58f72209c38c43c187620f028e9c6890b4147463f288150fb5473e1078031044547362bc859ca397083c8e4c2fb0445471e1d883c8a38b15ec2ce51c38d12167a8e0c3c5237f16848dec7870fcf201c3f351bb85f646ce34486228e9b46cc3a651b98fca1672375c6eb1002188a372c2670e9a1b943c183c8a36f191c0b0832ca36b047c03f479b8f3646ce40a8782a36314e401b83c8a35f185433f82d2a35b04b40a351ab8a760bfc11151a983e6073c27c872d104e1f328d3c3b70c1604b423c51a5828e468e39e87138fde1c4a8d0c79b102a1bea8cfc1510c5a05c48cec6530e3a1f5c408519b829e18bc18b80858ca61d9c4138808810702140048082a33315a48cbc6570cba1b028cac3bb2329168e2ab831f00b609122cfc5a30a12167a8cac58f014a103a225c5df0895464e27985df089d46460ac83570305463e279844aa2fb45f43a6518d8d4617b4412918b904e1fc28c4c8150f351e3e372878ea30f05640f551858af615e47c547b3902a1d323c8c6eb0f651d8637587608dcf1b9c3c8518387f61bbe3778752a30316848bfc79b22fb20543f2517b8d8a17b23a2c8170e89150e2a0854322611e7e301856c8ddf1bbc3cf4743902a1d0a8bcc75f0e9f201c3a75177820e45d63e9870b8fee1c2a8b9c15d02b6008a8b8c15702aa008a8b7c0d90209206602f82448deb1dac41388188de7171436884e701b207f427d87cd0fa61bd437987c10e161fd42558103083617aa8b6c09d052609c28b5c347066a0d1451950e9832a066420850d58d561aa41dc83bb089d42f687490d5083a42f2874c41b083243127c8c41d21d10b6e10c851f0596091a16cc2d922d645b47da82db21050b667c882f105b20bb47cd516d85be0bd47c9516ba2d63e468b682e505f63e428b6cfa905c241d28b5cf9d20da0ba485c5169868a0d1c44443c387620f0a6d8cdb122d2009c0158e64a2d336c46e680311b5d36c6014802f006a36c28b3c1ff0751) (ReplayFast.packedGroup 6 0x4c1e0c4838b036d4b9e1cb9308a2ef271c53d85ef161a02bc0f78b21036706cc59286d509fa1f4c15192e6836702bc0f786d1255a45dc3e787d300c61c8c38591f90206072c06c81b3158e4d448f5838b16520ccc0b48af9144a09a492c9244a5cf2b1c38592d381b2040a2f7c9c714f64b4c58285ef0e0a1e8c9739306a5a729ec4e381ef16424b4c98c870b0fa613e2969cb2126a22ca447d88f9164a1b4415492d30b720e2c57c8269248a07440ed81dd0336067c8f58333069e0cdc5128aed26aa008c11c832f0d6e0a7a9aac0cd050600f40c153538fa647ce3fa91f2a6a30e5c99652d3938e2c9459086d503de4b4c97b522d84d2096c9168ac6a69f19ac1ba534d8d924d2e1d593498d1a4d1e4008776a68b1e5c3e953438f76120a972c459160a4b9458a534180de0412966d2cd0bd54a9e27e92a702e14ac636892b125594c7e369931e8e131c6c384533f8e821e3299ed2090e094cee0f18182a67319b41f884aaa66f0ea499ac71d02e14cce8b9832ea6630ccc0c1532f81c610e2996c1f124b94cae33f84b6830f061c0da53298b5e14ba993c15906594c9606c932387564bd408153218b8a4c7a94cd31f0eee1a7c94c531fa5f24c7697185eaa6371a34395c72b10454afe0db92bf02054c662298b05162a01c48e05317832212aa98ac25504b208ac199834f066e2894576931382b20cba988c053240147e68fc81b6a61f155c900530d8302020a985c15102e14c2636483aaa60f123458d530580e20412981c56107c94c060ee8122a5ff19a425552fd8a6e4bee95591d70b414b4e3be91e709f9100e20180a68bdf117c4e381ef00e24b4a2f4c5ef0d3217a297cc1f125ef1b4c1d552f58e1a1df2979c49516354bc636a83aaa5df00f411452ed81b64b6e96d8104a5d71c2c08252e98fea17b2973c45108ba2c5459280db25cb170c1e68438a5c71dfc3fd52e18dc61e0a96fc03d25254b761a783a4a5b71c2c3e984fc8e3b1c743be52d987e20f3489b52d7879a0faa96ad25f00fd4b4e082810701b602bc58a845116194b462308459164a2c54967c5c30bd94b3627e92cba3ce1fe2964c11f01054b1e15382a1164a47cc56352c585462b1a961c5cd051d494e2ab9252a583041490f85eca57f1c2c39352bd8f221e2295dc7ef0dd14ae633484a8a56f10647dc52b5828e001405c52b389fa4ac634688010f9d4a66400868ca35305448d452938a8208a292fc04f00a207aa399c6ed0e65492629f856aa2ef45dc9565239839e1f8291ac1030bd6487e38787faa42b174c22651f7802601ea8f2c5392525476e2e98606a39719a440351c181b604128ddc6c709f946ae3fa85eaa3531c6c0b8519b8d1614cc346518389ca46a28b7c3b1238128ce1ce9248836707cc0d946f787621bda417c53b237520b61a0919a90570e6c94c4829883a48e2413c093230520961a8925e903b0d44519481b841e48d21e4c3b1079120561d89214901b15f490f480789ce47da3fbc03523551f5e29d91ca8f971b548f247c7806e476a15bc215056d098e109826284cf084c1334265842609921ffc3b507fd1e060fd916e87af0ecc1eb4237842208da1fdc3b507f5098610982608447083c11142bd842a0af215cc21505710f161d883c488ef0edc23b43d387660f4a1eac3b307a90f661d983d888e70edc2394475876e11d2255c4e7095510de27584368e631e04398477f8f021dfa3adc7810eb51c7e3c0871e8e1f1e0438741cf8fae073a394c7d70e511ea63eb87a88f331f5c3e3470d8fae1c323b9c7d70f311c763eb871c800f1dcc00347418ee61d02381c7730e051be63b986f88ecb1dcc3b246ed8f961bb2380c7cb0e011ed63e587b48feb1fdc3fa47a78fee1e9a3cbc7f70f2d1d263fb87488f7720343dd4795901a1e52400c81d10351f0e40e87c28edb20743b647dd904e1f72378c8270de11f0641387c08f73209c3dc47a3904e1e8a3b5c8270ed51d9e41387668fdf1fbc400479d900e1e7237ec8070df91cd640a87348dc7205437147ad902a1eb2351c82f0d451f8e41486a28fc320b435147df90561a8a3eec8250d45153e3f1854e8a231f7c28847db8fba144239ac7db0a211cce3f08510839f1ccc0e747318e6a073a396c731039d1bc639681ce800f1bc400346ed8dda001a374c6e9000d1b8e3718006a393083c29991c8895b139c25644a989ce12a2240c4e90901120e2748482886b13ac21a443989d610e21fcc3b507f10ff61da83fc87ef0ed41fb4479876e11e227bc4e509ed4abe0ff84f8a4eb0e6c93a52538432494a92dc21b24b549361cd924ca55b07f427d52378daa478a11ec57d246d03c6078823ca41f0eec9075211877648428f7c3bb23dd46c61d891b0a55714dc8e751af843a46ba8ffc3bb23fd205e1d98816853f0e7c14f4229842e08a2227c4f3089d104e1dd8412881b0eec206440b8776102a224c4f30891111e2798446889b13cc226432b873a0caa197c39d065d0cc61ce8330870f0e6c1c3438187360e021bfc39b06fd091610c82448483086412042478432091a8b6c21b22d90b3610e82cc85a30874168423f843208fa1f2c3b907c9122e278848a86530e74194432d873a0cb216ac21d05a90b3e10e82ce85a708741694271843609c21f3c3b907cd0f8e1dc83e287bf0ee41ef43e187720f82207c3bb081d)) (q (ReplayFast.packedGroup 6 0x77c13e8273199632f40e08cb7036229fc65d8301199a1a5465c868906da2a5253fc337197a1ad41cd86ad073a29fc1c6869515114f3e1c58afaa79b022c05c53cb86da4f262bd923ca78f1bf439d4a7d94e20e3453e43d780960f5a9dec55507c94ebe308812f08ed32fe1ce8cbf190633146268ccd103605941a793c6998f1fbc39e4cbfa78a32e465f93c3198e0e746668c4d277a00dc9d7860d05761d8c3ae87150ffa0514310816506a64f1e1af8cbaa78b0e6c1ce82cf059a145c0068228a75f4ebc1758cb8a787333429c8cbea7830514389873d04454efe3068620a77b0e6c1ce812502560b3465c53bb8a7618349dac621100a4ec63a08222998f4ed49d88663198d4ee61cf811f276f180c15453b5866e32ea9d9c49d06bd4ec69d8839d03660d8419f8cbaa7634ebc65c8ccd05d631329d7c39b073a0b3c1668517001a31341148ccd05fe320a9d6c39d073e4eae029823ea75317142f5521588b648529d3c39524554e9633587dca7470e541c68af0a7431d9c3ba53198c2a4c629cfc66b0d194e7679c90dd05fe3e8a9cdc4ff08c94d560719354a733479c3cc84fd038612aa9cbc09f012a10b29cac16d0e361f4427e539380f201dc0115391a5ea0eb29c7c1890cd60dca9c6c64506614e2e36a9386a71307f498a538783fa13f29c2c63502a60c5a240c1510c5a1202586c39116194e0e3e887d310161fd432986a10bc94e068b9802305820cb29bfc7f50e4d4d961a09364a6fb0d040a7862f062d4bce4048189072219ac979537b82c2122a9bcc1f902e14dde316864ea6cb053c9b25375832607029b2c6cd254f07e4953535f83ee0e54364834507514d661cd819703d54d0e037936685b70b6c9b253398bbe03d4226440381de100a58ec15316394c6e1ba93178eda1dda978c1ff25e14bce3b58374a5b719b498b4573832e49322b8c5710a2615ca8fcc1ef0e1a1ca48fc52b3815e07bc94ed1bb22ea040a945c1fd25b548d60378170a45b07241ba51ab827a07b40da514d83e646ea594c6690d191e9e3d387d2964b1b1c9594b21839a041258ec63506291cb639681708f4b4d0c3d247ab8e621eaa58ac72b036d2c360c4866b263606da396c71b0e592be63e9869f23552bb61158256958f02d4376c7030f19061e3768752827304e40c34a7b8d92289699a83ac938f497c03d48fb8e361de41d645efa00a092c7d941b38bde06cc2688b20836706cc1538b2505422b1c0ff86f28bdf29ec0d982a7164a0a8456388f91642133c2f748f983e21bce36a935309f917be53d8b290bde2c3459481b305420a9c5638b25072e1b242cc93208bdf29ec2f781f3251517be53d85ef23764a2a2f7c7d90efe4b9a265c4fd22ea4b4a0d9c5ef1652132c4e381b303f6032c05480bf09ae4d6459045ef899609d40d980bf019602a44e381fb11f623e436485ef164a0a8c56380d925a64c8c3858af90ef60e6c0cb837f070a0eb435786b306660cdc1a78aed144a0564164832f04024a722f7c6c90366132c0678b0d04fe09d405f80a9138e07ec2f78599246a441c563838d15f2065c1c2867f0cfa2c74208844b25e64532265c9c703f606cc9af84d716421b542658b2505462b1c27e91eb0fa60ccc19b834f0e162bb4512878102b2018c92744cb8bde271c0d9935f09be2c3426b8b2109964ab458e87cd24121bcc57c8197245a4912379d2ad0f9a1f04336819126721bcc2558b1516362b1a9b9c7c30f9d4d7e0d984d11652271c36481fb03664d7c5905371840207029b7c3ab26db06dc9b5c7290ef94c5606d8102a5e70fc458a41b3a62a2ca49b58b0d25e6271c53d80af03de06ca9b5d31509b22ca298ac9c714f607bc973877d23ce46ec5909315138e07bc973877d0e521c341cb91f8a62b02bc2668b0ca5e7133c59052e5a67e0f1a91ac59924692c6e1f7844a8bdf17bc1538b1aa5a3184c32452c78a8215ba58dc5ef164a4b1c3698b1b25e61e8c3f892d096372c9436985ef258e116458a85c305422b1c07192d10fe61fe43f887fb0e8e1ea4904877f25ca0a3c8f883ad163609341248aed0c8e4c52979c1f7144a071c59285ef258e4b94979534f83124d3a963cb2103fe2c949638b20a6d3064c0ca8022a58f1b442f784fd0fa61fd4963534f87224d3a9b3c14f02e146a603691a8a6cb0c8c1684b05815207022f7cb0509a217ba8c3c07125811c263848104960b461c4e38b2103fa0a8c56386d501b213f43e9870b020a01c45825187a30e2ca423684df0bdd4d8e2d093618e061fb2958c2710505461e5908b250da217bc4e39361161a11a42cc84f3255a1f4c3ec87f50efe17ac34f85c525622b1c1cf80f50f9647ac1c68aed069e2be451281970402461a9b0cb250da217bc06789c703fa4d7e8f5925d069e0e345128af926bb080494b535b8936020a991c6c9071a4c8a9acc6d511f623e40de81bf09fa47ac3e9870b02064b4c06980db158e2c541cf84f303d645cc8b8916a8c7f18fc360535787e24d562e68436a633184c360428d8b9a0a32962d0e9089d4a6601980b8a2ef163413845ef938e29ec2f78b0d22ee4a6422b8b15258a07bc05780db02061c2c3bd87050f46173421b83f1163a4b9c25e8b28a53317bc94c8b29099e45da984c6e30e6e088a94ccb25138e29ec58681ef0d8a16641cb929925cd48d606c85c52469) (ReplayFast.packedGroup 6 0xb9c63f4c49882e15e42d04c33800a0af2608c53d00724f9c6a28c6918f2088c20b93ee97e71dfc40940998122321c608830b1892322c1718c8f05660e6c1ce839f01323214560c36d04672b041168ae48133322c17183b127ce351404c8c97195615d465884170a6a18341194bc9873e2efe1168ac084670acc10886b50d5a0e741cf86890d2a2b248e8823315dd2ef63f787e896571b3c1d64a6f87360e74572838b14dd2bee541838b1655187606c81fb264502460488bbd0c3a32c23ffc11901a118760488bbd18222fcc0488bbd19422efc6088afb05ae323c30e8c4907360e7416a8125002a1ffc8d98c8a8fff182c1d887fd10061fbc3d6847708f61ffc6198bf28fff0acc10885750a3a14441f2854d19251ed637187108c3b2fcc2928099190a145c28f8ca10c160b5c1d882b3042215ec3da800319161a24311861d0ffa1ffc3c587350fce471c2a6859b082a105c64985e31936325c08c843b08cd1ed62928099190a15ec28b851f1942182c16b8c8b0d12188c30e87ff0f6a1f9c23c91d3094610545e44c338c1630ca57dc39b073a0b340928afa98671e2c6198415236118763f588030b3618742f1864b0ad23292619c7b50f1611e48d884a31793105c8f78c9695f732c46508c8f1892322c5e48afb17e709fc6554bc98d6a1ab45e0c27f0d292ef65de93c495f700dc1cd82fd0d1246cc57d880307164f825decbbd17922efc5e08bf304f6302a5f9c6ad0b261ad434a82d717e609ec096860b03ae077c60f81c123661ff440187ad0f1611e48d884a3082a138427f8c2e97e709ec6194bc984fa09ec61f4bbf81222efc29c8c8f178309ec6124bbf812232c45dec27b18850246048853d0a76353a048d3ed177a2f0462193ed177a2f04605803905fe30cc5df82b3042202425e0c039056608445e48bf3178236446d282ff012309240484c558492341a5f9c03905662fcc3258d5d1b3235e41258c0518aa088a6bcc2f91a5d357617f82b304220e7c3fb873d0fde0aa431086030c1635e25f9cbf31ab94f4e28f85170add4f0601d93d29b2b003400d80d098ab00ec041807f02ca010c62a4d5d856609246ae93b91a01348e8e391bd0b392fce01c839d17e636641b3836102ca0b5c9e04c5587620acc108839b073a1cdc39f86e30e2a1e2c04381450282471c16b81a7082a0b3400680d097e70e6c1ce8c550c12182c16a800d002a0acc03f824b17e5315601c839d06ce059440d8d2304fe36544178cc723912f2663a93f718aa198c159839d06ce06041258bc8a7df1cfc3c591c6977b0acc12493ed0566092c5de8c0b02222f225dec2b3007208445de8bbf1866310c17f809181221fda5dec2b304964fbc17f8bbca7df04446024bbd8566092c01c822302222ef40488bf2a7db309462f93ef27d90246305812d076e0acc10887370e7e1cf43d687150fde11dc23c91ad028a1884311862d02a219a40c581ed0d86194c8cf881100921e640e786e3012212aa9fbc24905654fbe17f8d4ea7db09fc6a48d11006a34fc111873d0fde353c8d9c60b23654f8e153856c81330e6c1cf8098a75b10ac2364d5d856609241258bdc9a8b0e6c1cf8585013129fe8eb859c856729fc9d682b29873032415442b385664f8c61c821f27e90ace9f18c3917f200ac53f82b327de088a159d3e30e7e1e2c6a28c3900560acc20a93fd078932de1b68cb6987330e46ae53d5a7961d4c38093cca41b038c9064d5da7c6351261cd3e30566105453f93d5275a35746528bf907d24fdc40a827327da09f413d878319ba33cc6cf8d2918721ecc9e553fda7c629fc9ea83e91ab94fee1b68cda9aab0fa46aa42b394fe313415953f98a4a09c26ccc12d1b314fae32586208fb7022c0468cdb27ce34da159ca7f05664faa3a6c74d07890ace159827d1b3d0ace9fb8d4504e6337410993d51aba4eb45fc83e9009600b41d8839d073e15ec11f824127da004c28e854719e60acc6b7840f085e0f5437387db0c2236429fbcd450a723692514c33714514fae9f593f59a8a14f465253eb94fe4fac65293ad27aa35746a28bf907d2012c01c839d073e08fc12093ed002614742a38cf307360e7c1388cdd044634a439b836d0f661e3c11e83d51ade10bc20753f38a3a16ea8b5c64b22d60d8c67d53f185c234429f5c2d727d64fbc6438cb105d631229f7c2d727de0b8469453efa7d633ca9f6c39b073a0e7c11f801505aa147c12053eb87360e741cf82cf059a147c00a82468133026413853e9811602d215ac4ff08d90ace2bd83b1042a0e6c1ce841701260f143c187350dc60ad41598b2aa7cf0e6c1cf93e58b1e029413853e3989a29fa9f0c715028d4f7e28e840ea7bb04b43058476a7b71b548f553d9867626729ebc7b50e7d4f561ce839f0ac2017c1234c4d873a0e7c8c54a7f94fe31329e9c07d27a3004c06853b1a38e4ec43c653c38c06118a666c73f19971c0405c4cc58876465265fc05507c932f6049857d07f9320e04680b894ff33149e8873d0fde32fc16b8a7f190600d439f8715028e4f0c6668cbf05ae332c311839719794f4653f8c83041e1fdc6664cc5825a3312918c5830b75332e3058cc499771f9c2cd4cb9a78e02d265bc0010006099c8bc82bc8d471d6c3514a7f84f629fa60ad23102892a260a292890c4129fe6268c15197e1ad41cd86ad03ae))) (q (q (ReplayFast.packedGroup 6 0x32c61c78cb0900b20148e34d0ba3d24aba664c6ed07891eae3d5843698ef13c427993ee987b036c9454bfd80a60202559c11f08d5251e96585ea900b1e3438180b88fbf10949fe447da79a1bb41e443fb90161f7a1fac42724210a063058ca9235903866a3847d082a2acc6b88419187a03846d18da90a720fec0b284ed09e231dc1408d930c160fd4219862087eb31dc6a3847d082a2acc6b88cc917fa364c0968da90c1600b429c83b10ffa200c40287ad0f1611e41e383f507d2251a664cd4708fa10545598d711b0613cc2768419187a044c232447d88fa351a4f6c11908c91ba63c886e888fb50246d48539238e1e243f78d930c1631dc23e94030c41251e6648d5e928307e437fc6cd094f13f423fd26f0ca511f627684f107f60594219c64b094110c60a881f90d8e4e521fdcc7707f60014000940b0f1a1c5c0a294031b510feea05878d0e2e351c63b803713da11f46b886ff0af2105c3c1918907fa364c2388141094e0fec1da843109da36a424e8d0b17fa33246af847f079a012c21980071282251c3669182999313c4279928707c233240218211000d502e37f8d4708fa35c420b83c9281300dc63b528980921b8a37fc6ff251230f2375c6eb0f110a0617f82809a5710648e346ffa81231dc6d48d2b0dfd342e21881811b26342c09682f70289502623e8d710832351a695c1b11a551bfe017847d1ae2023405c86ff0e260524a01c2fd1a5511f623e8d9295cb2b943c6447d89e613bc23e8c3d2422108c6c1447d88fa31da9f5c0a90505201e27784f30cbf02942c7841288fb11f46d193fd0842360a23ec47d1a8e138e017812d076e5024414447d834e138c23e865f1a8d138e27684ef0d06138423ec41f1b0510c6a0193eb082a502c63b8d471b2636a409680370c1646c43c1878d0f5a1c5c23c81450cd20bdc2188d71100e109c3e48c3d0efe06b49d34431a7d61054a058d931b52182c63b812d1a8e46c43c187ad08f2062ca018669231200dc1d889ed09e2138c2798d83085610a461e8da3035a02343438bc90862357c9438cc907c2084402186e2886311fc23e8433086248e2a05cc771a8e364c6d48037236204b4a0453eb89de13b4a01868309c2069c2788c771a8e364c6d480370a7204b430581410e2a200c69584a105fa4faa070cab3082e35c206ec0dd01c21b8aa01cc771b5234ac17e8da91a8e364c01b8539025a182c8df528984fe368a8dfc14519534a243114281850232a24f6c9ed1a16351c63b80371b2636a4305812d05ee2bbc23b465f89de13cc908840b081a4ff461e85750a3a004c6d1865f1abe0ecc29a8ab3237e20a2146c0e30519478e0f98adda80613f24f6d1e315ba10544f685e30b66368c20f842b1ae2351c61e803326dd50269178140a3c727b456e86bd0d5616cc3034add93da0a9c56e4baf825a182c3994add89e613b42328d82956713bc279921127fa30f420e8da293db27b427684f308c6360a4f6c9ed066613c427693db176527b619984f109e62acc3688baf23c61df43bd91e70fea4ab44f682a115ba17b25d7c6d10666170c2f687fb0efe48da559c4f309da13c45d783330da6170c2f687fb0efe0eb40f884db1565501e36985c303f650169ff83ac95bb13c427985c50b862b72a01d2cb0bd9500636983a6a7ff4ba43bd4d458c1a04ac1e387830f1a1e243ae87171a894ff627784f327ef160c20553ef80aa0f82347c6c70d1d4fb631686cf06a64f9e1d693e18ef2202c329537b8cfe068c1c2534b8d9219a49a5536f8af2348e29a8d22a607017c98151d98db24762991c12b0c1a0bac0a29223a4460af2980c1d1260146062b6856f0ba619626ccc6630add364614892009af30af48bc93c89abb15541f14d2f828e33e638986fe99eb46949554cef8d6e181a672c2fd036246b264bc583081d31fe2c7841098b313fc2314c53811a106c05a4c4f82fe05e40f54bc9811a15e45e44c1185fa46cc0d888030e2a46b2605c31904892f2620d83fa977f0c641684aef8f6e2b9638b8144958310741e24a6f8d5e1a9c34a47618c8e4dea3a8c013081d1d160468579083646041fd4739806200ac6de4363825e0b8415e8c9704450c4601a836d0256099c3a887b30ec21cdc15e850b04450ade3a2873884c7026404882630a7a00e41cd839d06160adc605831119ca33d4111873f0e7a1c543f7836314de2b9426e838d15dd0d8e6728c5306c633bc8d6860b19610d8e159839b17910c4629e803905660e6c1cf831118fe34bc09582230e7e1c540a381a714de0e2c5df431185660e6c1ce839f062231646088ac1189d0c46306853d00720acc1ce812b1aba088c39b873f0e7a1d7438a87ef05760514310831102ca192c1b18cf89abb04ac306853d007235741114c0b856e14f401c8c1b1816307c621812b044618346aec7370e7e1cf43ae87151a8b1fbc67dc2bd0f8e32c61c88622995714f401c822298f32fcc32742b798f2314c17f8cf484c702640488c2519d20acc62f82b7062233ec09582e7006a344465582230a12142c29b8d491a8a336c1b682bd045a1d7c3a78262995733a462f812b05ce00d439f8715028a05941ce830b06bd0ade09582e7006a09fc6a482750a6e344466d822306da1cdc3ae82b699430aec64bc75d0e6d324e97386f10ee9321e0f8936e990b202c3924c7985d2) (ReplayFast.packedGroup 6 0x26be4dd8395072e26ba4ddc9bb072627221eec3dd00c153be0f8839328b953b6007801d01a14f4600493d08f4b13ac3d254eba1c23b2420e90c2a9d30284a695345a68a0faaa73c5992599539636783a8a96b0ee4a5a54e1a9c22abca71c38d15195386a4b838b16b9537e85182e11fa10c4e0a78312a9bb0e3454554db88323d5a592c599164952d61dd94b529b303ac224545d8d9e5172a6bc0e700c153565c883531489534e2c48270a9a315641ef4ac98a262b22a67c2e320e941b685c8f3105d641b2599c151029e2cca54ac38907260e5454a54cd8d9e1b4c5c854cb8a7e5102564c5150bc129e6593839714f129a6534839715912bdea658a7907162bdaa65c39307122a42a5ac5212969532635886a90d2a13fc2dc8462a98f0e4c1ca8abca913025c04a81ea890718b41e694890905493615f924d03b60cb29f0c35327c11bd637a939e8e5719a40c5872aa98b13fc88354c397e6459aa60c21d06611e9e1e687a709f952fe2a8856c8f4f1e9c99754bd83e20e4c1d454a786ae529aa5dc34728f952e628f85250bc1519609e839328c94f8631681f70d9e0e5c9f0922aa8cb07b41d487790efa1c6c39494648e5706d43959242a96f0cb4195815d240152b6363813d295931e61a9935f0c3631e2a5ac5270bc152ce1c69444a9630afc1c154af8432087419554ad83da13f43e887cf0e361c8ca32d46502d951062a88568a81b176ca0651d583ea475287fd0ff288243baa4ac153288d195632a9494a9570b0c19654a9867602daa53c2c3264d1a5e7e183e91f75195631687b91012194a328c6550d2e1942a52c62d0ca51eae36384f68f4b0fc43d5433d829e0cf231ac0e302a618d2397c76d0e5d18d61e686350f49528e3b084a0a02b405480654a187e61cd2a4fc3952889475603791d4a93b1b3427e549b8036005407b4f9982c20cc2786d41b1e1a3e647ea4f299e523f4478582eb1f2d3e6617582ff1f31526615f830a8f4b1e9421c51d582a252548ea8170a92f0e5ca2254738d961794a3992d69f6f1b2c7db549582a25232a49c2bf249a52460ed8330a91f053c18a548d879a18b4241548b8da213da786d41b1e1952260e68438a90f00e48e3546fa8de3952a42c37703d5520e31783410ca54b3636892cca54f1b549535481826607aa765c6d1254d3b1685e8ecb1d82105c762547f9cbe392c20d8dc6a8fb0e4ca22547b8a9a0f62a3cc417079151de0968476a3ff108c8ff547582c20cbaa39c7730ff151c672f913107d2451265dccbb0e7551be89483e9227d02160429384a8db42fc71283e921914166826905907d23812a35d1531dfa1064898546983e20e5c91547c38f861ddaa33c6630a892c560c58b151651070e80783e9202d06ee3318570837306e40e181ba82e71ac4354869482df05cc0e2816ea8cb07240da546385fe4ec299bc48b09412cde59b833914893ef63678fbc9f93016c1224fbd83ee4cda745cfbd1d1610647e4546180be4802a2fc62f233a4d0a9d0c6cf03ee4e82a2ed3e107513f066f38fc11f71516e02e848707c95166361861b0c9d515e0058013010148e6317814f2471515602980510661514e36681f909f93e867cf8fa11bc1514620b8814a89f46f41e451f7801647daa26c70318a53f061f48fc0a7434df49d083a89f430fa47d05345a68a13f26f2c0291bc9512e0ff84a6a89318d4a23c3cd0905511695791e922cd510e24c846a817713fc23540b78c5e194a000c0bb000202da6aec0551ab90fee1fd86529f6f1794329880b0fe50a7614e85e09da73b4c20b8ece9d0b3a147db841b1d053a1620e84171d09510620c8ed8a87f1ed40a3543da26a455c20c8f00a877080c0e051ff887a47faa1cc60d02560af2a1bc12b05750d8e308836299eb00c467a431185c60c428b7c53522dd482e0fd920aa3670bf48d94c118a6630429b7c41726dd0b6e02d82daa68707d49a153218da64c82992c1fb264950962a89424a27b44f4729541982665062695c0331a5547661cd91d899cb00bc6724c498a6a31229abc0e326ad4b4e0fd92d2a4bb07f492e52dd83ea4b7294ac217252950d6366882ca86714f4a19473980721ce29c7c391271d4b9e0f892e690530ec4414480d842620323fbc20f0fed459e36a9166a42b03ac90a543380720f12a18d431126a0e2c45d5431871a0e5c44c53b18a7a4ec2132c08b0af60992a17c5510aa61b026c8c5571b210c563178314a85b09a49bd433d80e60cf49bc542b8a4214642b4542980ba0f82a13c587082550962bf853f0a5d508e02c81eaa4170e949059246a843394ca0fd13d224d50761ac82409e533ca417382ff21453ca67b782e91e51506ea0d90ab05fe3cb2a0dc2e905ce3dca89ec3e9227940561f4901498ab3154159541983c2077ca0bd31905a5505627980eb03d521f60fb816c90f721ec43e852ea82707c40fd81f7132d50461c4838b14ed503e2e193fea81b175c297540b883e502605184b108214ec601c93b0a807062c9ca53fd83e606d29cac1f3036d4c1e0f89306a5171b349bb42bb8c1a0aea937c7ad08ed489627684f3023211aa678c12d025633c28c1c623034e1a0c2704da9841e1fdc912880c9b470c641b04d938076044403f4d83830201ea636c31905a200546054c5198da201c6284d718c1618826afc78d0e064fa26a3c21f27d5)) (q (ReplayFast.packedGroup 6 0x569ead386a10ca547ae36991eaab8f18e431b852eab8b0eb40e687790e3648d2a7dc5a929f5169636d85a50c6e19929c8c1fb27214b060fd80db0da6170c96055c386ba15c2ae0c35b2625468662991a1179156fe0fd806d27234e44082523583ea48d2adec01d082156ee1cb8c86ab7314e43e3860d195111f620e847cab6f0f7ca6895b58aba1b02ad4c513045153de9d195a8a19f53dc86755b388a24ce2ad8c219053d56be02c83e0ab5b1714ad355ab83f60eaaad4c38916a5569e36585ec8d4713ac2e686a3051d56969c88102ab4705640c155a188a2112aacfd1a3027d567603f804f00aa1132acdc0711391566602a807eab2f0774063943aab2b162c20555938d962b72ac8c6cf23d54c762b38565240905260ac836882871b4c98e83a6800705240018142a3c71b448f145e587e2170c36285990cd217943fc87990f5212ac21bc1cb086d563e096812b211149b61a78337145d2af61c68abca3672e3c1cb8a9a982314cc8d94589805e304216dc13105b509b6136926c853b162414e55558a7a5552a94c5932a5156363379262a99717c4a65548f8682523a997c5cd265d529e32094a6a8eb191ca3a54618ac251828ffc58723fd46062799180ab171ac435495450d292cf619b835116792ce61a88337167155162f8954484871ac435482430d294cfe99f92aaab1347d4ac2c3512b09561e86d8ec7083a42fa121c2431b9d357e6af83c4a03f407c1248fccab0b0d3c5294243854e090aab9c00d002a0202a92d4d30505090e1218172a96b095c3a38778a9572d641c58aaaa6470db4991544181420ddc09981a48bc315442f0424384fa133c26c8243023e090c0c0857f28ae130c208830b0b6a0a84aa2868305ae52d4a2085e10ab2457caa0864b1f9a449c29d8cc71955510610e82430302176ca6c940d197e0b0c2478366998f331c312529182e21c7638e83a4a503014caa8526d833e0e125e0c03700723c2a5a3c539006e4a443124243854e090a570c35114bd090e2678242950b07c4ab547f38412116490d42438d621aa412186948bd70cdc1a88b46848717ac2dc85b51782090c150954504fa5494aab9281295517ae5e0824306ae56142da835d28820ccc2c982a10b7a1fccab984dd27b617aca9f8ae1168a2ad4116901524d91fce121827d06ae56142da835d288254d22f5d56b0da617ac0f887f3156e2a1440594a8928f1b444a3948aab0b0a842ad557d87162d5a121c6b10d52090c34a54ab8bbe1adc10c95510ab6503402d94aaa993547cab542438486373e13e830c84872f04199824306b255f4a6485df0ab61374a8985930b7a4f6cab5953f15c22d1452e8ab5045a01cc6e7558380e63902abec24306b25514150827d0ab654d2121c5b50afe2f04aa083b90ab2090cab982a12af9156e2ad8240ab033fbc70e824b1f392cb6542838b165955f6abe85e0aaff06c49ea556baad65472abed5150d6e176c90e836706620b0c10e852e853b156c14e557b806647927fbc5511f0715042b64df79cbe09348134deb9bee3e9c7c18dea9bef3fdc7c182491bed3fde714824b1fed3e0e127824d1f0555e620e9362a3f740848fd8e54aaef15f41885575a04e3f4c1258e5eaae711042148462aae3156422085e0aadf01cc0b8556d87d2451a9f6c1f727d955ae97185e6aad33a241258e9c9ff3093c1258ff89f0b09347c25567809a1ccaab2c1b10501558e8b89276a5cb32ac29e803925c95566aac8366aac304b4933c53924cd557e29c8fd4aabb198c2b5543399564cfca194bc18d621aa45e0555b861a556618c830aaaaf3e046f48e27049237d27c0d557049a093c7c055579f4a092c7fa55558a6a3f4aaa9c5370a7a44c2aa8c55b2401553e7e784171f895536305860d1c29552e3068622aa93182c31155479c6a3ec41259002aa8b1544aa1c53f0ad95506a518366aa470e2ca91553fa7b62e2aa9ccdf32a7154f686c824d203d54ee1a78a3e9be754ec6f98de6aa7709341278f7eaa733fcc7d1824b1c4954de2eb91ef29b154d6a998e529be709246f94f8f9f1e092c7f155339f9a092c80f4e958096012474a50178096012480b5531806e4792a97c455243954b601a8dd4aa5714d493353638af6022c9b180b4aa5314d490b552791620e2c496552588c654929ffc6d327fe4be2a92c2052a2a060aa91c189190d51760f8945c8cdb19b425555218d9e19441d6551f83fe07dc521551d8da60eb2965d48b259617a2a8dc3e91dd1179e36985e6aa331b4c2f39517a5c64bdaa8ac1d303c6048aa89c1ff03ee07c45025511aa220e341cb8a8eaa232d8c1c58ab896d3145c1694abf87122da2549cabf071a0e5c5494abf957e0e2c5b4550f88324342a86c1db03c6029c8b84bf38b0e10f420546bd8d7e1af42c4827129d202740f5465197e61942a85cbf328b154262cc939e8deb1bd49a7550781b6036456f550580760342395c3990e5526c61c683971361540e30d86c303f60d1c9d38bf326ed540617c8f6ea9ff15fc2dd54fd868e52f2a7dc5b50a5d53e62d88172894f1b3431684a6a9ef38ac1f490c6a9eb53d41a28347135553d60d98353133553ce7e082f5228344ac8a083e91cad19363ee86850c995176317833b28b951ee026947aa9e300ec03e53d9a9e20d4c9ec54f193560ce44e6544b83fa1bfa4ddc6cf2895) (q (ReplayFast.packedGroup 6 0x49e2146d389267a0a328c9c0f5232559a615f8608ac2b14e4b0a56678c7a0cac2d694b69d1708049ac4e859d0a3a2a9e7c415276129f61cb8a7c952b29f454a93ce9e073c0c17d82e69e07599c78782e51e05599e17182fd1f35599634986910d811bd61c886f4acc70afc1b456618aba191c65f565f871a4e7ab2ec6d70cc9596e2ae863b197d15fe2bf85810d814de60a7834126f152169bd84e096cf16dc2d5852e957b0c8ca424a91957a2a441cb8b66957b0e2c55e50d1882e4342aa9d5532aaa3eeab2cd3fb1de92b1e4148033158d595e01b83c4acab03ac072840eaca7183415e41ab835604a40a34c3386da30cc1335231884a48c2b28d1052c9f457c344915c88b703ac2e9845b231d5936134829eac973ebc1278e30ab1f07f4a4e4fc982b23f22950d2a100053e663238f98a78709cc14f4fe98026002c03f4f95887650a2793c465054e118a233c41d210e106c842841521163c9c2338fe90aae180c2b685150a82423c7ca87f70e6e1ecc3d693c30822128cac7847921114f0e20d841d210a004c0529201205e0a14132506f8b1612bc2084ceb88761582233c41d210e106c842841519d610fcb25810f08cd33ae20e908b210e106c8428415278610f4837902f18fe12bcb26823319d6465c2b8506f883a421c8458603083a421c84593c30836421421e822b04b60a7cb278e0f03760934837564f823e0aa29e1c41d210e13fc9e1564b883a592c84553c3883a105484593c3210d593620e964b8c06421ab24c4152785591e2579594ac8b180c2b8564388760f8ab20c60308d958fe17482fb05fe3c92173d63f05ce0be4841563f9e9a0b8479755c18c7a5702b1ed2f5020158ee1c592f8ac7316848be823cac6f06241c881b6a6cf0ce49b34a7d952a29f215dc53f0bf216ea11ac75d0422183409587350dc608d415d463f89e218fab1ad31905a92a2628b85ba838f182c0968a88820304040e38106ac671b2c3bc877b10161fd4ad34731829e1cc21c1c1db070558c6364818b190d58be1f89372ac5b1904197833105860da29b9c4fd26e612aa98dc38b25f2062498d562b849a194aa84c6c52a11589621485baa45b48b418b55b186a248daa87c51d0a4a0b4ca5b5481a9023be21a4c34906aa06ca43bc87710ea008a47dc16f03ee23ea538c41514e2098295bd2b71f895206895841d22c14fee893841d22b94fc635b9281065d4f1e2c18410a5f71abc1c1516b9d8e543c85f4d798dda02ca6a7c21b042e0a0a6a4c6ed000134fe29a853922c934de20e8fce9a2300c411193c7016133a629f8c8f0b75336e1a78a6299970d3c5334c8f8a3a14542b54c5f8a46146c2b54c258a52146c2dd4a718a4e14642dd47db843656c23ebc39d02b65204304c63d06590ae69b481c084c313fc8fa42339a2208cc16b8a71191e0e6c1cf826119b64f9413b82751a6e35246128579083614dc97d86891a9d09866a78a7104c20db46748091191e00c469f87d70e7e1c546728c5e84c329c4647826119d2024469f80310572317c6a7873f0e2a3392130c26114e2323c15c803104c50ae65388c8f0fae353a130c23305ae0acc39b87b30eba182428782bd0572001411682608c131ecc538923d04c508ce5388c8f05660e6c1ce839f0c121f6c68882e104651f6e3048a71191e332c612803127e21f6a665c27527f51f6e3048a71191e0e6c1cf8d1106da336c9f2827704ea34dc6a48c250af2106c29b92ab0fb64bec39f8391199518265388c8f07360e746748d4f01220b3c69f803118be182440d82ff02ca45ac9da4a71ac4a33a462f812b14e20b5c6a7860d2c4a33a413e827304f658ac6a48cdb1af23092538cc5f2c4a33a41cd81d703be09ecb158d110382309417181b114e158ae13993fba7f63442b12c09104fa3524b128d109abb10ec6ae5629805e06c405c56278e061fb48e956259a7e353c2c48c5eac4707dc0fd89a6ac4305641ce86c126260cc41ab837b283118d62e68634ac3f53ec34a561d8af61682b0dd36127995866109808b0dc533e667c8144aacf0844ab35617958e2052b0acd2b251e552223cc60b08f1584e95691e9a3d254720d0c55507bd06760d0819cabd300ecaf453478d164d1ca7256119536290c09e8b00ac1f068c33f8382ac1b155465f560b884a56f20cec19d00452b7e1508adeac13080c90d545f8682517aaded5bd0a5d4cae391877725cd19ee0d1932a8cef19dc33d852eac0f174c8c75605a7ae088ab01c0eb089957be29c95eeac03123c2b755ff8aaa15baafec29128c157ee1509460abf300c43eb43ff89d6139c049857d07fd57de36d8606abeb15ec65d87f6abe7174cace43f989d6139c1fc55f185fe000aaf7c3c7257a11caaf6c03d010146e62bc91b888e7182c27384e908e557ae3db87410fed57a604d8022abcf139c274860b07924af423955e584f632ca1fbc4eb09ce15e41fb4dab84fa36aa1fcc08d07f111d627384e9025a11d2af1c27b1889578634485330b35577e97785132621577601e805300fd576e9f2918eabb30e7431e86c0a653169c9944c7f814a31fa2b0c05f0ac1575e2b385650a5d1a5e34b8de8abab286403689be8ac315841f155d380e601c44cd55d18a3a14542b755cfa6320b3a9dac53b276957360368a00ab97155c12255c9947e01b44eb530583f64c12961c0e32585) (ReplayFast.packedGroup 6 0xe5c93c80dd81ba00842488971131a250c27488b11312072436185190a4215bc09489852d6e10c442b815300c610dc4b292d728e61e4c3cb880f0c9910de1dc83bb023e53620a9c2052d6e072436183b9284246444898153067e52947db88110b321efc4ab948d08aa2592218d6b703de07e48c34129928622c400f8011077204a4218885700e2391c1e689652d5a183c0688dc688630eec102845b232225944898635054a235a094c943003200441dc83bb030201fc22d8965079a0d4486540dd931200844c684c512f6072436184db12ae04a406e8984825307244c686c3077612444b8894306a2194c40888130f7e1dfc1d681c503f6523442b845b12c901f61dc83bb085e0fc41e68465226d0086094802100fa22c421884c512f510c6094807d131210c44c28883054e0d4c4c686c310ae07e4adf4431825201f44c481c9004222c44c686c309b603744ab41c9877218b4317967a81bb19a427385992d6e1f743f087f101ba2594b3693a911ad03763d4879907e210dc97f407d80420ee41dd80dd039201f426888b50972133427f88ad114653642f288a680fb00840e4801900220ee4a15807d09a2227c130c4ff284107260e4826109a220f2130d68507720eec2688461099a229c44f88a30972123445692d9115107260e484d110c90726b4296b32d5e09840e496b084c3123426888a8839301bc06d81f502a2523497587bc81bb008426888bc804304a41dc81a700422634446899503da232c266895f06a61b3c06e8861039212344a6942b12f2467c32a941f08b225b20e4d685054a25b425c88e301c626042e687a481bb257c00f801101f2034406e968512da22344a691d5091a25e206ec3bb14e1008609481c90042220c4c489570c32215c06e88d7026e259407185cd04c104de1dc83bb2d11037630c88570d8607b4b3e8835075e59b44b2839706a611dc3bc877d0eee1c6c3948799100221f409b813b054a2614b5b82610396037437d843123962ca462981b68c3359f41cb83531f7a01bc4a1460f88a64e2223bc35328d109861308431898225ea130c6c303da59f41dc84e70cd2062c0e792390fc2244c316967883f3036c06c96b48043072424684cd0042006400f801112b621dc9f08952839304a40e4839703e20eec24681f9265611dc2c98261015206dc0c5833d097210c223bc39703e211dc9a5833c88ef0eec23b84310cf624cc9f0892688ef0e5c36481f107762ca458a8821104602a43cc877f14e25aaca34968506a625a2218c96f27c225f219ec3bb10e107e619e87230eee07e219ec12903921b241dd9307015209842c9966f10461dfc0fcc82528d107261cb86c903e2069c441898906a60ea43be87770e5220040e4892d2ce6542442b82a71309072620a83bb2d0d04a648e93510251063e3bf92e6831b1714a734129923a1b1c0108019003e0044094888910ca136c262887710fe19a40c6887907e24e643be95b0831b222427a84e507720eec250876109ee21b43e687d30c5e1c2c3ee85bd089e034c0ee81d501d620e40fe8b05020504a648e86c7077207e409484fd0fa21c6c0c689750ec2246419e8948831b13d423d84a0825304a438d87d128a504a648e83b902521d84b62412986aa07e436383b909fa1f44405812926f205c40a581511216122c313865282531b1ca4186c70252063c16b889709b61314482890f031a04b401481470e221eb4a528476831f183c30c864e831b07e436384fd0f9a1f041dc83bb02da10c40a581c912164bfc24583f112061adc484806f089e03ac42241298ed207e416b83b9025205b40a78f531ebe0fa4481412983f21b1c1d7802909fa1f3495c8129028e1c443ae818d2d8e06440c7883110661b8c0358902906318bca4796530c9d06361d783bb0cf6131444d8831112e0634944937ca5731f0495c96c7098a59d432956c7a906243a48ec88d03f2265436684fd0fa2202c1dc96c50ec2520c48e56c589ea1282465c3b902a2053c465528b8d9a0ee4327928b0c5e232ab3ac3b90c5a18bcb3a47a583161e92b61c3972c615a8630896a0ad83118c23696bf81d6113ab5ec6c927215aee4bd867b12595ae636985ecad6f170c2e296b592ca59b446b56b389a2229ab58c4d111715abe268889ea6d70e5c8d5936b26bd4d76458935d12595ab61dc9389242a114c42b80af12ad5aae1f891caad5307c40c581b48d1719a4364868aa62f4c5c9c756a7854a01fab52c1e10d812396472876111e15a8e31e832aad4304bc8bcc36d057a45e411e4d2ba3121e0c695569f832e0dfab4ec53d1a554c261768caa952b083c018808d261129f653e8a94ad3715e420b859c87070afc19583290d5e0e0ab4cc2a712895a5e15088c6a8a314d4a2856958b8a170c4b4966d11bd5a4e29a859d237a2052b48c1f7069e5472b47c6af0d295a361f48ee6919724743b089788bab0eec30391f50baa232a9c4c3b907764e22b45c1dd03aa0702b44c45529b15a1e33d84e0ad0b0ee41dd85d308ae111ab41c45929b15a06b1f82e6acff0c84122487190fe19ec438567d8772053c0a8967b922659e63b08970acef59dc4c486d1131d59de36586cd130959d644b876111514b362e192ccace702bcb1b5671857e0c12b37c391273d59b62ef83b9077603d4227566b87720eec2e9844ea713174c223533d871a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e044634477869e220c41c8885255a1b443e993530fea21a4b3692cf10f111be1a7888310f2221436a81ff0b862b7222dc0190022020221bc499003d10d624c8942877b45d43c0434987720eecb41433d83b620aa0e4c18b1925064631e832e82db4d744414153a87a49a4891841b1dc904a60fb951c803f007c0a989890daa13dc3ec877f0252209491b4129803e126c4c489490daa13dc3e9870b025221740b6807105461e0446f416d803e126c4c486d509ee1f4c3fa8437131d04a600f849b13121b5427b87d30fea10dc153898e803f054c00f807d86a25642010c33f2895007e00f8021077207244b887610922244c441834100fa04a4b3b84dd11624674248888303da0ee43b08913029e00840b8816d00c604f447a8243128650ac1a5942109b23162094c1f70776116c4b28341029e130c4bd84e702520a9446b80e30de2062c0c841298eea037449681290323137445841298716539206ec67524c501f6248888307721d844898341029e130c4bd885703ea01f438c9343128501f642b81f909ce1d9c378833d062a064415585731259007e03e80dd003e04a4010849b098625ec42b81f909ba13644588957015e062c0f792bf24c619d4a93407d80fa008406e849b02521364236407d8042037424d801f130a5adcb3b84c312f618b427483bb2856452c8ac84a52319007e01084d90d9a04a401084c30692214c42684f70fb21dfc06e849b077a01f44288683003e004426e80d1107a10d40f986d90b624e24301846e86930ef436681290042037424d86830a32007c290801103fa4e1c3ec877f0692137406884350db216c42b7846f80320044237966b03aa078c03f9331246d11be1dd846523ea17542188950886b0ee41dd942b08da50848af8f6b0302436477a82f72296449cb0a9158877b04a4424834dab1e1f643bf95b08253037424d834d12860d3401084c301ba126c4bd812902ca1a0c1dc83bb086a23d4121834b09b225944ab83cd07e244e489d8f5b222a11bc2388037077a46fa21ac3470c5a53bc458434d81ba00841a68477086a11fc26e889288ff1b3427b87d90efe07fc1a383ac886b1b3427b87d90efe130c21a94fd11e510d636684f7297611fc460966d11de10d41f884d911d911fe0ff86cd0772129c21888ef242a564c47b4477869a23ac26e94bb113d10d63e687a30fa21eec21a434d8d9a130c26e824303fe13dc26c87d10f9a1eec3d1834b08fe11dc1a688a7113e0fc421ad48d079a073421a447786961b34102862d127e25841e6949508ee243a23fc34b0d9a0814316895112720f34a4a890508ef46440319344869b062c36684f70f9a1e8c3e887bb03fe0d34b1793570d3e120cb4b434d84860d2c36684f70faa249433a82a124c6233447c896686970ee41dd96be86931364010433d9162215c0c581f90de1054e26780208253137401040dd88f6008426784a08043037401088ff132a04a4446834d0d9e519445e81f7069a232c268898d288a52743e8871b101605b417e928a8253008406e88ff132a0d2c24889790c5a126c4dd898c81bb0d240a980dd0922126c09481c5872a49e2094c98912e2072436184e9038a04a4404834b28b107164c483b92d6e17344c28965242a540c42b412987761f749d286692d7503760a98349004214ac28c85270a42037419e888902521b0ca2c880908ee220c246887b09d211fc3ee93a5038911fe2e285cd110a5a1443c44778252516440891e70d8613da19ec33d00420d2406e839508ee179219ec021069203741cc94ad067a04f41cc861b1e990cf600c85190a4200441dc898909fe25242b7808128410716334833c82a70d240e29169038a0d2423f88890d92054a2f2d6b1288a262223fc1c506921b0c30d839508fe18b49bb8c7910261dfca5e916710ca1344441447f8a561464293852108ee21ec246949f110511de1ca861b0d8631e40fb869d268d07161a4849109360d0c23b861b0d860e540e2966d11a2235ca619376838b527c0e4897112862594a2c881110261efc3bf948d038a4e9a23bd49f13110d2601081b30d8611dc2f283490922126c47888f509d211fc460966d11de07fc27e87cd0fba170c15188f688ff126c47a84770d86183c23f87aa8c1f124447884e911d6126c47a85e508ee1b0c1dc83bb0666186444981f3086213f447787cd0fba16f42e284a7089e23dc42080d30c1e4acc4764619892223c427485e5003200441dc83bb0402131447984db11da1eac3e687a30fba4d5c2de84a711de113c0f1807f03050d26010834910d517961dd866b0cd223a433d88f2894f0ee42e285cd11ee48544774477877218b431788e4869300840d9835306924f6c47a4349804206cc24688f127c213444494153a6be1df48f394652d624abc4c441298a5614642938521077218b4317887b0ec221b206ec34911120d2c43540218042126c09489950042054c06e44318b9a1e9a0a9c49102a625e2094c0dd02520084248843112ea252436392af0f9a1f4c3d187f5086e263c9ed8201003200441dc8333066e2464ad1807f242a25a41e6932f2d4e237a21bd6950bd910c601085190a4215bc1a881a70922059416b843106ae07fc4dd84a70c5e242a218c1ff21be3cec09680031376129c388862924dd04a606e8021025222e424888a902a707fc1a884a68253) (ReplayFast.packedGroup 6 0x53b2308c1e3053d183e00b800f00fd179628d85230bb312642b545d5871a56aa290c1070542041c151852110960ea44a7893701b625642e184d712ba1b140fd91868a43212c1d4894f126e036c45081ef054625642e186d3230d122e1a795be875303d42ef87da866b164c2f44107820e223c1d4833511c10ea61d4848b11aa041c10b821b0b620a0c15384d329d9122e083888f0752085c10d86d50a42238424585b1118a175414145218daa041c44781f1043a086c1cb8521118a08c41c088d30cce58c49a680a90b26353a290c107111e07c429085d58152548a2e6c0cf0b66353a295c77d23ce4e1a083c5cd118a0ea4153883f03f6134446a8521015207ec36a84fd0fa61c2c1d4821704324f6c083833300c63e04293c6032a7114861d48d4f0b2616c4470838d0cd64d321d4c21d042e14ac24588c50752223c29085270712135ca2288d48a4f087410b85268753087410b830b117e0ea409e8867093623541a1947c875314ac24588c5117e0e4c0f888d90da60d0c1d4877d0e5249f2295c8e10a56223c19ac1f1072e146445f83350efa1dd4394876b0baa234c11888c5271e49f4173c2eb05cd17560f883350eee20043be87290ef21da41a183970432062c334868b24864dac0da88dd10ce0bacae0849711862c74467452b843a085c295852786660d0c293452b91c223642e688c5071a500429585cd118a19ac1c686d326910cd61ca821d043248ac9af8333066a219c93888c28b9b087410d969e8a57085c10d85930b320a0c06788c88a4f0c1445f4521861622fa28cc21d09ef085c18542e7843a085c1738fb4894b401c7da824b1c7108c60d182308917087410d92748907176414f447f8d9e4e4223bc011263a48ca21cc3cd0f461ee421c86a1288d0ef61de938a88e307fc22dc5c302d910de9818435acc24c4a218c6390ac50f469ed8b0087770e5455743b9802219e433e95d6875f211c038891e870f20ec038889c8697553470d86111cb90d262a69566854b217c038894a8463087410d867f070d07e60b08647266d05b63699404826f14fc2dd401f9be23ff41f48ffa803343b41f48e348023149c00f8435003e126400c85270862004444181f72cfa54743bc871b2add004609b852712ca004447a85210a3207e4218801f0772125c1ae8971079a432485d93e3023e11dc710413783f2149c008801908620d241a5813711ea5adc1218957131a1664542956b028622c40fb838d018e05b20fcc0190da6149c218801f086e250c42b81f9272201bc24e8882844314e41e3416f893a0202008c01f0932007c293849d110608c41108011116204f40b74221acfa250c218885703f201bc0fa870924690046262897b003e1274441848f12e2250c41a82d70032178c28c83af0a4200441dc83bb018e08a42b680730d2e371c7258e471c823964110969d011a0f4423892e08463007c24e845a82df250c00c85e30a3214842b680731bb5006623f8231090605bc00f84a50032149c27b40198772485415280190916149c489448b8a5608b4245452b8a4e235a245c52711ae10c400f83b912ca4b0c3ab871b0ed24e144b884970c76122c441814b03ee05c200cc01f0032004424f8461010214aa252c431003e0ee44818849242a0a9449d88c701c61734116828f0eae48243b48775270a1f2c49e8493128511fe23f801f0a4e127c4c2447f928a08c442d816f122e120c218801f110a053c25281f7130a05c424983490e3225cc4b387b9289108c607c8483003205bc008807f0462240c295852709fe244a118c483046203e400f847f086908c6008801901f201fc241801f0baa198c7308231003e198c7204231890614ac00c816f0a42091400f8df5042208c411685e51cbe17fc46d966d2885179672c860b0776392c29c83af082e15e439a87832362376a2eac4830022006407c807f0a56148421885190f3e389a295c431003e0ee4a1086631c49120e00f849d0905149e21893da8907120c29382a70bc9149e2419699003e198c00c816f0a4209141dc8527054a40540398869045a21b2293c0731109120e29585d510e505be00f85270a3200441ac822909060ee43b0843100320204331860f03ee05bc4b988f7128a054403981710c321c720b7c01100320204218801f02de23c4475815100e64a9c24c88f482df0a9c0fb8519002208a421883b90c521de438d852b02e205bc0a8893d0d2e0bfc730462983ee14640088229086248dc1d2862900e61862314c435003d18661dc869705f63982307c527003e004424180190102198c28c8359045210c41dc888510e621ac34b82a7054620e443481fb00e21e04730870b05f61dec1d245278906149c2f2c8850862006428c852100222514040856d0ae701cc713452789060a9c92a85730a4e01cc2eac071107115ce43985270a5701cc03688488a4f10c471286031c4d13de24c8856894b10c4953447788620ee4237c3e9219510c600f849d094a0d3c199801f0032146429080110772020419b886d0c7a10dc218856d08ee11bc3329421021e4352218c34f086e220c36a81ff0a4e148428c852b07720cdc436876110f6129427b938910f20a8c218886889ef007c1a7833710da18f419986db0c061992253c44f08d512961a788730907127400f447f909207ec36a84fd25da1f4c49d870b2cda)) (q (ReplayFast.packedGroup 6 0xccc77a808d0b8e3e347bf8faf050e0db49c888468b8f1e4c10d910520ca55dc7b54461862217fc10b821b0996118414184bf29d9132e0c285ff0927085c10d82a70506124c265898a892702a424984cb899649e2188c07b050a085c28d852904360aa42dd82e782320a0a118c18504620b9c18884d128610c4618884d111750ea610b851b0a52086c06382a707510c461888143842e146c294821b054e050c06383a9850613542dd41438b8e0a9c03d821704320ea445985090b8a164c7d890030492050a2e3c2a70bc90c46364807b050a0aa43078311107603640fd95ab0efa12ac38680a9070f0e1c07f43118022183c29682170a3614a410c85230b9a12fcade8fff1f5a092c71742e7830a0b9c188898b071a24aa28cc95d071a2482188c21704360c4415384cb050617ec2ff871927b5132e36a81ff00f602a428c838d0996211a28cc07b0996217a188c07b050a0aa4a1882170a3614a410d80c70506136c2dd42e785ce0c4227bc5c52a310b9e36481070eee2004173449380f613dc49543a7842e08642f74107843a08641d583a725e207dc199810711010b9e3648231030a01ec10b821b05ce1a342c98283015249e449588af018e13da173c66b24f224aa118c185034e50c4249823103124cb4495423184620b9c3be92e685cf06140d394310462124c394821d042e086c973877710020d8c495939527fa02a414185930d1e0c2c473963f05ce3e4a27bc61d10a9124e11881850926069ca1884f70cd6069c1d485090b261e8a284c07b050a085c10d8c3905050ea610b851b0432148c10d83a9184a0a0c08885d92a8d13de0d3943100f624bc0f885c525f21df43cc91cb125212ec49085992a31124e0d3943106c64b9c3be8799239624a425d82a7042e086410d860f29da124a255c2170432086c249c2830bf6551a1b1d2e70eee20043648189042e086cb2f8521190d08c60c281a7286224d41188311a4f2262a118c1a704620a9c0c482170a3614a410d89910da64be4643877d01521e6414185bb097619b44bf423180f60a1415482170432183caa382a5042e086c71785fb0506109ca76418580f6087410d823107020dfc3278667030a065c188891b12fe22ec19b81f1045a0d8c25587c50f921da43bf9385246e0eb44bb898b0d9e124c4c943638622193c48d8337043a086c1bf81971176061410b8363050602a427b83930a3223f227bc1f126da0e92256c729036d0d8e1b583110c9e246c10e821b06fe065c45d83ef00f608b410b821904fe0d8c7ed8f791d2608f491d851b0a5200c43de85bb12ba0a9c057885e86c70c4410e821b06fe065c45d839309ee23f2188c21d04360dfc0cb864f00f61e5c3d2822d0f7e0cdc1888363043a086c1c086b106fe065c36483ef03ba12b49ed88ae895b01ec25683ad0eea482496188a509fe463a256c1f70936218a1b1c07b046208b413f87a70432406c344901c8623087410d837f032e1e5c32787a50f7e01ec118822d030a0e04333836b042e0a0c3dd821d042e086410d8363062239fa1b1c39500f622ac10e821904361f2c3e680310faa3f7c7f5808b247a14242e383631a2212b4923875b0f911f560188219043608f40468fdd1956106466647cd842e086410d8f77047a3df23e5c7b30e6e1d4c380851b0a5208643e5803119561ef480685fb0b751f2e10b821904363ddc7be8f7b0f83106401993cc8f7f0e5c3cb43119d1e3a3474b857d01260c4473347bd80f60a1410c821b082a16cc15480f927d202d40468fde8f770044296851b0a52148cb0547a7802214b428d85290a46109cade47a5872e22523cbc07b0f4a08b43cb47a5843a086c1bf81970702199c3278231042e24343d288948f2f086410b8f79043a3f9c3cb82e9200d1e960f896310a424d323cbc21d04360dfc0cb82170f2e0c2c4484797843608741c086670f2e1e8e0f8934c8f2f085c10e821b06fe164c14180a9030a1b24add464f843a086410d838106fe1abca4845218b264faa234c2170432086c7ed824b1f110ea610b851b0a52086c2dd94ed0505041e19b9271122101ee03d8521020e0ea43cb8963054221540fd82a313061b4ca0792f680f71e5c03d8521020e0ea4327892b071a0e2c4c588af0542137c2344797820e0a8403d8521020e0ea40ff86d509fa1f643bf846b0bc648dc10e821906660d3c1a883370f2e49c4b5188868f2f0a8c48a4469854611a203dc1070546041c150807a8e3b436438cc2170432407a03dc7970e321e5c10c821d002e003c10b953900f649c448a83370e391c6610c821d002e003c10b953900f649c4031810707521c6419b88432582241a38cc1070c9e0ea410e821b216641c481e871906da501c49147978f2e198c62f4797802e086410b800f1b0654d23c9c21d213d1d5e06d93908e3b14849ed89828e33148408383a910aa11c44274709915e0e2c49546f1908e0e2c41d469d83ee0d3c0b6465583f65472290c4cd0a41193e10e821b06fe0e040ee86b10fb5186625d84128a43041c29082a305420ea410e851b0a52086410d86190b2609fc2dd927509ae193c32a869d107622cc0fd85c32ad60ccc1a88337116e5a8c44a469d815e216442385c307164c7a32ac84f015e2292327c51b0a46183c2ec821704321936ab48dc68c533a44740824b1b7118661508d4f09a2) (q (ReplayFast.packedGroup 6 0x1e4e127947e8eb731546524759872e0e344ff472d8c1a14cc344857b0c461ff43d9875d18651c8e17b8169038d1c769bd82d48293052419847198b8a05b2384c05d28451c1e05791f88def068c33f94b08de3080492c81c08ddf0b4c16c46a99f6a0bac7c943138ed20c4a34cc0f30045030e061943a8d1f0a8c9f246778a46155c2aa8061004519b635b86a90cc9193e2ab856c8c3b1564ada460f868e542c9d3401180222d9a2f7c01129f5179e00895e88bcb0044b0f45dd802256f22ecc0110ced0676008819c8573004415c45d580224da22e7c0112639169600885a48b9b0044ae345cb80224cca2e3c0112bad16ee00893288afb0044ab1456b802254322a7c011281914be00894248a5b00449c9452180224e0228cc0110bb9142600885ce89ef004491044cb80224812264c01122e512b600891708047004401144ab802214ba249c42527ed11c617b87ef0e263052234c08b1a211186095860d19410fc624c8368875f05441cc43a98a6a1bda1d3cf8f1c0d0e660fb9290870f00cc1e1436383be5a921a2c1fb07590ce636485d486230d4423843038d92597a158c5c52d7100863178020855f1b2ca5242ad83fe584a152c0db26090a361ac9668851714f4aaf428983fe588a143c011050a01ec941425faa6e580a12ec34528c908c61cc94ac84370ce49d0420d8d9e52a2049cfe104963812007c09309ba003a0c2c4671d65050e075918e820f07ec382870b24121dec92386990759005e0a8872c801f003c2678092801f087410d809324ea003c384801702070cdc9ed4017843a086c0499275001e1c2410e8219002e22549ed833306a25a8c45b40178436024c007821d24ea0e2c4808d0b050d003e93c80171222003c03d821d0436024c93a892b04ba22bc081810704be20dc3418217041a086413f822d1fce3de480282b1055e0ab429b81431be20444a768855082a474419b85cb2415050e29b807b045a083401582230e6e1cec37187350fce037c02585cb0c66166c8f8875b0a9d041e03d8219045a3a4a081c09300f6085c10d80a90506164c2d893211305005e10d807b042e49e4457801710aa0a9c4c185c50da6040c05482830b264c7a081c21d0436024c93a95231255005e93c88af002e255410e821b012649d4495800f00f6085c10c80f9015e53b47498283051216c44c181072c75005e10e821903e2086c04992751256062410b85b9050602a40648855095a1df4ad583a50d9e0cccb518986801f061410e821b012649d403d8217002e0e2c45781ff0daa003c15385b10de20a0c05494ed051a2294229807b01b2085c10c821b02063e347f0870b049200763bd83ac801f061400b838b00f60a1410b801d0432086c00782a9028622cc118859305061ffc0888fe11c0a092c7c6423180f617144a388ae802f086c10b8f89043a40b403d82850a36148c00b82a908d237fc82381110ad63a943259049006207ce17493ba8287050c0494017854e086c00b800f08d201fc6ff4185843a086c04992751256087410d809324ea22640c2807b050a0aa410e821b012649d403d884701b222640f982170b620a0c0548231051608b448082870efa1c3407f846900da092c126839310de3e1c1ab88e6850f087410c92372b620cccb518930846301ec42380d90eb21c341d780fe830b087410d809324ea01ec15388f9125d050e2dc8508820f1dec3fa877d0e1a01ec10b821b0bce1484969409381260a1c0c28107034e50c40a182a70a12164c973877710021b2434686690cd613044944143830a041c0d3943101260a1c03d81f1054e14244c8859309ed041e143810709b622ea083c287030a041c26d9430820f0a1c0498185054e14242c9814309920ea40838929125619a40ff934c820f19ac15385090b264d3403d86c903fe041c4c1877b0b8a1fd42f34143854e14242c9807b1166050c2e288af03fe5462049c287030a01ec142821704360aa42e685b328620a0c0548093117620ec36480d903f60eac3be870d070d024e0c2807b050a0aa414385cd042e086c2d98283015250c42f18415046207c4049885f01b20a9418180ff08d20e9c65e917f0b3d0c0e10e82170e161dec1d2833306860c0c47e42a580f6024c42f80d9030a07c414282a9050e173410b821b0b660a0c0549431054a03fc383870b0e461deca0192dd1316126c44542a5854a024e0f8818500f60a1415482870b9a085c10d85b3050602a4a18841504624b9cb18877d0e1a0d8c42380d901fe11a42be8093197a1bbc1334287830a0c4403d8285055212ac296852908c21a0411883ef0a3216ec4bf83f112d6171c2658493131609fc2fd86d5050d171e2e982170a36086429184570c1e463ca9a953903d246022ddc07b043a085c3648395071a239c42380d906060ccc1d793908a330614188807b050a0aa42558231042e08642e386030c1e551a255c07b12ba248428c884b0d921754992877d01521c3425580630f010c461188185054e0c442dd45c7a20a17ec883841721d511862308231030a171c2ddc07b050a0aa410b821b0a3614a42dd8283018e50c42ec943112ba24841b188a08bb3085c10c910720023ebc20d824b1daa044471845c788c2061410b8219054e171c2fd860f2a69171e153821704360a0ca7684bf09250a1e03d82170432086ca99871d0f26) (ReplayFast.packedGroup 6 0x1f0427684ef0d72355c63780371b1e14e46be860b025a1f54250864b276a188464f87fd100600f42a087ad0f1605bca2b947708f2471c66183cf082a084439a840d07e635a23eac6b918de35f409681c71b1e182c2328539006e0ec43e084ef09e6059424e881b0f76051464f84150e2200f42a087ad02de57442b784791986102c2a38211294235a235cc1c709da13cc3018ab28d5713b427886ab0d7212840b288368d73591407046ab893a192c23287c10d561ae441c86650faa31bc6398c81107a182cabd8c0e8fab11940e387c10faa54c430592c91af91f560e392c91b1d1e8e029930e88cb071c69e811f0faa324469e81c718ee34d44198d530f4613b4279846508d6577420a841f0852178c6608d391a9a08442a685330af21cd48dc47d59a7a213c6148d530f8213b4279853b0faa11942358415083e10a42f18d391a9a4aac8eb91cc8fab34f408f81c68f4f06c46884433a55600c465c43f58a3e145c2b641e7966a08b456941d98a9a1cd20e3c433038e1f845e341c781c210cc5f38835038e302429d81e703b20fd43e0824917ae155c93d8c03083a212a0f3c64b03b210cc4218c090c162fda0ecc43317ce071c60483f506661f040f386ab09da13c40ec86b909e6060c250864b0cca2fdc3ed860b17d21e9cb2488228867071c12783f4838f071c5e984330fbe192c3e08c9101c21f6c64a8cb507d21f54a9847df838e312a219c3f50666079c27684f103b2060c25043f5838e0fd464884331072071c1fa8bd301c21f6c64a83e918961f0427684f1196a328c29c883b253d0fd621987df07ea20e440384ed09e20fa425080e102ca1f6c4208d5b1036319a41cc66301c10fd663187df07ea071c41c8c291aa6350c29d812d01c213cc27784931a720ed43e087db1a6a012c54a4839907230a46a687c125561cfc38087150a6e00ac6a183b7025a214469c8a9518a601940a24851883e34f241cc7c109da13bc6148d4d1aa6485c6a192ab0f4604b439e8cf50fde460a3efcbe707ea2f1c3e088392d3a20a45f587df18050fd61fa87e1909e2fc21fac3f50866071c07084ed09e61f6c4288c91193e3254215885508c6012c1f487e101f217e40b28caf082e0ea2428c851107a34f2428c7db10a20fa441e8d5690ab13b4279842b08c9214627684f310a2214e21589ec90a31f0412586631986155c93d8d89107251421fac3f51ad2213e41e80e087eb13bc27983f490974cfc1e24843838e2f4c5f380391085211e1488282907b180c91248398f1a1d04655443383ce07645ef81830865201e3e092e483c314e441e41c783c2071c4238bdf0867343c3e086ab09da13c435c84a11a0a315c32586650c1633f43ed953107d233fa0e3c1e10f821aac35c8807106a10cc42586650a821f6c12681c71aa636746408d6719a204b42d688390bf615b20e3c64b0f82071c6318c7318ce182c1f491e4838f093435c86ab0cca150432587c1109e33046a185ad038e15b429985fb1a99213e3e085390e46356c13d83e9186e4a840d88d26906f1f046378d8f1afa558469e4433906a201c42381e10f8213b42788169106e03846318c730fb6182c63383e908664792403c1e10d561ae440386651097211c27684f10941201e6048bf70c162f9c29c87db17d220d442387c109da13c4279827b178e128432588430c42208c401860318b210a43c58806908f078492b484586a22a4a0f0c1e101c1201e4148c028d670014b1441e184f6198c423830104fa13b4278883b0fb613bc0ec81e1038213b435586b30d2a138420a88350ae2180c216880710962144422884f1046319a425cd3310963202422c85104421e1c3f3884f18ba303c4228c7c909f1f0442748519a2a318c6148d4d0b12350a427ccf10f7521364d889e2908f150435981e1045200240068273070a198c423484b99ee36b4623957f19c5211e4238849a61e0a8c935484783ce1ae41b0833127a60b4a421c7c117ce4794604483387620ecc69a47c190661f0465a8d3305f23202419c7c11066323417f8c5c90671f0417d82fd189520968c2868922dd1f06412884319ee209416b86b303c213bc279884704e60e1407092df0a8208a441a80090016003401f883305a6359c2928c811b3a311c6718c091aa60ecc0258413025a06c4b0c8d770df61f02423cd33104b038416b854104520024419803f25be20d442382fd1a4e2f9468a8c231a3620941db812d0a72012c1e387832c3209cc66c484785ae15041148009106600fc96f883518ba2f346318c0f18ce14e41f483c70f0e1f9c422827d18f9211629c8689083a3124b0e8c50907f20fc114484390860b941718c80908731741758d32908330246a983e91acd20fe0049200907b0bac94648379a1e20dc640416f80a605bc939483b82ca128241ccc091b5a0fa40b4952a906f05a46044835906a00dc0168bcc906b318c0148be6906713c4279855507cd20c6153808290571474988482597ca0fa468d48239a7a0fa45f847ff806e4a823f8c29f05510f0e01b8147245e0f0a3f0c4ed09e2198c25047db89e213cc0d042e98a760ba4aa547d58c16328a3e6c5e30ae11f2e311850f23a51f1617595b88f7f537455047bda7660d823ddd1b1006e2b923d3c5392536521a307c1ff0c5a183a3d2c2a315ad1e8e3058d428f2f0cbc198835705a5)))) (q (q (ReplayFast.packedGroup 6 0x29ee31a8a4294e312cc2704a5ba88a1efe3df839707162d4a219c41b0865291e2e7890c944b28946e084171b91289620e84191c99284e050827093ff29cc1cb8b06823b0aac9c7410d823a04340f5463f8c7e0fca4f6c5cf09e1271e7cb8fcb1f8a3e34b508fae81d33f24102885d01d248024ddd0011f5e092c71849b18d2e237c17c8018932b028c206499389da0b524c8c85d2401263e3448e56931b234c34490ce91ef066447b498b829e29ea4c3c39d130e262c0de930093170814088807700f20ae24c4c1f10759261e0ac810926e1261633a890c93070d3c9ed49818c5a58ac96145a58b4a22f24bfc151144923de0ef8363032e23da4bec37b0fc125ee4bd824f049a3de24bdcde3049237c24bcd1071daa10748754977a16a3ec44bac24f1c6925ce71a824d200525c67d890b50492400a4b7cdd31e22092c783496b856625ac1268249179d25b61278fc08a5b219c051852c92b70e6c4ad496b85662f741258c8892d3486470f49679976088a2d2c5a50c7259724b2c22b048213ce15984f292c710749d84961a85251849c683de88c3118411146a58d4a1ac4303495f869e0d4452342cb858e0b2c1af495da402004c44c495b8102067c45140a783b6029c2644387806635e41c349598036028c0b1495796e22ddca4b8a9692ab0dec09982d492a70e74264802303d604cc1984951833a21aa351c0e30d45253e185929705a925364a68a2f075e2d0a4a6c14f0731252e1cc8a2082c713dc0b148e7857e239a496c92d15a1252601c8e80928b00dc7324943899a128249fc249205124f695b8e8692770e6c0f549138686244a49cc6ad0d7e181a49bc6a719dd24d6197966306610ea602583a8926712c4209472380521c8a498c4b1081924be8048417203124b61168b30925754ec19b95c1166124a602580491ff9249e20791f4924b0d445ba4923873a12ac46e8659296d24869ed8b0a86930ecc1a4491f87324f6c521491d922e3b4a0bdc0e102f607aa48dc36911992466907943a922f106c7c849158ac20f7ca14938c92270d440d94911a4f22dc2487c7591415243636c8694921719641854635945e295c509863514b524265c68b3528ba2a6a483cb3b173a2b5c31a8b968c1f2db45bb8afd16ea183c5b848ada7b62dc2448c8ad11220bd47b749058cb2171a0f2c8dd0659060e0eb81e50305240e36586529203386484b83e9211923fe29c853d2a523f5a321c09b089d13b61cd83f309da190a2c8c6af0b2123f68628e2907d2433247cc8a323ed16b679c90d721ba42fc8d892bd27b9091e2d686650c7a091a2c8c59111b923de2bf86808e5704f439548f581c20f92479c85d047d07560ea919091e323741f948ef9dc2546c6e348ed81c20f82475c63d06b25972474c6d70f81055e0ab806091cf0d5c99346438cf212aa31fc63f0c8612aa472ceeb1dca0fa46e548d98a3a2362471d4db1ecd23867388e7b082e39d21f1c61d07c5237e7aa8ddb07d23d8246ec6450c8212aa46dc58b07e5236629286488347068c0f544898912128246bc65b0cc20fca46ac00f099622d2469ce1d215e0fa485848d19b723b041f48ec2919f027407b48cda8ea1282465c43b241d23266548146918f414482d83e91c0d23162e686648033006487a48c3a31e23062b09420917f46548fa48bd916a1abcb2e48bb8cea22d245cc63d0cc922de2af967e896f13842ec84b6916b1b5c34a48b3891e4c0a458c6af0d4a1992457c1bf037a07aa456c8911e1522aeaac836882c7058c0f548a9a1720bfc7984887910e4422453d0f31c620fa487548a58b9a13ba243c049075105ee24383e082eb05ec0ba81ea914705dc0be81ea91430bdc7da489f8baa07aa084c115021207aa44ed23f27d1226e7438f8d005e4fa2203c407014d22662ec887c912f224c39f489584de1642449c02f0e2a1c0495a489185e60bdc7e840858c5e0212447d3e92c321bea446c3571105222e09681b1005e34bc000488986ee0a0a443c2ff1e8d221632c82d091074c4cae085530add22061cb8b2290ff17d4a5f487d8b16104a43dc57b2c7121e624e808290ef08b4364833710e752d41d64107820e0a92438c37d04e10ee61cd83b907e510ce046843290df00bc67c8c5290db12742b8419f833e066c011486b8146104219fc53f24610216116833f0109041e19b822d020d21a60ea933a90cf0e740ac81ea81d3081407481ea8d535a043548f0690cb580cace486386ae493a430c49103f1161692d85850859217e143829e90bb016c02b81ea90b7077490790e90bae113242cc0531b220a0a42bc11b03d5215629c92a490a30baca1b484f8f8e48bc11041e7873e0e740f382b2909702840f5484381b6170c8c3470985fe4b92070c0e10e11210607089c68c3b038430e447781c211da41ec0e12b9d15fe070857e90770384745483981c2599241bc0e1157920d6070919690670384627482381c258d2403c0e12c411f5e07087d68fc30384a0b47df81c252223edc0e12b6d1f5607092d48f830384aec46c181c250ba35cc0e124651aae07091d88cb3038498c462181c24d6227bc0e124bd13ce070925089e3038432c44ef81c213da276c0e123bd1196070919887e7038436041eb81c207aa1e7c0e10e120f8a0e3d311066105be1a993da81c3038427984f1038e1aac9f784650762) (ReplayFast.packedGroup 6 0x50c139854f06d2089c0a1836906020d9c61b811f0236042c13e803d042e515caf68bfd099213dca2a962d0d6e16444a18c091261153e32d86630286020c150811f0236042c01e827d042e0ccc2a7835f2bbe515cab995ed09922f1c27b8b6912fa18840b98499220a22669ed8ab88a9f196c3318143186e020c150811f0236042c153827b04fa0d6411393ab11aa57b427b854f123e126444c491f9922502244cc44923ea4574882915f0d122cfc5d48b9b1756483456d454f8106046c0a195ed09ee515c13e82a106b24eac32d8c370cc6089c180811f04f6085c2168c911132153c4994907805e4f520a1c083023e050c1ce83670cc635fa0a1d2c9028521f621684af10f90ebe5bb8397152d050e0a183690616050c1b38369063a0c6c041810b023607aca4c82d7054e15c415081112ae6515c1d7828327ca534c13891f50aea16341f9891f09a212e4483494d96ba0e2c557491f8dc2457477a8fcd0d064bf21d7d49901060444ab99457075e134425c81a4875f315c2c982a70dc215fc2b884a108f60ebca048c730ae2318c5ac92cb19b10ebe26d81c7898206920d1c39507262a820b1ccbb07c9050e04181c705420444a2b8661123e1984041814306be18f40e382a10236042c088957328ae0ccc4a68163091e12640318f2927b62c5c55c83af1441058e18d89070346058a4a6c35f01060a84088957328ae3234262816328aa020458e833103b6030a48fc2830d2a163463e4907863607ac44481a482c754943f0414386b2071c19986610932123c041811b021655cc0b182a10222515c62f8ca1034a241c041805502860f94257861c920f020c0888ca12ae6515c0d284c10542042c0d28caf09624f6c8fa89068c6b247ca22894d0c69247e48f9445166629ea650c8890615317e64695251216253a0e3c1c700aa596c04194570cc215fc247814307ca18742578425082125f6330897d11ad225e9d194f7160d071e24c889706b21984331863d0c96071c341864b01060444882915f1f9a336c29d8cc7197d071e04195730222042c15081c704ee164c1538c5f09c24dec8828ab925962bda62fc083022203e420a910522be3f3417d853b18724ec465f93b50e7e182c3808edf27d2413a0e3c2a72876323426e81db09b632bc63c8ca1038d225e331848f0106046c085957302c60d7c150827728ae225c18582a712aa235c62f851715921c749e38448912f020c1af811105ae192c20a9105112e30e47e64897a2be3f349da853b2762182c65f8f53112e3b7a677cfaf25ca43aa671d10f21fa3b5c2198fb096b32d641c68baa99b70beca804887910e3eba66ccb57071a2ea2668d507272133362d894f90c0d32d6a198cb497472d6c96d8ba2961f044414143bb877629d41cb8b0e8d533c0c35443bb87260eea661d41b1f613306899911f20a236a47aa493d927a4b948934cbf9872088a65ec2c3061532ee8f0861c997331fc2254cb5a25644748268da91ea12f9e0ed8be68d1f1a3c1414caf8892580c2eb94089287191c4a14b698c7a0cc41ac8b6925dd32a617c8caa99471adc2c84ca185a652e43f04c9f8a4a284a64ac03725452c7645b9311250247841f948e382622c722e8c5d10ac5238647088e3083610747a742cf86860b3a49dc58708150b3e1a78a1a826704cc098893b059d324e2c3841091b73ee469b8e868b0f161c46d4c918b0e162c46b489d8af62272646c203252d321e17282fb1f2d318e8938c6322952d9e1a18b6682874fbc65f85db02853206474835e98fb19d41384c798a264fca462c5b5118930e601c8c3898ef311c09b4c739e923ec4888910b0fee4f5c9ee4c6f8d3e4d32478c39d11e1319e1a783371469318e20c8ef498bf090ca7f4c5d8b52237462bc243107131561bb8c51a7f20b52627c6452621312e1a88cda988f147428a856c928b00cc4a24c39806200d473848d58486158c46a4c3780aa57b2614c1971425226646b84312c06226232fc65f27c91ac663f960f27c9153e35886170a9d224e0d888928cbf583c32f4c2389fe528a60ac2030382077c41c88f6981f075c0e048978362225a604c54f0899300e357893497ef47842794bf191ba172a544c52515112fae364875697d30beca194be783a607021dcc6db07711e9e17c87a68f2f05643cb472d85ca1cb20e4c1f103912f5e20e8bd68573003c15c484f806e213a582c6d3259d11f6019847c8cf319e4582486382b2218a4aac61512a913ce11584f297cb157c1f94bdf805a585a0e4c4e703911b36366934497bb1b2c9c14bd78af65a4a41bc39d106d1486a57852097a70be417d8f3e917f105445f4bcda1a2436a30cc619085922461ab93128e9322449ce401d8e920072499c93308592dbe21684c108251cae3958afc95bb0d3c56e472b96ee2dd454b8a3f16de07b43954bc7a8aa254a5cbc18923552ae655c8395072e29da5b6c343069e28825b3c34f143122064408a7683cb079410c832896a72ef42cd49058816103428e8013240117c636d821d0be22412570c34f15c12ae655c83931645172ea5785ca968746f42cd4b2992a207aa58ec13303d52c56a709510960b0b1c1c04ae598a64d848e64add866e28b255ec6db0cc92ace70f841d1c512a3e547941107262bd2547d411151d24be125892e952b0b141bf42cb85960e02483c90716e1)) (q (ReplayFast.packedGroup 6 0x37dc13989731a9a15ec39591c50fca1ecc91e836b10891cae29a8e41049a4032366c9730d4a33e44224591858a0b7c2c8872b082a178c65d90e12aae09cc0d7c5270796430c81f90b5006614d42bd91c50fca1fac3d98701247a4fa49e6836b00e206bc54986cd2a21164616280a7001e2f846ab85f71672244caab931304e6089c20f85909aaf2f8416280a7126e4c4c59c4ca185be0b146504be1858a0b7c5f04d399dde105c7704d1f8af615e482148b98812237216fc8b9058b180c16242dd85ba0bdc16f8f2485bb3d3416e908286570cac3784207840e568a67fc4cb0d290f3e09587ba81c303840f583cf01de008a67cd25907091b9646e9312858b029c24d953904e6150413d85fb0c0217d405395d10ade220c2aa82c50dca33e459e91f50306102c25786c099f3561c6ab46e590d21132162c5550bf64f4cae886010bea178c20a84d90982136c4348183089a1b045b78681010e0dac1628b390f0a4164a37857b238a45f413342c58dca0b14425d3db236518dea27859e8657032c05f821b895a493a04ec09d1095029e0538499043616bc2d385b10c6e029c36f800f0be620744898d3911ba0cac47882c309721a0249cc3e511ea004c0d2421b814e126410d8637014e1b7c4af881d28ea13fc35291db12721f6ca1049eb87be0f843a8c51d0ea11cae36f845d085a476c49b89391ab6161c00986188c6f029c27f821b21b1149e861846f1c4d086e2fd821b0932029a10dc6030436244c31b8527014e1344ac395390a8215bc2aa84b9099e1cac1dd88a68a4f342c293421b814e134430180a70dbe0a9c31b89eb054654e42a082730ade086c4af892d2b0a01c48f6421b8aaa4f4cae88d010d82561c25c84cf0d020dac1c1821b0dcb436c46886e5207918de26680a68b5b09f4aab40a78b5a029c31b8c058c7a2af245cc27b2aad18de45c8637142d283621f81ea917322e413e88b9014e35da45cc0a72aad18de05385ad0db622e405385ad001e1b6c33286370c7216ec60282a3141930165e680a717c3178caab8d7d197528a61a78a28941b0a9c515834f17c201c419b926d077a28325f0c33713392c561bc8cf88f6b1ed409f45c78db6003c1dc87e087bb108c2c391ee82bf057c1ee415ba1d643ec20b9106814f16b42b385650db6003c30185f50cae0ee415185c7073a1f040c8892302b6543c2c6858713d6078c0538ab3844a01022e3c6030b8e285c68085c7142e17ec30185e313d62c54139958721b640f48598ab30af6360c6c44b158b5a17d400785fb0cae0ee42e386030546285c36d883d13d6561c14182d927ca10b449049eb84f654e22e3c5ad0bf6180c2b385651a1e171c6808c671b0a362c3448d1e8bbb2f84602868917fd171e2d685f50bf6003c32b8bcd0aca159c68786030db60fcc2ec89eb0b8e2b7463985871a7a17722e3c4db0ace003c2b286db0cae0fcc2ec85c709c127ae2d685f50bf60a9c007865707722f342b285671a1e0a8c3019587162a136c67f90b319b227ac0388e24962b16b42fa85fb001e195c1dc8bcd0c06561c2b285671a1e171c58a90b28b8f003c36d8657085a161c69e85c68c87025432149ff883a360a1eec0f307b927ae4f594b313a1068e0d189fe956736e47608ea3005a35e2466cab31b7116b64668d6704fa16b46b38d778bc635dc7648d7d84e635f26c4cf33218216248634d838066348a6bed4eb21c2430c81f80331af315ec69143c184e60f026bbc27b1acd16b66b386030bf609ec2d64d69813e10422d6c4a108f6561c2d648cd919a20726b3c5272aad356e352942123b60f8a6abd46d115924268d989089aa746f41e24345868a4bd49694ccd8db233326a7c1e3014d3536703824d1fc5350e04f81ea9a7b1964183490d921a130caca4d39903a0e0c48944ed8ac613b269ac2e505fa3c8a5ebc6af0ac50b1670e90af216e3afc5eb903684db4f6c527406184da0e0416283850046076c0ee80609a67004c8374d2f85465182693c0cb017e172a1e0d0c3207e53ac5cd83c10f0e1f9c8e290e09a371f7c0684d15844e1512687c00f0996498a598d6a3142d29fe29b8a7f044524b61a7835113550ebe54983550eb1086e51f892d16622dd41d7821a9a1700fc9494b438a6a2d0c1e34d0586a22e3267fd5c9125a37ba5e6c27b061928f63448280921f2f3485f47598eb2243c1c58a3c99fb3e1c7ec824b1bf9317e00a8c5e99f31634340455d8ac21572203c023080e12aa67bc1f320e133d62268cf181e64c3a2aed47507be50a42ae832e998f177c07a829e99773b24650cdc7049a3a7263ec06d13cd31ce2fd860323e919261f9861d0c91317e00981a510b92ff646e832a978f09348154baba96e462a5cdc53521c12da679d90c321c607848394b5d91c60b525acc1a501c118961bb81a48c3f092c7f7450b8c4a142c30f4b3f883a18a250bc343069e0cdc50b4b339ff23ea258ec15b03212b6e42e930e955f4c3c00a950e9543180c8c74a7b8c0638924bec5550ad922a64548f9c8c6b238c169454fa6f647ba0ebc54f073a0d9c24c8143186e153c0f486bf073a0d9c041811f089a09f435a88b503ae09ec0ef81c10666123c1cd839d073e018c31a93db2a21241e0d88906928754741d686cf176d24c68759045220e11f476a491f95ea0e3459148d587120e545ae454f8106) (q (ReplayFast.packedGroup 6 0x1cac56740e9852e0d9c074806118f249240f3814304fa556ca9a429781d2018463c924903ce050c13e8357052e0a842f7429784fa09fc0a180e903ce018463c9249151209dc1548d5b06ae0c2c0bf85db09c21c7414b88e281d301840f3814304ee09f413f83691ab631e4924849107ce4c04074953487cf0d841b48c7924920aa40bf88c126720f9c66345ef848254d20f3c4290c2e01840a1827704fa09fc1998c79151211b49248121021e17bc1b384910bb60c2c270937b0e3a005447183e51ace296c0f345ef80c211b437081210542118c544861704fe0e741ab84a1294605843238441282a17bc1654699803234a41654617885211b4150806118f249240a1827704fa09fc2c983330c2e551c34c8c8d27b62d8a34cc4e115724dec57b8a9317ba522a30bcda328c20ccc6b386a907a117be60a8a70845b08b435145dba6ea253a077c0ef0d3115fe18c86a8859715fcab883f280c3018424c8061028609f416588870bb60a840308691001e16a42da85cd0dae13cc2f782410632185a2edc1430596018413e85db110f198ca9a45db84fe050c1658d5b00c2003c2d485b50b9a193c6c782a8859701842dc814304ee09f413f846d08c60a84090810f0596176c0dd95470c9a1a4423186d70d060ccc26e8d671b62110421d88d70f820e6c11993f50f7a184c20c82d716b1176e13b80610b72118c23682a10242043c165800f0b5216d42e6814304fa09fc19981bb115a36b441c8c57087a251a165c00f0dae16e411594610566127416584f30bb619cc22793c70016004c443831f047d0b2e11582b30b6a003c2f784cb24020b2c26184dd18bd362e72b8d778496408a6bac23d1d5d2a2e1c48a8a80c3133c0304d6ba8c254d2688c1fd259924f622680ef278d018613f814300c2356c2d485b904ee09f41998d1105ae35ac6ba93011aee0d9c24888330376039cb2a83e1284224f44564d7784ee09fc03081431aea09f4688800f18b935d613f827d04ee050c0308d111ab60aa46ba836709220c2c0dd8d8f2a6a157c9684d75855209fc13e8277028616d42d480611a22356c00788dd001e20e465e85189ad709fc13e827702860184688800f1ad60aa490e8c5d06cd35ae13b8cc72672206400785b50b52237413b8d77198d34461b4817f03763444460c3330e560f4446095349a23486c1548cc7267212449814613a7b60b7a030c4ff0c2606ec2d485b90b6a050c007827704fa09fc23682a100c20d841ce88dd1ace55c441c40618b72184c23680f908c606ec0a1827704fa09fc16b8061087600644778c6992e63442030c5b908da090c03082d7021e04840dd86830286003c13e827f0d2631746d8830b150a08cc9fa82631a522d6420c93b119492d666ba8c692aca35aa542c8e31045251e1e895470c9a362c5ac8da88c27184c2d485b5001e164c26784dd0d221a4c199836111e216f4a9f8947150a2a6a6f8c49b06d132ee1c98a96979f4f6c58f8cbb158919e69ed8a8e8c27184c030c143001e09dc13e827f073619e433a85ef00821a4c27980608c27133c5e7827d0616184c2dc833308da36b462b4bcf89fe003c2f782d7037616e40a1827d04fe130c348869309e60c2c23680f90242043c62e82d50c9a006c47193c704664fd45e78d6e9ab70e7c6ad414982920d826f7c24b201937060d782fb0d2d2836a048a0c9b5b4f6c0f34da988323f1a6cec53f12f90a5e14b95349b1f0a84597827d10720a64a9a43e785320a5c11c9287231e10941f34d8b99420bf47aa45538aa620e26c2d515240e4c04101959703d531761ce85b518b9360e0458bde979f023420c8bdf28662f3a6becb6107162ada6bbc22b0566315c41c82990551359ea1088ef035e231c34b801911be13fc236853b011603e43d34d5ba40e0aa21f3c39d18f20f9c9098cc708960c7c2c1940903d5355e0f5837b0c69354e26483309a9b0a2c29d913297ef2fdc9004d1191de1a5c0d788c7011614ec6884cf98fe6336e66382a89983217c154484d8eb201cc036884c96c7247c1ca838916c52e6e5cd951c99771714ab544a78842129a030c61d00c132867df8e4504964042643c24111e625542794be1815e04025cdd2e30bd12d6617c82fb1cfa3d5420c8f68965f10a4236414384fa050a594c18103ad2b3e9d88cc0828706040a14a87959e08b459749d5990e537a4dcc6af0d6e1aec31f486b8b0621aa099c13305a1221e2c1843f16511cae4438cdb1fa20bf478546cd814a0de4138467b883210748a9459d93aa0e2c4dc43c1857e239c357838085bf55f455442c59aa616720d7ce612ada44ca053c1af093a029a0d7c00f014e0cac0d780a70b621b64162968f26250b1616281af078233342d8868305be0a9c33d939b0d9a164439588ef003225ce0d888de8e570a9c16281af078233342d882df0d0619ec9cd86cd0b222cf421d88e1197606c44b946cd885e3b2429390e10876430c8698b9b0e8919ee26c81ae878306bc05383c10b622ce453793128b5b4dec8ca867a878306bc16f82c50bc616c41e041af835e0b142d6459186a20cdc543416382c6004c00a8b58835f06bc2c882c5014e555c13986cd09fe0b144b984e126f621120d7c2c50e56438416f8ec921b2178caab94eb04e613fc0d7472b858a0b7c2f183c18782555a2c8c2c50b22328420a85e32aae) (ReplayFast.packedGroup 6 0x3e434184c3124214c4114800b001a00940d2836b104e22745fc91a1117e34fc88f489d9dae468487e45318a2614c41f28013002a06941b5889d104e2fe43a288bf223e00b47254bf99cf20bf477f48bf8e8a4d8c82f4827a0d2209c8a9489da21e3b5c3a290fc8b0b3b5c88790ed1c6a43d420e83a8851723bc46f802f118e23bc44e947081cb0a9c07295c306ae08141508179051608142c2920711e654d2145c2a1054e01841454585821e20cc1598bf904963292145c1dd03be0a0c605830a81cb1ef41ce82a703760814030817909361244199828301ca0a2c15394151182118ca1088bf11590a2e1998179054e018410282a103761ef414180e5073a0c3c24e849b02ca07740e488e31b460c744448c9f0f2d072619986b10d5224841e8828b11c23a140a9947f28c2206c6c783e922590396a97839d040a15140e481eb01ca043c2c28b6e8393136424d820501f2077498084c1083e0724354889919c537c633d911e9b9b1a24a38452d858214b2415d271105607920e4c39d10ce238c31240e381c607226e0d3db163d189605086249b5b13c42b84da9a2be45647e6881b1ed5302e0f588e31815363e8a391431ec2206c7e14cafa82a03ac6578a0d089d23660ca90e911b2324a6b5c1e3026a03ba4ffc57b13fd359e0e680fe9ab74f6c4f34bd78d2a2f5c67f4d559dae443c20e8cb89a9b0c2c60582829a873bdc7b681b1220d348e829808b1dc533e620b8fc688c30e9c2bd8d2308c129fe697953488c329fc7dd428b9b620a2caba864d083a119c7dd8ca108c23d52677cf71083a39e265cd0ed2266422c828872d226123d67218e3b083636f2442c8f5110932d69ed89c2991b0ec41d9911497cb09042ad91e117c928ee1c68a3a8ac70fcc2b185d8919f5114585429b8536233a643c5cd157931a686c8e53049e3f3262bc4e126f629f262ac09f181123162d486931189161629285848bcf4f442f34c0b81423152366c58f0d99300e30181ba97bb031c6464bd38da24d4a11ac2eb0469261e00789868a5b0814296495d843225722c2c51d0b09179600785e48c23003c2d245c18b7e170439a45198586237419785190c212efe7d19433217d2d66066804095ef32e466348a990d6350c9e346418a3e1904a5b48a191522bc457b88a11e0d2bde17882ef1e1d22a64548bd31f520bf478249b98d4e26e2578c2f305da0bd47a642dd85ba41b2573c28705512b3e79c90dd1f461c2485f4a0794ca0e5c50344219032464c21040e7889651840734031806200bc01a8e8680633c2c0188e768287050c1b04a93801a29c65df851f1815296e27f8b2e93ab141437049738d7a113a4b0c1b11de90a2e6a6828b1f75253e9bd8410928f03bc22648f587360b32476c0d908fd0c465b88b7316ea0c445b545e7801e36542f348c1a82a23b2443c97311dd212e15f8c0307011f6e62f92008e3b3e644b046a3846635545f64699a1e243e41f48e388c2f158400c45ab9c1e07cc722444980124a4a223cb01143206cca1a8ae68597002c1144297805a00dc6e64023817e032c011414995e20e2c539414391ba0522078cb071602525c53940e78892111c079955080c309fc13e82770286018407381bb05961264246849b0c2e1a6407885ab0b6e105426882d7001e0d9c46e829728423f3498193b119f250a449a95830eb103c688280191a52141422f845107be1f6c1f080f105511a660308c7904fe039c2468277028606ec1658261260633e41ef4059873a0f7c4b087db28520f8428f80591aad185e07384991be117be18d831d1aae0d8c0f542cb81ce134403082cb01ce068c3df849b093209f4a4c83668bb72e4c1cb8a9c884b398412590288597039c24d8499052e09f41b482d719dd0a5e27f80e683cf3ec497290ec81cf039c33182970286079c073827d2a6a22cca10429781ce198c0f3814304fa54d414b827f028601840f383330596361442542cb81ce123c981829704fe09f40a1806103ce127419982a9267210941af82d70596212c26d84c52b924fdc631442586660d6418c89d507a10b2e6f392e51c790a5e88281e781ce198c214827f04fa09dc0a1806101ce079c14b82a102420ccc54482cb06b2176c2129485152247aca88442598f20064694848f0cc2196c47a8a710d310b2e3de81e708c601845448c7904fe09f413b814301ce0a5c1508425021e0484199863d059619842f78d67088230522f7c4e126f619e2165c63d073a0064330945b0596355c1984425884a15fe29f864e884b518407c801928c223bc6e08c68852f0a5c2364421a8c208fc2ad8057089d079e07386630852079a14bc42104ee11ac1548cc71166464a0f3c0e700c2050c13e827f066631e4544846d054204840f38359283a176c425954683cf11b409083330f7a0f442bf81e72a8e07040cb889683cf068caa340e784fa15c40a181e701ce0a5c074d421103254d2073c27f0286079c6ad829701d2039c16b8571082a018413b827d0dc20d9c0b2830b084a17bc1508205190e54d22f7c2a9050a33bc65a8f0b1d0e3ee40d8828b0ffd0a5e2b881e7028609f4a9a80e704fa556a073c57106c20e7407481e700c2050c13e827f06660a5c980836909b64874419849101ce0f84a1081a307a2551c6d186a887cf35aca10429781d210540f3827704fa0aa414284251f9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0415f831b063a117c15382830542043c09086bd03d6183c37084df098e1892282c07706cd057e150807706ce057c18084ff03f307e44ad415f80ee0d9c08c82a1001e0c2caad94990506010418d831d021e048435e81eb0c1e02844a9850502bd256e03b84a083f307e4a308f988e3b518438e48ff8876006237fc077054e2f3c350c1ff03ee2882291c6a10dfd118e77a8fcd0a4645720afc077054e118c0af84a091eb196458a83f291ab06c477148cb9b6e119c70c48b99172328a45fc17317ad0f3e2b88c47079e14fcaa28c770b9a20e244ecb071606166457e488b8652313c993488783ba53a4aed461d8c3a0f920a4c14907262a2a43dd54f1f7121c651288f490cf50244874863887a04ba422c33715d10d8e227812f814604bc1b1482ba9d622b2403d3db1645183e05083630b1a21c22c8c3e107be0024ad4453199762bf2291c4332295146e2bd80e8896b44d473183e922910f3e291851b0ad90ea647f921686ef2bbc8d341e7a9ae079a188cac9297d0a2e93c8b8a840b49e45c7412f896a1042072c5330e45021693c8a9a80f3238c1bb882280ef039403b8205010a01e406382b881cb021406382a7093a15c404286f1093a039404284c50922059415380f905160b5c1ab830126e2136c0ef930109ba275446c806104e604bc1e788bf113904be375812e85170394199849d09360214262849102ca0a9c07c827d09ba2f7413983610dc24dc426d898718b20c441d48bf328320a2c44b83cf11dd0ea607c8531112e51c44778bf9075114c600c86eb0c1d0c4637082172606232c22088072832328c188854311aa2482188c6eb119e3d2483f81c985d64442072c0e5054e21b2072c205010a1244153849b093a03940ac95a300c20724b04853109b6302c18841c989361274153808501ca137437082052b4601841508bdd10c60c3c0b2810f10ce065426d828329a650640e440e5810a1bc40428041040a0ae41538015010a1ef415080611a9a4dc2042c0e5022202120f3d4c112a50216153886d01ca021424e82052b4612448c8849b0666046413d82750b224c0c6d1942103ce068c93a867883cf330c0f3459184f60464a9a408581ca0444042457d9a7e44cc29991308307060c7ab456b87d23d72296c41710f5060e17e913481d314cc2d091bd2361021607280c5017a003c2be849d0936124415080e504f6046419980e927b62e3459a8ad3010a2e02074c2a70ae203a2042c6cf01090396072818303c6042c93b4183830603946e7856a830703942b582d7054e12740c1857100f2003c03b895b02ee03e408f82a10b22089c422882b0a5a47d47b591051dea222c8ac4845893a0b5c153857101ca05944438d8f09b232e44229104997315c467f48878ae259622c8c56b01ca0c322b5c183093a0394153811f0ae2121e48990d88307121c10280e5054209f4ad182a7093a15c40728205030649644799556890f0814091849d093612440728d5510ce0a8465c848702ca49dc6f882a708c60b5c2b8800f061a09cc112856b0876363c6838591110e2ce26f8c2a70ae237c47ca86eb167a42d2243d277054e15c4102886702ca54bc24394290b222ce44438df09973039410282a11aaa048c24e849b0922244c24382a708c610bc2b880f924ee341c65c8e2721863b248708f95005a46848694d078ae253aa243c2a70ae20814433816501f21054a978d071c4e430c87088f302f63fd429384869be30a9c2b8828b81f20a2a6c7c571167a33fa6aac0e524b1038e5bd8ad315362e1c0718b8e99ff430c87190df19fe3cea69cc249201933fe09687ba9973244c29388ac995f457c832915d213e1cb488240e58302039264fc4b11329150e2a18d3917f319ec20d911e923b29f4aa348c18dd6054c17d8e848ddb4c0c14f8cc729a11bae48e90fe879f32e444e83cf006620a437688c08b0b14e437543cf9972227420e88be851700642c240e5854e0a2cae180e506020b5c0b280f900c209cc65c83cf113a22fc41480330f1a1c0c20e88c1a7d200040d88f1e917f3ab477f872d1d7122768348efd1ee24594854802f26450f3e65c8f49222241fc6aa83ce8a634c0490388c0825f3d24876911120fe442c09787ba87530ea441480330f1a1c0c629800103623d921d4cf55225a1624899428b854e018407283330a62227413982a7093a15c424d828b117e2fe41d481a318af3b5c20e90ec8753315c00c428b854e12742b8816501f2105414581a317f243d487683a91c690a2e00c828b06d629f25fcd4710346443a44ec49d054e126c37087bd073a15c410282a100c205e424880f92606230402c9301085e10ec1398441100e1abc18e838114fa443c44e8cb9005a38d2298c7bd054e127410282a100c205e424d849101ca0ccc26c82730a6222fc0b98205054e126c24e8c0b073a15c410b80f9195e147428a852519fe08a43538009001a0094900879706d6327c4778ed717f20f4264fcc9f07a2363c20e9133225a43b42c48f549b1f443c7b882fd22c9327e463801911be51c40d89240981715c42319658917f0a9c2b880f9115a23bc00c88df051606c4413c38914e90c462b8846328420c42298c7bd073a0a9c2b880f911824c04231842f087614c4470947f005251ac69c91a11be1150e2a1867b1df914c698082a708c610ec21785710666) (ReplayFast.packedGroup 6 0xe2c5a58d4927da08aca3a8b5490cb184c92586cb01fe07b457d88650ef22a8e40594828cef184c925816501fe209cac2838b0d9e2d2c039808311f606c45e68db88c2703fc158c38b056212645ab42b18daa03fc0f692af0fb21dfc43240ff85622ab407f89b500ee34fc50142b181fe26d403b8a031a0e25340b784cf155103fe07c80ff056a03fc683894d0b620ac455688b5151a22c427f83330c250ac61518a6b01b20d4423f8071152d03fe0fd8d07129a0ac42d894f90546333453580d9151a492c3678351075a1de43be87470e1a498c3388673152e0a940388aa304b203fc10f80a90ced2a360078a4685630ac4225c351069e2ab424e8a02856352ac5468d07129a1954a038aa30ef61fd43be8799056229ac22584c307de4b6c5534d4980e607dc36994b510c934fe1a793db15e71264554482795e6209c5464af387160e4c5794d359a0e133c4a64d07872e538a49ec93d27ed32c65bb839528650cbe6a78ca3065d14ee29d8d071c0514ee82f8cb10a763e2c8258d3f208634d47ef82a701f2342c7548f1b0362093481d806120c2107429a8d492cad34fe29d8f8b054e412c1f4905f197e415a658c53b1f163c6c69f903b0602418c8188d4d0ec60bac401860d208614ec7c5905f1972415c825853907d232c44274d4d8f16417c29d8f8b1972415c82583e910a934fe69a824d1fbd34d682f82a70a763e2c69a82270c9d34d629d8f8b20be4a4c0048d4c8a77417469f8d351fbe093c81d853b20bd3536150930e9a7f047c7014d359a0e092c7014d07823e417229dc2a720c6030c70182a123160c3c18c90311a0e3e2c29d87370eba214478d4d078aae48040048541252650749354d018ae249cc0534cc185ee1eea29dc53b0056088c17d904288cf428c6608fed08ce3e6c1249075180642aa664c0531b25330666090ab0546332470d81bb08ce3e6c12790749993330485582a30542494c2b8927f0105330666090aa998718f4b2e4cc1a61e016c2ab82411982300c8514cc18c125914851446788ce09ec75e4c77878a1bf43c3446798ee119c70d92df21550206029807f80fe01dc0404cbb807a46d2233ccbb08ce330265dc2731975330613e90ac889311249874cbba06a009c84190a304fa42b484785350dfa1e1c1e290ab0a82180c65d4cbf8a8225f23cfc5550f3d32ee1f4856d0aaa426263bc30704fa31dc70d8cbf2156423c1f48cba997f420c13d8f2f215a3af423381b1211e14d4503808b04e640d265dd099197315042aa8d9898ef42ac636c0c3261931666548857a346000a085c10b10ad1bf6045874f0dfa1f9c9e480b907225872627c57b0af2418a60ac037006639f2607c46d21b1302eb1e8654979f34d4a678f3e8c0f1b643034b319bb2370c72b85891ca92c6614483ac8fe309d43f84b1583be303a550c273198107960f28245014d19de1418c7f22da2a820c9c1dd032619da589d3cd26c25872587ce191c1a1a2470d45ef8bde04ca583c5170a2631b257ec0370a720a02577c0c315d700f4acc4acb8856261a519d6330ca92326306812b119121961a783ac8e0b115c8ed45e182a255ba21cc1f500de1b3c1a995c52721104e06d91c108721c121e6d5a92401030e15380c32c1a123c2b840c3854e311c06183cd0ae2195c0dd83f500ee515cab9811b0216047c15087a308264b7c01e95ed1fee28cc4328051081e17844a5c2d5060d178631084992d0d104e15087a3054e15c40dd8c4700ee515c061841304e217841c1830d093221de450892087072b741c182ce8bc30a9c623811f0222030c1e681370ae20ea432581bb2b0e236ca4082f5187232fc39e87ef276a142c305915b0d12440a209c2a7188e030c1e68137161d0f3615385710cba195c03b94570186042c08f83cd089a536435f84c319250f361e682a70ae2195c0dd8c4700ee515c08882a10f46178420988350cea09c4ab9828325be00f45199285060d104e08f811100ee0f341538c4728ae030c20791f503760e7456e8d00879b0a9c0dd8077023e09f41e6839d061a252a1e6c2a72a8a15c432b88388187030c1e685b9023e044421684c708250f361538c4700ee515c061811f02222dbc061811100c609f415082a7037615c4450830d0cba195c1fa9545182a14fc327859310ee51d415385711596126403b8b67054e544c5b686d525964d1458983cd16312b2e24c86fe90ef126443b441380ee0a9c20942678af6099a545cb311225104ea2b8c470825281e0198cc92531252e50b8d00928b30e44a2474980ee075a061c07703ae2a2c08f810b089a0a9c7fb85710b7a4ce43d180630e9206440a581db061a136406188a1093201dc153894b15724f6c1a78a0723c627ea4a5d27916da252a564d31725cd1d2608f810b089a0a9c7fb830d023e042c22682a70ae23fdc99c80630932136426d8748951701dc040807703ae047c085844d09b60144153857109b212647fb933900c64fc418687498e9221de03b9513142e4f6c5628b2310ee2baa512d517056127560ff81f7149d1a36364868c93971554b21498789fe3c9a4adc11927590bae175943892a72b2c1de89ca916f003400a807e90bb16c403040f7809e03da35ec49909360d9a312c321048114162ff806089bf217445b41f989be057c28283010542117c03b81f889bf0464282815f0616)) (q (ReplayFast.packedGroup 6 0x2d6017842b1ce902ce18085ed04fa2ca400380b305ae02d4721908d0856107c10a812b1dc644841da808d287e1a8c024804b061e403c88c84210ac102d6051800721da107c21583010bda09f459480070166105405a8eb3210a02342bc9627017102d618085ed04fa2ca4051800701660b5c2be8689128d02ce20a846721e244d4722842b00522dbc772400784f617b413e80a3016a2ef48b2841f1dfe09f4051857d082a2ca40038e4f011a2012003c5ed0602119c0958215006e1054003910127aa313a003c03707620b5c04680070f1a0f22003c7170e0604fc003806501652ef613d911103623bfa05ac42b082a17b48d8878d0e2e00dc18082d7016a1f1c8d68eb70bda10548d8878d0e2e0b5c01b8147000a1c0c94c40b5882a17b48d887890fde1e3438b87830eba09f4051830105ae02d43978cfb221d1cbe84081b11d7502d616b83010bda2ca4051841f082a46c43c387e70f121fbc05a872f0f963ac2397c5ed01460c040d8907e816b46c43c487ef0f1a1c5c3c1875d006e0854095860d10a20bac67d87bb0cee053c76b81ed0e060ec405a8bbd1c6902d60c480b527d2314c044934f1a3a1cba5dec0ab00ca001a5b7d3d504e641524a3c7c5119200a4721872d04e63802484c06d14850dde09683768d47183495444d3805e39d2051ccb904f6028a0efc6890b3e04d65de850a814715045948301014606ec33189092ba24f4c2b7813509a6117436f86a309761b040ef8680826b1504180866324e604d42508f9906cd04d60bc82170a8206ec180827d1652028c331890927a61424ae8813518061a8c419939716de08944a34e75805200dc6de4909899a198c26c8e752a82069c199835727b6242273ac4cd014606ec33182a71cea0d5c9b889b3153e2a0473cc1fb0c5e0b7a73ac3010a8206ec33182a7094249cc26d8f9915022a7c5008a9b1cd24d92738d3c305511cc63988813290524ce299853921dd077e139837e814709f40ef80a3180610b20efcc0303ba150413e81df0a3e1494499844d0ba655720efc54103be09f421684b103ba085c604942710fa13c4499851d0add35d60f88b2a989f09cc83147cb8d1214cc3e549079cd6143c0744893836200bc095860d06da488c0a3423d8256054c11e889320aa241c7724893989e00dc29a83c90f061e343c387b30e2e1f9c0a385a103620e446ba8ef0847b41ac780915706da224c3a9823c99f714e4095860d19f516162c282209cd357344d945ed84fa39942f68f7098ab105463984af18a915ae2b58dd89ccb17b46018d351ed917b660a82d70bda1a247328e711cd239ae2998623251e20a2734c27b182a17b41808e6b0e5a09cc7344e719eaa300c7a84e65982a0c04306860b1e5530ce3d9875d0c1a30ca5a9c53316a6188a0ecc3b303b117b67a38c031e910c7e27b95ec824f0c7c47940fb803206bc17e88de808f022c29a83b10af606b40d4802722de0b1440a8bdf0d8a1e0c07d87b304ca17142f687f9039e049c0239618905f1fbc4174e598a6e58125fccbf9082e44cc5fc84171c5e3d5472c860b225939663fb873d0fde20bc8764e47825618348df4e2f97f2106c20b8e2f1f7538ee5fc8417083638be13d8ee09c370bf4095860d22f12fe670d8eef0b262fe242bcca905f2215a710c5f708d9386e88f90fd1eca09ec7e3915519521cf43f78c1122a1380eaf591a68c4b003c31246bb8a6a5a6a26fc6bb09bd355e35a8d56875716e41d542b18d6e0ac254ac41f1a7d066e0cd8a948537015c14d4c8d8186020a425c3b5191914661e0884a843b087428c4943a46e250a557caaf2315283620f8a0c858b14d41624d578c2a355a6efc2f724cd368e1e88b671b1f12744894c558822315420549b980ee0d7a475c9b90b9a1282298c2cf2b0a23ac56e43ab84fa21741d584dd061a14c21d5c5b116e61b4c6c78a9703e20eac3bd87f50669363e26b89109aab1b3c36a8b8c9a7334e47dd4d4d9f9a14f48934d3f8876261a60acc151b46355260acda31e1e34fc6ef8f591b1e3dd429a8d4d1e423dcc2a0827b0ada39f42aa8f6307d230547a64df18a82193a6d1cd3f1bbe35341278f3f03763dca265c42b0569119626584649b1f09f469f8ddf1e1e093c6a680611e7d2b9620d8ae49aab09cc7874d4f8136003c01d85e716ae12b44574d4d9ee6180c7b74d3f9a7e3dca60acc1518ef107463b4d3f9a0e3dba69ac5fb00c1341e3018ccd8ae2328e06188788ad3107c8c945538a7e532c2b4855318f12d5ea7893c1009e01444574b558a3e003c46e938d0d560b4a5a5c4b909411bb69818cc72b5e1bb257dd30f014d2b361b68e0a954f328c9934a8d9b4a1a246cf49d186664f6a402c0331009253601b8147245e471a46ac19707361f5401d929690cb0804007929724ca032c256482780ee0da233bc5390c45196615380608c8323547ab45ef8cb217ba312c19f24890b0e16186408c271abc35384f30c490ac6353831d110905be07f838b02de28e4158849d24950ac61a8816f147201dc4e882b1146652aa308c5bf02d90b7e367835127cd0ac6683894d104e05bc51c85b10562492c03b89d105462b341a880d908fe01c45a542b186ba2a34308416f8c26059407f816f05620d9a0b7c8270c260d64925816f1a6a0b7a309c6130cee0a9c0b2958529562194309924b01fe) (ReplayFast.packedGroup 6 0xd249398ffa80d71834014812b083a20a473587bb129a1e0c3c486870eba1fbc42882eb277e02dc1d8806b290658649794089808a005c059800704fa17b416b90ef015a213c88783e9011102b605490ef220e0ec469689330c1a04ac10a81a7035a037c05686eb029e2a5434190f707d202e20a7c029298a2a5427090f7221a128c02586e9234d037e1d8860d005204ac8d887bb0f061e240b3875d0fde0bac9df83b50c45011613e804504f63b62044ccb921ed011616b85ed0166183406f8007002e022465c81a7008a198c2a08533005204ac10a814f24e615c42a38929054e057a022cc211d9e3b441f4804482bf00fc13c80d1010e026c68f884b0e65053e06f85411b31037e0448533016617b400b8b2905ae0ccc06f9229220a02d605a8a951c75037e00c90ed016f00a402295ef1a49011630680290b0a2154a9886870d0a01143c14089811215ec12d92290a6602cc30685ed002e04ac10a827d06020b5c1d887c7109e2534388871507d21cd44018547277e192c9638bf921ea2a5465740898a6602cc2f680170256001c16b8333016e213c4a683e9082e02246908cd71a3a331468c40b79d9e09e482040898a661834014812b042a0ec43e287c72552253434386850e221c4c38a85950eba144440182eb0c664efc1fd86530a9220243b3876b2459005e2f680b3165209f416b833302be005c71c8be3126638b405b825b011209e46dd4089806e0ec4306812b083a39ac41487bb129a1a1c34287830f1207b40d4875d0fde214417593bf029e4d3c317876f0ee21db43b481cf0fc60c5c0448577046902de59480171c5a057c71c85ed006e0b5c059860d076209f44998be3025608541998dff0af602dc8d887bb129a1e0c3c4878703da1ecc3ae87350fde1f9c42882eb0c464efc0a7837106de1a1c13381b72c32471413280df0b8248e2133c6330e4a1c843b487dd0a920c5a05bc15f002e2ca4716841d016d005e00b815e83c314d429641ab8b1238fa0afc00701662ca413e85ed1cc638dc721815f1c1206ac3e387110e261eb43c491b104f221c463f84a3234e396a0afc27d1652398c2f680071c8614e40598bff1c6e0b5c1b6889305d637243b1875d007e1c543fe87c7277e069c3258e1b1c9a026c068815f1ca906ae0d882791b9102e601b8584811f10744a640178bda02cc0958b2906020b5c1a581e11cba005c6e5802f0362051c38987891052391200bcb29180e17b4059812b05ae0ccc05c82bd0eca1edc9d7828102560af43af874f0ec61c542bd8cb704ce05140a381ab011e07b400b40b981662ca405c428184f2382a0f0c0b30bda0b5c2998689030a09ec059872d165209cc6da4185805e06c446440b984f22b32059cb29060202e45ed827d161e3834059828108ce001c2f682d71c1e1a8c13c8dfb0a36105c70986c31c220a9c05e91ff0ae241bc27840b981720a041808c03210e0fa465c9090817302e42f6802901660c04233907704f606140d88eb2817317b4180846701660a0416b83330172078465c8ce7005214cc1e387830f1e41e402583d307ae1724286854b2a621614343868507f507862f6830108ce00a40598533078e1e0c3d680b927ba1e3c16b86890b0a14340f083d72125078665c828081730c0423385ed005202cc29983c70f121fbc05c8c1106020a04601909c817302e40d3830108ce17b401480b30a660f1c3c487ef0f061eb400382d720fa04b423c954909461a0c27084ff20f502e62f6802901660c0423382d70666078418084670bda02cc29982d7192a0014014827b08ce14cc1e3878d0e063ac420e80b883c314cc3ff83c70f1a1c5c8d68689168e161431684810a1e1ee44048903168502ce13e830105ae17b42338281165238648468cb9120207840148539078e1e3438b80b285030c0413e90a90602119c1e4868906ea001c594827d0bda0b5c70b8cf3211600a437a864b03f20a0475c841d120d0a0684584670d1214cc01f82792066146c71d809b01a2069c14090a48deb422c5a3850b07d2200c84a878b152a38ec8d846c3807e383c01b84670d1214cc13c8dfb0a36105c708809b01a2069c1408e148d471a246db88cb120d061634485331d6606145898273205d0f26180907e86eb0c0484f41e184f61cba022c84f03c207b43ae82eb031221440958215006e0ec41e483750e62011404786e287932a8c3b743b58d8606249cf8b0d0dea2084b0c8045039d02ce8d690a681473be49ea9066800f105459480b30146001c1da827b1b950ed613e8b291cc638e42f6830108ce00bc9ea82731c15001e2f683010146119c0598007082a09f4014910922c209ec77c93d504e6419a05bc27b1b75028e05980a3165209f42f6830105ae02dc854910f1cbe04ac01481470e221d74175836d04e641a205bc0a316520c0405b8e171c6a1cb41398e06816f17b40148533016e02cc051830105ae422c464868921d902de00383010bda02dc059841523621e3438b87c704fa42841da85ed016e10548d887870fce1e243f782d70f950ed62f680b7016610548d8878d0e2e1f1c003830120f502de051800722bd02d68d887890fde1e0c3ae812b0c1a214417593bf0f7619dc36181ed016e3214b1b40b38bda028c003827b12c24412003c0a3165217b400380b501660ed40d890ec876b001c051842b1dc1))) (q (q (ReplayFast.packedGroup 6 0x7be0038b07045107b617091ce83d30c2c0038306839f001c97741a98122003c32b865d15420c1c1dc8a84830f174c99c8cf482d73d040b58f48830b14d420b874d101905ae0c28dd30352061c0b595dd199221620d4c1851ba606a47a482730a8200f40c388b710fe3d1c42f93b68373126c23541ad8f0620a20d4c1851ba63d247838f1118da0924798418580c606a478381ad07d23d0c7a48f47197206e405381848373180c6f841ad82d63d2c29a81ad1cde107440a87870fce1e343818783231200b40dc8f450af202345e48c530d7631241fe8a070b8603f4362818b036a4ba439341b982d63d2c29a81ad1cde107440a87870fce1e3438187830f6606a4783802d037209cc78c8265238a4fa4b0e80d90b8a1b143aa828e83733d1c0b58f4b0a6a06b4737841d102a1e1c3f387830f1e1ecc0d48f070762316c1088f49049a3cc4732827325263c64004857b04ca47149e4961d139608bc2e2866b0d8a3d0c39a918d0c62205a0d6c1a904f63c1a0d4cf49049e3cc46018f46830f01dc7a081a91e0e00e415081871ba63d24127896f1e62462c18c8c1511563c9432581f283533d247a082a70186374c0c2816b1e963d0429a80f904f609cc7378f19083a360a0c3c11f1e8d06161f48f49197e3d0a0c1c0910bf20f3a0b5cf490a7e17ec030827d1e623c1c32782491e21059e03b815f069e01dc0af81f7054e29e436982a12a3a29a48f9877a82bf289c1cb89fa828f19a40c581f10efa1ddc394879910025aa40db92ff09521a34921812d10dd050e0f781b90e4a1c9c38d870b1ace05aa06fc28302320aa2059c54f05050266100835e81230264059875b013202442828d7e817317fc52d40b384fa0246059809104c61ab435a869505660e6c1ce839f04f609cc60f8c1b187e310c60c868906da2a1a059c09907360e7c05993e504e6367c65280b91a520bec6d240b9846632ac39d8d290fce35bc5468c48816f1a2497e40b3813208cc6cf841d19ba369469486890a3631d204cc233056608ac35a86bf03d21ab41ce80990166037c13e8273016e180c9dc8e711f060fd407c80770d2a155405c8147028633546698ce1029f1a246334147873a34346b083e91455050e20e85350566012401983b107360e7404593e9111e2f7c37d812507d21ecc16a8d17279633b205cc03317b22ffc2ee85352af102de05980b7056608ac1cf80b90552029c646849d016e02e4159822b0166037c1cf82a9014e22dc96f839b073a4f4c4a540df81be02cc644839d073e050c50b80770552180c64d414381660c32083c2a70106029a059c0df020e322c08380df016e0e6c1ce839f0cc60d9c03b82a90c0617ec46d828327ca10b40594107873a050a04cc0df016e0e7404c81070287001c3318360820f0acc60e824d17864ee461740df843e02dc119839b0d7e07a41ce839f028622840a380c32772037c2fd828327ca47d4216918f28663fa445b8c51060a2c244e08ae9020e2b0a0a3c21f12d6050e0a18b2918062fb20a1c24b056504ae3c5882881bf0e7c06182a88173030c90340b7815209ec13140b5989a2b6a059cb1502dd02b62ab8baa811f1b4c4c4408982d2377a002c273000a001c8778183226a342c771808f01124a4c012800d00124b7c8298d23015a224c84640ada0a6084c87781831c8629c48078049225e028e1db812d287d0016003866306d205fc0b280a306c20c6c60193c5252600240068a710a820ac465c808f0112009468592df042e15c443f95d1258e4f4c30086b90bde2d5462a968b015a14e48d8878d0e2e0504001800505fa201476c40ad896a068c88940a38cc6001c94980090a82085c42495d10285023e6018f6c8113001c6858c031a85011674f9004802f572403880731345001e02280070112023c13e827b0c81001e044808f000e09f4051827b002e012c1d98089011e17b401480b30256085413e82d7287e09cc69140a399724462044c089008a17b400b802901660b5c29c80a3015a01cc72340ad85ae17b405980170052011404480a3025602b43b1871500e60512056c045011209f40038541011e0b5c2f680b3002e00a405183e90a7204ac1758391028e1c5440193bf0c9615bc2aa8c03227d028e29c8d44811f001c04785e30375023e044804501660b5c051857b1866023a051c2d70bda02cc00b80890a66011434480070c1a00a405186771c8e1ff40b2875d10a20c3c3318366814709cc16b85ed01660114044853304f6028c753400784f602cc04480450bda001c594827d05ae15f405691311dfa06c40958c95129a224ca3896590cf6331483440ad808a0224344827d0afa02cc59485ed05ae0ccc0c286890c1a3b8405c87c511de02d477a40a38d120612047c7e52bc10226044827d22ca022413e827b226a17b40228f01036202cc0958b2905ae32e425a8c0329020f0a044c27b011209cc02285ed002e02cc13e82d70146300c2be8eff152a00a409581b1011e085482a911b06da15ec045923d0766012c0c340a384fa520402282730bda005c01480b31df206c4051408984e609f413d80450bda02cc16b823c80d715043cf4045808a44440228c032211011616b85ed0166005c022827d1266022403590ed19720b5c2f680b3002e011413e8933011201ac87390ed0a821834014812b0cc609cc820857b0116) (ReplayFast.packedGroup 6 0x1c2c15c89e90f022b6215cc3372b82254a109cba72b822cea0f9c333040202c4007803d04e609ec0e092970332363c113849d167a0b941978a6f07de0bac0f987c90efe0d445ad833913d107ce1a88ba2831b063419980452592561449b8abc831b0aa4058c0b10222047c061818d09b607cc1098c630b0643a4a1d42138222030c03b82a7066656142988c7905424c4435c41f383e6136c0c680b10222047c10180770666084caf68c370122014442d81912b11084e0f980b1023e030c80f41f389b602c4088811f0186080c03b80f9034e014caf69659059e0b5c94b846303e60a449f241f39a9a3bd483284691f990636058811f018601dc26e82a118ce1a8c882827d2c9d048e344915e8163080c06380770162565c09184dd18ce136c03b8add0d1a16642f487f923ce01dc3d584ff24d902c6063820300ee1b04150868504fa136c05882cf08921a1c0c682290a26145487485ec831b0a841018009240236145f389190a3a161a058c6850d820a9c6f88203018e1a1411284db04e609f436082a128c2137407c81a7031a1afc77e82b90086397c83491451ee2009c109808b076602c437d86e3025a458a0c6c203018e565c09184db031a11644c3418d89b61a1432580c7054209cc13e86c128c201dc26e82a7034e15f40c6947111de231c0d788df08fa07cc391912c831b54ec35a834f2a3e283c522818d14851a1636189130c7a0a8426e86c1018e080c19984db1b0a043c3eb868504060a9c2f694b703b6065ca87809d0a5a2a241414685818e137415084db04060a9c28e8c790d0a0a0a361d55b0d811a1e3c986868a77022c046853a8d83136c19982a70406003c06386c10d86137435c82a7066633a435f8dea8d870ccc2a086b91226323c112926517e11b0626e80c70666555c13e8df70d721afe03b82a7189656142cc835119951ae65f381908d6b0d3c52446ad8c4214b2351c333203e4eac634468d80ee0a9c1a7833714611a1e717946a8d0b09d461481c08cf700d4acf82228cd707ecad2431f807606f41ba4267801e110c02a826684670c7c119464983f60b7a308c5c3263d16863fa8b04871f0e3c5cb43738a6e088c39d87e70b3e18442d0418983120dca31fc9bf15fe501c58146339652436413e901e808b2ca4022827d0c8201142a1c11f017108d63198ec8846734e486140458c7e09ec0229658828b3a6420e90208147077464f94090a4a3022022c4150c7e00f408f92c9197608ccacc804f008a145427f8987281208d2022c63f1976013c02192c902ca047c01e95990466150c1d8841504f608a416b827319de13fc4c380371c42113ca058575008a08440518efb1dfa3ba409685350a9a051438887350c163bfa051c03707621074887916320d206c4096808b287d011674e8037083a01147f290250426022c05145438c7e09ec01e9659023e4b2465d959902ca05dc0be80430a8608a416b8273201a445c7708f5521da414410883b3005e06c4045912d025a1ed22a1d659082a14542a186458b0e261a31fc63f1a7218fc59490c28c7f2ca431f8641a03e436231fcb29063e044420a803b259218d61198fe902ee07742bb95048c673a241248e9c863f18cc18f8e89083a3f4a319d0e1083a3b2218fc2491d3a1074813409181220c7a093c091024d07e604881f882eb02440ba463181222d72311c09111f1187604889588c1b02446a7446581221192304c09116ad154e04885528217024408545f3812218722f7c0910bdd0f3e04883ce80f3024403c45f1812223d22f6c0911321177604888d88b9302446d645638122158a2e3c091115117060488be48b77024468d459581221f6a2c3c09114190f7604883dc82c702440b14585812224e22bbc091115d038604880e08a9f024469e454b81221922296c0910c69148e0488c5e8a230244649450d8122238a282c091192113de048858689e3024449d44ef812217c2254c09113d90436048810c8903024431f44798122242a0bdc09102f511de04888a287c702441f143fd8122235a1fdc09111e50fce04888a48213024408443e7812221021ebc09108ed0f26048883c878f024441c43c3812220d21dac09110650e7e0488822873b02443f0439b81221f7a1bac0910fa90dc604886c086df024435c436d812213da1a5c09109dd0d2604883f283d702440f54317a526002457d409d81220274138430b83ea4d02182c1f726cd0c06a3095512c050bae1a88bac85cb56144488b3c85c306bc6e68018857b0af423382fd1e590af617182e518290ace305860d1d6e426c20c908885635a2c5f38083116e20ec4a5409989a209f42fe85f30bfe0a8c2fd827f054e0acc041968b05620f9c0488da31e5231a4a9a8319013217ba158c09104fe5a2c15982a7010609f42fe85f30bfe17ec2d9800f121616eca9a8d2f09e61134b238c63002e0ac2159c49d012208042d885b304fe4dc42d390e90bfe5a2c94b816504fa17f42f985fb04ee003c0d382b305ae242c2dd88f70c8a2a148938f6b220a31644e342b3a8321aa448993db123e4412158c27d0bfe17ec2d885b32a6a44146f38e3d1a5e44f4658428f812217d42e342818a46564a133c0910402227a131c6092b9508f621d89ea846b38842274233812201dc0be87d4845f4f944b9421585fa1074344890683e738b40d5c1ab1ba9)) (q (ReplayFast.packedGroup 6 0x58a079c6cf11f503c62678b2e815b11b42b4846a808f03cc22084550bbe046406187f30bae154415395431806046408781211f061adc02380df01e2099c2ad80ad064620dc04e4267818601dc13382d705920e0c4bd807715ba1b0c0b742c9915a23f47d0898d0e720dca133c2cf115a25a447e8fa1219e234c01c898d05f60dca023c0772a26300c15381190aa23e0c06182a101e6550c023845513aa0c3446086a081e31054793843d180604642a882a71f06030caa180f081e70a9c150831081e321c4742824f1d890176215805d09323c9a02ec27f04f6180c2a2955300ba17dc3218457095a196c59483fd04ce0ccc218842b0db6003c837844f01e612741af82c923ba158c18c84c50d5211a400c80f0859303cc0ee8b2909c2032c0118d6b06320b24234954684cf12b4199827b04ea17dc13f8603054610c4215805d0db60a9c00785e30d0622d43398a6f04ce13fc1ee89872aa615142278bd701e608fc18c86a907a251c40d788df0d2e57d446344ad895a029c24e92c888f3113c8c98cf088632f3416b842b00ba09fc36d864b054e003c2f1835d06b2001c0eb86030932196c4c38e210a8a190c1fe847903d225548378421086222fc23a84ab096e04942ba81a72aa6551caba8135182a06bc64a8ca0826b1a2409a95e0858f0b1c0f444e784822abc49144e5854608fa256c6030c0a0a8c1f24469912e29f446f86971362069c0118035044604948d243e58cca22c431e8964847b110c2bb413199f23eea089c39f03d1017621584991e4e110c153811300ba15dc9e84113885612647938443091e08f498182a702261b6c23485f307ca147c05383330c060a9c24c8e21093a1b6c007827504f604c46ca83f7095a07a41af95470662076c1bf8678895b12642f78359028a4a14b434131804602fc06584ad026215da256c1e91aa60d7a23ac00f0a12264a239c5f7069111a6357863b0be5118e027844e889306940f5402b805654b21ffc1a506e90fe600d82c904e10fde283820a87bf0484087850c87b312142a543d78c7a0f5a1e9c4f324010e8e7e790db049e39521a2c9c3068a2b121d0c44107bd0bae0078508808f480c21e96088087010c02342e5912e5a7c0d142b186322592133c1810c11044e0d48113001e0ac401d84ad2a0a126c1338f2685630154a784279801e14ba0f9c423074506a604a80970c450636302834880d70dc42b74043831a31840358d4b0086139c6a091a70f5a1ff46088d12831b06341d082e503e60ac40d4809b152a41bc13c8bcb07d2319213cc2e523fe010c273827907d22fec5fa83c3234e380c3d78bd10dce1504175927317a909e61728a9500d6010c2738d631ab2469c3d687fd182234620d4c3a1031a0ac402184e704f206a46358d6d1c0609ec64c41a987a606a213cc06b18f635cc035804309ce365c8d387b70f621d043ce87f707fe32b413c8cde85630b9401d81130c6a18220f9c2e509fe13a427281f3022618242488b8083e70b9427f806b008613941e995ef03e6356454a8b710562105c6cb41f380860f4caf78c7110aa1e0c3c781f317e90f4e016803717950e8e08986090c1a126c21f8f26831b06346138c0d031a01ac6208037008606a461682e509ce2a546158c3b186a469caf787af1c060fa43738c13178a0bac06195dd182d06a60d4879b28f10e86172818d00d6010c20a842b083e31046138c2d035246243c191b118190b9669d804300d6361c1728c9d1af600e42398e5905f63482172c18d04f630c20c6c18d008601ac6c38d7b1a7600cc1d0418d80861a6c27484e505ca14cc1d18033083a579c8e3818d0f061e3c6b6841f09fe2a545ce8d590ec2123c24882eb16762e9c4168a4e8747010c6a084730f6e1c5c6308ce51a250e8620e95e685d713ac274947a85cb01ac6a5806b05ca358c0218539031a2a546b942e58066010c29c806b1b420b941f48c010186365c23987910f12471c20a84ff2c810b960358033008657bc6cb42b1abde35b20c6c4191a560fe2035c27d00d609fc0c680b918610636035818d017234820c6c06b00860634afc87370f5a11cc05c8d7a831b02e464e406b84fa0a9c030818d056210a40358c9c831b09f4153806103190ac603b8c8d023e36020c6c2a7031a0f3c653418d854e0f3c6c0811f1a120a9c1e7824f17f501ae681824f17dd010e0c68cb31b56010c0c68cb31b1a01ac6d341ad979245fc35d40439b4e063465995e31aca0ac40218c0707d23542021cd65031a32cc27584e9007a030c03f8d512bba010c667854d07b21e3c0d642b1831a32cc1588c0705d61e3c3c18d5105ca3114109c03304250bae01e84eb09d20f4c021807e85cb0634af242b1831a32ccaf184eb09d2012c1e9878f0f06009c6a882138a6a2b020f9c4eb09d2012c1f483d28353105c1fb418d9aa234c460a8d9b19521cdc3d68474828b07a418683590c61041e05880830402041c1b68d9326e1041e0ee80b10106080445b818d06660c7c083854125be00f443f888303524f4c1584107831a02c408382a90c0607cc46d8249028a40220f9c18d01623234100831e820f02c419981f3020e0aa20f9c1f306660ae20f9c3332b820c344508844831b0634199804503e6084c32582b9861a244a109c18d066601140f989710936018c058833707420e8c10984fd0fa6) (q (ReplayFast.packedGroup 6 0x105464b8c62897f3f348af8f6b28c6449a243c27d048e060405b81651f46437440d90d6848f4b2413e81d7191a091c1868486848f020c15092c904fa075c64685930c66014c123823f2ab61b5c36e88a10dfe44140588166875f0ebc88243b9854e21e21a5c93f1fa90b7e6379518854b0e2c93c428196360aa212bc3ef2b41035eae995d4811f035c527808f04ae29549a8802084af023c52a825705020e3451c82691422035c4ea8a4f041a1bcc5284281811e295406b8a4f04ae0e541c68a1b14724f6c0cb837f057e2b7212bc0d724f2293a06bc0d70932561206bc49904ad01a603480d72721095e12b89a3041a29445198a5284af0834528825709a200840f88a250542284212bc08f14aa0e341cb8a3917ba0082047c20d14a2095cac284dd0042023c3bc880b03e2294c14082af149e1234526426d89ba05ba12bc257116a19d426e816f24f212645274257841a294443a859309ba16d442e88c50042562c32783c303e2199c33a8a3902de4c6c308951904b6292c2e28cc7142108361068a4f04ae294cac2959084af083412b826d0666301456e425784ae083624c820c84af293c2fa82a50cae095a152ca4f0daa0a9c4d18a530a5656c212bc5650ace21d41a583b914aa4cf451c420dab0a083415389a303f6294c595877d0e1a005c2a887811421083615389a303f6294c595877d0e1a1de440587470dbe28fc00b82a504ae292c11585d3097e008416f820d0c4e18b4516834923ba29347cc867314720aac5648a548aa31df438687790e8e0a9c4d18a3f002e0a9412b8a4b0456115c57b41a9822206a4a82451383660e4c54f450da4f60a0a284c5c70a0f31fc141438184de0e0227ccc391d0600bc78444f3a7b62e3a264c63d0b95129ea30855b0899122615395f2890b2ca44b842338bfe08ca231c05508c511a6583926a88071554a2d43718a8257fa040c03d01010c8e253844c85eb093c10f833312ee38e417a8e391c5a00e471896450c964ed43058e328613087c4bd861f1c390b6627f82d885e317a490f8be0821b01dc035800f0d261a44086846918ba1a44349810d00d601dc00788c51039043615383712a8503c60c88a1680d7133c078807709ba003c2da85a9021a01ac2c988eb2a2654fc1e385bd2ad503c603580f104fa2b3a078c0f1021b1a44931406b8d261a44177810d0a7e01aa086d0d90b7216c44c384ff165e04342208310821b0f1c214846d00ee0bbc25084890986121429396c110d60432177c00f118a1a44aa283c285b3011c710421985e20bbc60a40c19e520c240d9405b8b46155c02d82450a121264325832309e64c3c15082a31b2213e416c821902c202dc0ed8c8d277a00d4286841516b2141c264846b0182100a286c46d21ba33dc7d1450980b64c3c15185708a0f51b45df44f98aae3f2216cc55700b6091419185a305b213ce02d930f09d70a8c6f8429780720a5a01ac037006a3792274c3c300d5139e36786c9177512de15189bc895b18b43244497878615ba234c9131986285a225c72b1fa23c2c7e78faf147a3f2a218c30d03d2143418d82d488270be417d8c1487bb1b7c38243c999020da21dec2d70ddd0d061a8834081a7034c3354383800e4a4a1b9ca230b32289a1a0c33713990cee73b8f51083a3db2164c0c30a8200f41a042adac36471205bcf331e7202dc79e8f3b017717e421483ce816f3cec79c80b71cda046430184ca816f107479c8f31055a0cec6e88f3b01860b249648c47055202dc05d817702fa161c8c940b79e72357405b8f3686773ce41b98f3706760fa454a8f3486771074156833a86e710741568f31016f15e47828c15114202da156cf39055a374479d811f007a150430183418c9e52fc45b8aa0855b00cc79c8f3b0a82180c2b685551e6a0fa4156433b9e0a3ccc450943285330a6494042c98c063ce2156c27d04f609cc79e8f311cda3c5c29a8c76851f0ccc1478c8d014d0a3e1478333055a155c2b7854106190ab6489828f8bea180400783330aca159c15683b905920a8c19d84e70bea003c1dc860107922c74147433b86660a8ca5b8a168593159419984dd054e17ec30085f50ace0ab4007834905920cec11583b90106180c1518d2f1246162c186821f04f610b48fa953b114e005c12a874b0932479c14484f919b10cee69386b885930ccc15380830aca0a8c12080a6855b0a9c041860106661abc31e82a312ca029a133c00f0b4a054600785fb148d01be0a881f500de104a07fc5b10c0d008607f826700422a9431682a70c9226d207fc2671556112c0108aa50c5a240c409877f0896195409482ad13690086133802106a60b24501402184ce0084ac88aa88043099c54b84951406008415384391369008624a8267152e2aac501835300422a0c32381610c9615c40398d49045651d449a81d701fe38d2010c2670676280c03b89b500421254554433b84ce18bc54b834106762aac48188130efe04a219dc2670d9e099c153945f13690ab603b8a0284cf099c50189830675099e19d8373155601dc4da826715060cdc1564267955a0cec0ac8383068629d4146826687070dcc555833b00ee0ab44da4373952e0a9c4da833b054629ac03883bc868f173c1e1433b95e62ab2188c11f0a4d0b2624b8aad092a0cec1a38aa9150629d432388e704cf03fc93c416384d2) (ReplayFast.packedGroup 6 0x12e20a804b11a215547638d3f05b23b14035853f0576160424b404b882a012c20e805b00d614fc1d9946d22d615542d48583067e13bc053840300be07921d9c06b0bf20aec2a98a89184a1604297405b882a561c85e8d3f11f9012e20a8e1f004e431c1e790c52b0e42f429986031a7e42ec16c84ff130e0ecc025846d0242311c2b890c10b0e0f0c02d84af20de3fc463f80870422153481c857b175e02da1e7c4150bf60f3a1ffce1f04fa4864861853f0bf6193a1fcc8b706ea3fa40d2404382d6229c875910712f238c48228ed5008624c2111c02b04450fce9d885aa87e33e1459943d78a7e16d21dec373011d0e6e5988e508643004c005807e85bb3b1408c890e84db3b1c0d890b284bf0cdc5a0420d8a6e259a0dac00706d100d601a8f0882bb097c908410b8542042a070c0e10546462c0da92730a82556c07085fb0bea1b6415181b523164c3c0ae801501ba13741ce820d14de0cb2106c32106d20d240bf86730a4506d607082a32316003c1eb4143a61e16e4009887c81c3038430185f5054e003c1a395d104ea17ec26e81b5261a0ccc13d82eb01521b6434180dd098629bc26c8d9523de044c3cb84cf028639242b491fa82870a9c0108d5b02de083400b8143208a38e4716851b1c6d044e0898360836b038405384dd054e3fa445b8083007605f406e84c307fd05460f4843105820e6c22440e189b20544ae885fb14de1b6434a84c301c20a9c0538fe9116e020c208931318e64a1416e81e915d2270473c81b281c30a9c98684d90bea003c25495d10bf6180c261898501c2229c0da83bd18e609b20dac603054e4c3407088a70bf6261453784d90bea003c25484dd036a078c226890d18e605ba0dac4cf266d03862fd898509860a9c0da84dd01c2140c10540e18bf617d400784a9098626140da84dd1972100c2aa82a7261a17ec020800f06d20d9c0f482c101c2510414141b582fe12442aa84dd036a4ef21ded4091ad20ed2193c3f90f2d0bae28f85250a2e0fcc9e941b5802a161208dc6690d9207dc0c583970b165b0c9a5811b0369091646288bc813319843704061a7b62b4a02bc0610bf609141758247013217fc151946100ae4414028827d0b62068c24c85a285d7026412382450b6217fc13e82eb2a8e0c9ca4c86bc85d7091c02b83f1048b01842ff85b30b62196469a827704fa0264122808309c24dec1939104848b1964986805682170f1c26e86d702e622d4261867509b20ad42478ccd07ea0bac99c9647094e155c6f8829105064f446ca8245077a0c341ce927f02162d9c16795d31c91129e99c8ccd094e12ca175c2eb034112ce25991f502de24ac85944b3999a0fd413d8d950fe20ef40f18191061a21a4515863e894f229c0b791f5121e09ec6f943c7894e550caa28639078d129e00788c4890f21c447081530dd60bf41e8807119690bae9818af6858709a466340e7a4e6462c36d82c305d61f0202bc5ff0bf616cc02b85fd01ce001c1ab85b1013205fc15183af0b5a0c9caa3896509660fea1d7c49b09c10c9e3df8a7f00a1015e073800706ae0a8c02b953481cf17f404c85b101ce09f4a9a8561220a01440d140e781ce12741b040e784fa54d42e985a70b5e003c47885b301ce34bc257893c853307749624057847e015c25342638d0e3b120c6c46d1c4206320a7ce1707d2425209dc2690781046e09d919b15c9042e02d826281830e5c54f40918012004c11c85ca80a3024402894210106091c8ae8f6b220a449c0b28ef50362138c8ac409184f60244a10409f96525082048cb2919921902028c09f082a12fca1080c10e9201448ae85c721b2046c03b80810122076c0c888bd22be053c882409f818250843a4809f00a204442e390d9023601dc0858299010200f404884c915ba327c8fa4299818250840889659097d042e03b945728410146a108749013e126402840c1848e508204fd4212c060444336829880a350841239421022201442e3811b21b201dc24684cd075e121c8fa850116962654278840d0182042c193809e890f01dcac243af899a01dca109659011e1d241aa90d88533508412380510b8e4364320807728ae0a64b0182a12622147430c89272b0901462e3807721b2508404084cf2bda01442688487075d171e86c85c700ee20722e3c077294516e6a30818683a307449d545b598d2193ca9c45a98aaa49ea188c31121b116960868a6e8b4722ac18641ef800e07bc0048a9289ef15ec5a142dd89ee0b72212c4251fa9162e97387c3239514be29783c28aeb09ec395456fa8d20e5c9b640f181e2244a2b6c1b3072a2afc0d94569925e21ea233c27306190b8e141809900c107260e4907f05fa119a0e4c2e30391159e00c869705da149a2b2c67d1129049e0ed812683b308440ec4559869e35220c9c1db032513de10c8bce80f3077403c412f89ee04ba27cc94509f10e0633e838089cf1b4c27343a18ab20e82015c0390055158e08f95988ab7003c5eb436383ba0d8a2a8c1990bb9027e04f861c832706540c9454386662a2a295c4f710c507460ac888a80f3074403c448792262074194c2bf06510d2e1a590e2848f150c123818104fa0c341238181001e14ac2d385af0aa2244c24345519946321a295c24700ee14ac13b82a909221bb2295c24710da091c13e80771fd209fc1549339097e))))) (q (q (q (ReplayFast.packedGroup 6 0x244c062804b0666016c00f84590dae22ec26c84bf1e4e23a4075866f02420a842969666818b01dc025801f142d012e9ed804a810f102c20685150595012e26c804b00ee116426e801f054e023c5858ba5004204a41c9877d0e52021a025c4dd00b6007c22c811f00ee1054078804b021a209c45d8a8f018a3c9cb08804708822fe4a3840c5803e209c36b89b9082a116479380eb054e5b0431e805b003e003c3758117018a02f42f788b31aa50436025805f80b60b72025c4c301e2105426e805b003e116408f807718fe2fcc02589b9104e0f2436b88bb0c7a565454785110876002cb0882e725260062025c41517e6007c22c811f00ee0a9c025921123de10ec28e85150a52584423285268097012c20a840d0016102c28a805b003e047c15089050452017c4b4404b803e116408f807708765844025852681e302dc26e805b003e116441388bb151e05aa058c05b02322382043cb0b011e008409e96a909862e8202dc0b10a7e09dc02b801f00ee0a9c1fa8c470c9e016c078854303b6074c0f1852d248a021a02dc2a70162367402d811f00ae433c1508593003e116413e86ff1f420bec469405b81620a9c29f864f04ee007c08f80f9023209f402b958119fa18a41ff808b00b60eac1c381a7034502c608e801f04fa015c08f80772aae25dcafd810d12262d9c058863d0ace59740b3410d803e09f402b811f2aae57ec4bb82a10242043c13b8527021a0b940d1889705b6188208ec01f04fa0484087827700ae047c03b8a17054225dcaab811d2bf60904293851f02660b9208ec0570219013650b88a10a4e0f42017d3db1749007e02684d9003e015c08c8007050604745378243005e116408f8077054e5b04afe812b092e551c0b78675292622d41b3412b809a090c153811d003e015c08c8121021e001c08f8db1001e0b5c17585710b92192c1ac86750c6204ac742815305664ed2095c01f02320134090800f04860bac08782a70b9219d42b883590c62192c26c82a1023e001c6d8802f05ae01dc047844902de01cc1f98de2823b0464026801f00ae107c00384c30a0d007e186827d023a1164026801f09b20a9c2b88683023e15f408c8f27085e15c441585710a4e3b248708a950e8a434a08ec459009a007c03b84d91e4e0a9c2b8830d005e544c5708c4b103a09ec29884fb0fa61fd419a84970876528a00fc01f0099046ea8b85e8809b0a84026802f00ee04741a7811b142a4d444fc411b82360134017807708b2544c379411d809a046c368802f00ee1164a8991e909f9046e02693db009a0a9c01783330d1a0c1c15f8a9124f1013615084590236013403b8a61005e544c1a7871915c5046e026802f00ee1164a89811b17360d3c502839705bd046e026802f00ee1164a89859902360d3c08e84550e320a8456b411d809a00bc2cc811b009a116422f411b88b201dc502808f25ce11543bd85a114ad013622c802f00ee544c153802f08b22ad45dc807714ba0d3ca34877710021dd43b5877d0e521de438d80f902362ed45c5804d00e617845d98305168a1bdc1ac91b7023a2d7a026c45900ee0a9c52e8b8b00e60d3c08f85711c4e015c0fc402f8406031c5f3943b0332013401784150256015c0038509092d04ae058802f009a031c01394ea81cb149ca3888df11de05a4095402f89b600ba06fcc67071a28a205dc2d71c4e397c6e38e4b000e10cc6f4402f805e2f7422c84dd19b202c49ed404d818e2f9c5ee804c805f031c5f38bdd009a02ec0638bdd05420b5c07c80b1216a001c01793e519c502ee0638be717ba047c02b827d009a25da043c53f2c4901361538c47023e031c5598203054250ec04e81931f06550c06f402f800e0b8a013c0571b9d007e1ef82450486192c1e186750176116426c8f27085e137415082a7188e0fd40078121021e046434182d7023e0c342a08df11f0608940f4897d0a8e18c45f88087003e1124013816b010a0a2c27185e9009a00bc20e90af049a3fea026ce2d168e38e2013c027009a04ac6de8dcb168e36ba026ce431cc62d1c6ee4027805e009c026901701ca2f1c87240e58a161ff4401878f0f160f541109118809b10740d5824d1b1100be74a802f1d9a0934750402f8a161ff4401878f0f160f5401782211db5007e00f816f0096013412681c30356239474d80e51ccd06ae20e900b1e261624808404d809a04ac25a8e431cb637740d88afc809b36f46e58dbf1b5e37146d983b1077e142c026812d04224aea095c41d0356391200fc69911a6007c285824d100638dc716812b1b75138e3fd877f25f10f7e12183fd06b207a41ef9284897f011c336402f805e375c0138e72805f00a40178dbe88bf117c34e44b394922804a4b8a42895317c40f4445f8b86171456f4245801e091222cc45908be261a253c0771455125e5fc946a889301dc153808f15a22dcc2e2869c8247048c88244078506004c8bb44039caa263c71843cf8632427a1d9cdd91e16092c78a433faa7a394a16cd64b21650aee7e88e57049e43720f2c2d9057644a402b90bf03ca3ee412490090afe449a16cc2bb225217ec89342bba2563d440f28fb90fee1cf43f79125182243aa0f2c27b04fa3b7489490eb1ea244ac2c49124830708ec160840680d71074563405f967e37aa02dc05f00b645aa02fc06b0bf60cfa02dc4150305) (ReplayFast.packedGroup 6 0xa0a064ce712aad031e24d895e81830d444f040bd81824cb454f40b5895e1382059c429130d02c602b824704fa17fc2fd8c68814312345c2404d8d120832017c2491bf10006153801f000202840178571009a09cc13e8df11f061e142aa81bb003e07940319515032202c41f4946d049a404a058c01f01f2129cac380e2809b007c0f2800100c60284153802f188e15c41509515260201dc07c80b1075202f4a9c95fb016a4c3c8c582090026031c059824f16ce3a1c46d828d009a09c47c640c780c625b4a3640bd854e06ec01740b380ee02f405985c500c102f6153953e8167547c0b640b180ae0f5a017c0b1003e00bc6a681e50002018c05080771dea3f34b2c953318d257eca10881528661e3416b8741220a0d7c0f683ce8163007c017800100c6015c634402f814209cc13e80f9003e07948328ef5005e4572050c00100c6007c150827b01425184a9a82a10142518413d801f0002018c15385710cc654e2050c27b0142007c13f8faf04ea032405e80c70002018c15380b10ae2311c0f28fc1005a0264059906f116a1efa058c01f04f63f34050c0c90002018c00f82a7043e0a8408a827f014257ec058941f18d24574224812717f20424258815c8163007c00082a7014257ec13f81150542093c06480630ae202d4058866328d902c61538c470ae2007c224866310cd0286125824f043e018ca9a81bb1fe5000600f81e501420004061801f00ee0444a2b81d7054202c413e96588163044420a80c3003e318c320805324020c049ef40018142030c00f807701f20444a2b81d7054202c432093111a9a57ec9d5851d1ed60144b2b878d0e0600045b383432ce250cc138889a8003595c3c68703003e03e4763826d000102c603b945703ae0444061801f01f209f40408c37007a09cc3c280510162038e763804d207902c603b84a70992257a050c01f0142379c72b80b105f638c2058c0b1003e038c8f680a12762379a071c01f0162370c0508de70a7a03e413b8e051c62022c3d38dd8816309fc00f80a11bce395472b8e31080614f417d803923921cf43f795491ca1028613d801f1cae14e407c8dc304e609f401984031c0a39548f69362813307947e78faf1fa221ec4124085a5ca01ae7d78fcf1f1a3f4402fc68909ed016e3959432809b00cc6af404ba8c21902023d53b115900be045806a803f01dc153845900b6046402680470666012c2de8f27087a007c37589d502da00ba00fc04b009a11640718f27087a123c1d080470cc6007c199811900b6028445683d102a60bf4058404b81c6011c331804b054e116404c804d05420484087811900b6007c2f7805f01ca076c04282e70d62125c0e083ba810b017c07281db0242007c087804b054e116402380990bde0464139837f287629f202fc121003e043c02582a708b2011c04c85ef01c6198c199804d0232016c08f80f900be021488790ed1dae09cc0358f27115a23fc29d40e58242007c087804b054e116402380990bde038c32d807706be01340f58331025e57ecb60408581c6011c331801f0666013422c8f0d119d017e3318c57221d011e071801f00ee011c50b8121021e1f5c1508085097e599c3e0805f06f60e72042c11900b601dc026801f008e0b3c04280e3023e19741314085803e01dc0238b67009a116479382cf16da038c08c804b00b6047c153843b010a19740d7947111be0bdc1de80e524f1021602684591e4e10f4071801f00ee011c50b863d025e017e22c8077003e011c50b8121021e038c3e087d7009a0a8408c804b2cce46bca1d84e0808f038c026804b08b203ac32e8657008e0d24078805f095e13845ee808481e3013422c80eb1e4e10bc02380e30cae19741508121021e046402d811f00ee0a9c07c89d5011e00bc45680731c5236e470f80332342388c09781eb02963b2c38c8ad681d7013422c811f00ee03ac0478573115903ae150804b08b201dc153805f152a0c44a9f806109e617142cc94c881c7007c03b89132c8a209c02682a10232016c08f94eb0892389c039808e809b046402d801f01f2013407180eb104e591476490c321c201ac046841f21a503ae247804c81c7123c489408580960a9cb2283f5188e011c34083c2809b130403b845909b61154025801f009a300c0d080e3010a2db493c801f009608640b340858096007c08f80b7219e234c17e8166809b0484087845900ee03ac02681eb029611540bd84db2a26128432584150542012c02d801f023e038c04281af28e203ec55c8a690de6077a075c05b0afa136c22a84150232012c00f8459023e01dc07c82730b22038c47781af28e2006446f88c70d12134c9b140e3834603ac0b540a180b6047c0d79471003203ec34480f0809b136c22a82a10232016c00f811f01420134afd83e1002a0694444871d1372555a026c04d0143016c05082e6809b076c150811900b6038c958845900ee1284007805b0a8a173408c811f0082076c22a801f054e22240cf94d7021a0a741be83fd065a0132086c05b05cd038e08c845900ee047c020841f09b612841508121021e007c28e80e30cb60d7c0f3831907021652071c51d0542048402d811f097e555c2b28594810b00645b38205010a0f44259823101c503c6025801f08b20a9c59191eb164d03ae0d1961116ce5112062c5552c020682025c01f0096)) (q (ReplayFast.packedGroup 6 0x4382035c831093a089c4188307007a05f4153837515d622dc13d8273010201ac4aa9263017e174400186050bee153c23a40bf85ae0a9c45b883102fa00c405880630d4e1adc49b839f252e4dec1d7841508a6059467f80bd854e0d042f586d5187a027e1a8825e812702f45c6406b844e20c416b82a7054609ec139817d010200f4018800f01624c4c1e0832f0dca01ac1fc84db106205940588045020e33fa035c00f016222e4202804280b702c422991da809700ec24440439e4e000a018c2a726b5001600088788007016c01880050086000c7858275021100c600280430006079410f81a90e564f3a002c1e50162178c02d80050062012c086810e800b09d4151805b03ca02c4002806b1eda4584075870880d7079402d872b04ea0014655873b0fce2f042f186bb00d604540b589bb0e1234bc453406b8546016c04f82bb229e362c309809b084e41bc1b7400580b61cac0f28bc1000a027c05882a70bc63f447e78faf1bce01ac34480e12b35001602d80b10f0a178c16b80bf23f626ec002827501263f447c686890af6166c3f487ef2a923f2a049c00504ea016c05f89bb016247ec16b81e50bc600e40498d8b0af6013205fc2a300b6027c2ab955b0481000e058800504f6032c05f80cf034e079415385e30e560444655873f0e761c543f3811722c230540de81bf0d76453c837811907ce05940014119813e0aec6c584df06dd045e0f2800504f61cac0888cab0e7e1c5406781a7054e046408b816b2be21c240b280730c1238c208cc1e50162001413d872b022232ac39f8715019e069c1538f6d2be21c240b280730c12395208bc1e5000a09ec3958111178204562f180c2822302c4002827b03ca1e145e081a7089500160f280b1014600140258fd11f9e3ebc10a8f0a821f3f3c7d78fd10d1218da086c0050162079402588da8213010c05882a71f1a042420a85e710f504260588fcf03ca00dc2f18d78813f016c7e69105013e0bec8af409f816245740f2809f20ca178c02d8fcd007215ec091820c81e30d5ca51409f80b63f3413a804b03c9016e13d80048097028c0218005054602c40258c692a6a45747b59461083a027ca1982f92209012e078804b00b503c602d8043000a0a8c05880a301d61074a31856b28c20eca075d46f28c247ea02dc043000a0a8c0588e572902016c8a094611aed012e002805b0096010c00280b1014610748fe91fb082a0a8c2dc86132c8e0dba025c043000a02c4051804b01d610741d140eb97d20b62025c2a30086029ca3080050162028ca36946f29e6258a021c043000a0794051804b01d64ec478540eb81624ec47e78fd1042a3eba021c2a70086020c0b28ca32ba23fa4002803103ca02c405184151a6e10748fe94810822456c251833b05fe0dda073d2e503c9012e002872a80872ca402180050546012c02840438162028c9fd8005014602c40f280332aaa0f143c687411f9a43649849104800b02c4021800522b9010e05181e5083a00cc2f180ea800b0a9c058854101d20a8c0028317014e340407885b90aae51848c5930f01ce0afc009917712ba050c8fa849d0086005c1cd40f1814e34048c586db2ccd001605885e3014600140f2841d07060094075c2731af23c748338215208903a615186010bea1e8c96f8541039e00f41538307191a04340be84e912aa0dd2051cef901463a1c0758ef3103639da061d1c9009a1cf4287882e81473bd40f280a300ae001c1c180051cee002c0068ef9018609cc76a8eab0e5a1a242bd8eb501d20b44166841523ea14944a740c39df239dc0788ef9018607940518e770a82073c6e1800100ae1e1400380eb0212574c94f8ef28213028c77c8057000a0d6c1398ed51d561a242bd87cd16a5028e05185570212043c98841099b863be40848ef2821f13ac051c0a31df104362a088831919028e7638e771d32150410b810d1b8600f45778ed50146030e3058ef281473b9c06182f703ca14e41238c8d02fa3bdc1ba86890cee1ff440181d90f1615e48d88eed082a028a086c24d1d8d04267638e7705ee079429c80eb0e464a7c32583712d1903ae73b810901d6192c0b2810d1b8605a40da8ec6821303ac08483551d8d0426594810881d703ac086c165191a3bd2075c0eb02133be47438dc303ca39dc039870881d73bd407580071df2198c73b81b301e30bf476a40eb9b863b1c0b48e76819302bc98a40c7891a2e0a03dc0c129a900464af849b12be2ce406381d5066601dc0608571050a03ac2ef80f1019208ec14894a700ee01ec07c846d0022256c14140f181d6177c4af8b39018e07541998077018209ec1398e7104fa03c411394a7050a01ec11d84ab047208940ea8401154e49640c140f192be01dc0608571124a11b4b2c40eb9a0a257c59c81590666031c9278077018211ac07c8273078203ac15280f081f315c463440c7818e33240408247108d031e59c895f00ee03041999313086a1adc07c80c7021203d4056844c821315c4235901e81f322dc01e82871ce103061a880c7171a03e4153806301824abc3e9870b0f020a8c56a40f9818e2ce44af81590666493c07c892509b20d445c680bd172903e64af8b3902b20ccc92780eb018e355415380c1015e4964489895f1672548c07888e7057e4bea078c35116a103ae1a88a9e81cb34bca3a40e38162) (q (ReplayFast.packedGroup 6 0x290c0368075066613745c780ab2d790236000801716d62fac5bb407580f6000c0588001011a192c36780c1015e031c05f845d08ae01d44d089d713b207dc5958603019212da03ac0010d9e000c22b845d0c96030403a9391002e1b3c32580c103f62cac00180b10c060a8c2458a410192283a03ac64b018207ec59587790e36115c06d8a4100da4c2c3018074817f00044ee8a43091602ae06c80aa815f023432580c10d9e02fc03d8003000204349899327021208ac15581fb16561dd4904876b02222a6c0578b7b258602aa057c1fb0006174c2298b71015e19ac0e5856f171e1b643558349169a199c1c58188821f4704087411188ba115c075410f80062a6c5bd8be108a62dc2086c08d0c96030403d800128262cac3be870d01fa2774521806d0f0202aa07ec4ff000503263be87a926aa0fbc5fc90e0814703240368a40811b01ec000808d13c212644ee408d80f607ec05180c701fa290c26e834f00da2e3cb5e86c9011903f605180c70006115c26b849901c3030407040a383f602fc03d800301fa04340608b8d153e117422b80a301c217dc38586ab0ef62d441c583a4821b02fc36d8665020f180c00140fd893a041a05fc07b000218f405f810901fa041e0838b8c82132774083c031040d03f6367863d0182189c0fd93e6818f056406340eb8936010a05fc0bf0005038600089e1172a49845f58b7e817f18f432384ff094101ee9ed807b00060ccc0608603198501ee05f807b02b24f6c19980c78096493a03dc07b017e1b6c31e93db06660a3c33240bf80021b5403b935100f602fc4c18a00817f4f6c001805d00021b5403b9351018e02fc1a1927f14e60afc3df9278818f0ccc07086f0817f0cdc540407780ee278a055c2a315a501860fd80c1075a1df48f3849b00c22dfcac78b7a80c307ec06083ad0eea48243bc880b0eae0a8c06093db00c22e344c08b8081472a7c5ba80c916fd01de0fd807714921ad4036848b011b0eb40e6933480ef127403b407b81824f6a03bc1fb01820eb43bc871b09e6126c524806d2616028203ac0b107ba12345bc4067800201d40338b8b13be07f403b8b93014646ec3ec877f0fa61c2c270927927b60ce41ca8333169e2c0c04681cb253a041405480630de22f9c59b828d00f5023603b806700ea028c5c98b7313be2e2c5c481fd011a19a4363962f26e60a045be40a380ce2e2c03b84db0bb649e2046c0671716277c0fe8077172611b48dd84db0fb2063c54e407780ce136403b8085803e11b203bc4d916e6137454e8067171601dc4ef80af03ca028c13f827b04ea1cac5e0808480ef01dc52286d524f24f6c12e838b06662cdc5818b4f0b4a4932033c06709322e4424d8a4500f6031c0fb8b2b23521de2044c1f12d86162c1cb841b269501d625c828b098613142ed40678002277a032c0b12b660c8a02ac8b10709012604480651c6a00a47d8820f00aa02a402490b500ae443c876841d00660ec4882810f00ea019c41493b101fa1e0c3c6878723121c0c3f380ab21fa02349b78bc91906312437185c3021204e2055c057083e0a0c052829118fe41bc30984b90319022603280292a8d01d602a8049216a015c88790ed006601d404490fd289a1e82044c0651c6a015402490b500ae443c876841d0a6a01d487e808d17922f7c217861680eb019402490b500ae443c02a90ed083a4414087841f006e275a032c049165242d202aced700aa44140b590ed152a02fc075911080ab43b413d8fb1009242d402b910f17f205aca31911080930124014c16b222200a4885404982d63ec41798049276243b2024c04921da441420e8bf91dae09ec7d881f312e901268879105085202c4882810f056900de67580188053012408780291c6a43b48828055165242d401b8415083a443c05882b4806f012487691b10f1200dc096860b08e1012629c90ec805301540328049005243b4031812d083a1064882910f21fa015c85a81070111019601490ed021e05940b490b500ae0154887841d002d00a68768029025a0edc20a91b10f060444024805500ea0194b0c810c80eb42d402b910f000e10548d887830f5a4f743c487ef021e01d423e810c80eb04f46b884cd0c5a25044e14049825a43b408890b5000e46c43c187ad27ba11ec3c686f90e2e00a403183b70f7605040e481ef2006084402486e3015601d488280190b220154046843b21f902ae0558054822305a4660410f803e4412086c273208d02e600080b882134dfc8bd41079a7e0062075c0550e123ec205fc1f30031015613d8ed6809720c4100804b032e0db46c992968097038402a8415006202c402180bf0096561a05fc0eb0062015420a80430ba60ee415388b7106202fc3028603073a49c40838d93197608ca083c8310ba6015420a820108c60db4248855081d7015420a82a701c202c46648ec52b0e3fa483780530c0a0a8c1e9405580aa038605f83b91225015626d80e1106202fc018800f26e2248402a85d5007a228202ac83126e206640bb80310086174c1dc820100aa118c14c85092ba201aa070c0bf006209ec43b40bf817e20c4100808101620a9c1518cc911aa4c4414193710a3a284a05fc2a7106222dc10088d5061a089c070888d077202fa070c06b061902fe9e982d503d101ae13d806b077202c448980b71d9242d487190c3042a) (ReplayFast.packedGroup 6 0x1d4199820101a6020a077c201009a070c94b80750666126c2b8804901a62d8a059c1b30166009c2b8965081a74a5cac8856c810701d40268333093608045b1849d252e139c054808301a608044328620810704b41ca808280eb136c026849b010a570c00381a702ca01247e68f6b10ae0792026c49d000604bc065849b09b6010c0de820100ea075c1da80ef024a0d5c07a83fb00b6001c16b8333034e059421f82750c06066c01395530056178caba9547074e03e42bd81310cf6013460a412fa6e2065424d802700ea001c5f3968b04024a5c26d80430ba60d5c14182a322ee30a41178887031a149430283d881f34f6c66c407589b601d205fc603017e060400c407582f201d424d804301f215dc221800281f306045f3968b26e2126c0218333040203e428a851728121ab4b038603005204ba07cd68b26e2126c02180f92812581c30180f90936010c9b894092d16581c1b0817717ce0ccc100812f0052355c0c6412f8936009c24b892081f3000c100968b17ce149435695d100ea126c0218333004e10ec01481f3124100a635482bd005101d61b0849b0086174c013820102b203e49b8968b0532113c29295d10b1e1ab405f8b2900ea231c00c94710e5a06ba07cc20103ae126c001805b06660194301802705c203ec40340c580ba000a05cc60508e5019602e80be804f009c032403583e207fc01a40b3964e28cc099406580ca091c058857100ae09f405c8c6880cb02cc24c80c500ca04da062c0b1018901964598064818b09dc6638142816709fc059827d0e56079413e80b1018a126426684b90aa6124c10440c581f2091c09784150b6e4ec47e080c51f9904be058859300ce04bc5808d1115fd07660ec81ea826f02c40a140f9848e09f40588085026e015c1e380f8826f09f40588057010a09fc13b8137048e31a209bc0b1151231e409b850d04f216041e142099f9a318c9d8406581624ce42ef80f500ca0212103c43103d5081694a80a6840729240fcc06d023100d60fd80c680570a5c0158034817f01841b04001800202fa03bc00100ed0196000806481af000406b418d800206320f9c001090d07b60008ae683cf0004a4d40ad800202b2007c00f068d078e0008c7c8047003c01141d980020fda0ebc001063d0756007821a839f000471041cb800239a20e4c00f154d070e00084ca838300043f841bf8002303a0dcc001116d06de0008b1881ef000407b41ab80020a220d0c0011099067e00784ec833b003c5fe419980020a6a0c9c0010b39064600085ba81df003c077418f80020d020c5c00f0655062600089ae802f000400b4183800224b20bec00f090105ee007895082ef003c46e4169801e17620b3c00f0339057600094f482a700049ec415180024f420a7c0012825052e0008d9481a30004068414380020aa20a0c00108d504f6000820a827300044d4413380022722097c001137d04b600089c2825700044cd41238002274a090c001133d047e00089ac823b00044f941198002278a08bc00113b9045600089f0822300044f2410f8002279a086c00113890426000899881d300044d340e18002267206ec0011355036e00089f6819300044cb40c7800226da057c001136502ae00089cc810700044fa408180022692017c0811c5600bc6f640819ff20fc201ec03d00d70004041403d807a02bc114851700fe013c00088b7015606040b2808100d639c435b866d2626244c1688b6900022bac05580510302020403580bf037102be055818100d6126c057803d00fe013c0008aeb01560604040800f04e60aa405f8227090611ac37290d900a22ce2057c03d00fe013c055818101020004035866d1ce102ae07482c8803f0124055801f1bc6198c17a8e1c81575914718401f8156178c7188df1003e02ba05fc27319b502beb2282a904e6331ca2140ab84fa38dc13d8dbb04e637fc4ff8e2c811b1b34358407b842a1624896405b820e133c26e82a700b613649e8405b811a1b64058807b0856016c35283e300a101ee13d80ab09860c3426e80dd2b1a0a9c36c80b104f6000c02e8e21008636540898357041622ac0a8844300f502ae261800300ba244c153800300ba0a8c05480ab03664f6c367834481570a9c001805d011a0a8c26e80a927b602ac53689b7156e01c447640aba7b607c41c983a50efa1ca48fc81b7031627ba046c4dd054e028c9e88d930119028e2158002811b02c436c82a309ba0a9c001806100ba10ac11f8d951c42029c4c2811280f715142ad4075829e422a030c00100f601d419980ab00c2504c04689dd14862a6c036810f0e161dec1d283ad072635541ac8b00811b00040558061282601d4199800308ba115c05784cf011a028c385877b074a2cac0d1835901c1028e00080a31cd2470454c40a381462f82057c00308ae117400080ab00c2504c03a83331366275c4ec80af017e2784595877d0f5212f44ed9357096d02fe4d083330c7a0d644df8393074a1df439485f70d560e3c4e740af88ba275c4d989e3011212e44ed40618936124403d80ab153600044ee807506b63554001835716020e4c5c683331aea1df4057845300c102be00089dd0e0e2dc2055c0ab093601ec03a80af09ba2e3a057c49b06b62e34199800113ba07ec595877710020d5c58083950c361a2c2628b86815701ec268800113ba)))) (q (q (ReplayFast.packedGroup 6 0x124402f404793a200fa020c0410932023c01f8333037a06ac047803f0666011c1b493db00ba2c2c1ca800f1751011e047803f0666011c1ac93db174e043c21c8060808f00fc0d5808f06660d9c00793db1676262c5d44043801e0eea020c017008200fc1b48b29020e0ccc00d8021016202ec217803f06ce0184021808f00de10e42468b9e808300fc0478107066601040928059008d01065b5811108722e6201fc01b0062029c02080430842000c0e78061007e34bc21780210162178c23c8e4b11de51c40d68e40807f000c00d8031007e010402181cf002e0194434844e80cb00c469780a6808300c401f804102b6126c00b404189360d3c047403f80360084058803798e6125a00dc0310082029c69780370036180c0c340378036010401880210162029c6978065025e00fc4779471006e06bc03d88de807f01940308041006200fc05340658082006c01880a71a5e04942e9802101621b6c36c8605089a01440ee80c102b6561c00b937112ad010602082a30036174c1fe808d00ca001c02540658082003c00d81070ba60494043835f009a0192043c0410036041c2e9813308761b6c32580310162178c3e0806120de029400c9471118e06bc2bd80fb0269019605a83fc80bb0e943be870d27b60e64590810e80b34f6c087807100b1010600186050546006c083812508765504026843f00ba00c401083b5008214ac309815702ce05ec28e85151a1e0eba02ec003000e0174114801b036a145421f940b07690176001801b0876001c21f800b06c241bc611804d076a12c4a058605075e147429285e480b7157c988401b803602c48ca80210505006e02d800700360a8c02e840f0016004c1e6405d8a3a145441f401b80b6001c00d800b081e03ac28283688037016c00380eb010e465401092930452145428b840f00364dec0bb836906be0b4c31e833117ce29f4024405b820e00c40538d2f0546016c021826100c1016e1208751047d00fe15189651a6608fa018c03f165200c4021806b007a000c15186050c06174c01080b1046651840e893ab26220c9428e8363092e10fc23b403f96520ee4018803f007a017459e891300ca49e402d4065ace205ba02ec05d077200c402fd3db174e043c2568b9c80bb1244035405b86a22e9a02cc10f00b203643d24059974e11fc087404b81c60086010803b0642012c05180d08097008401fc06b009a012a010c107004100ae039807101b900860158021000601740da80fd09420d9c0b080a3008600fc11e8c22807f03f4051800300ba0084015805b008602c42a284a106ce191c61184e107b605a405c402180560134051805b0042000c0bc817f15960ebc20486448043017c015803f000e028c0589553009a054402c835705ae178c0328de904461cec3f3802080cb02c4272957480bf00ac01f80a300b20134003805f05ae02c4aa9822306ae1cec3f3806500062b2c210957480cb178c010cbf900420e5c2cf405f814600ac026815100b200fc1ab800701621394aba81311f8e3eec13a80211f1e0e5c1c581e080b300ac051803f06ae001c026815109ca551a01fc0030856017c015800300ba0d840bf81790162178c0c88025007e070c36f8457092a0a8c02c806528e21a5c00c81af01f6030a0e1c02b00be0ccc02d80c59132012202fc04d0057031401580c10056041c058827b014e34bc34b856728e209d4463857b0bc6093c720803905c20832015c0a71a5e09ec13a802b02b602c42f188a10386074c7d48fa11f3e3e1c02f8f9c83a7178c0e990c7018642ba0e9d2e5020e11ba0e1d0c51f4e23f497241bda7b6078a0d4c0c30d2d026e04d80d0819f050c14880cf05050676035815a827f06c438a87010d6604fa019c195033a063405885e30066434c9b790e0806700cc4a441958856056c0ca81bd084606a40ad803b0ac605048c98142837b02140d4c15b093601aa0cecd0702b50636860815b031a079496480b71f3e059440d90c6832b012c0d4418d807a056e0ad80271c51056e0ad818d04f6056e6f080b70b26387c0ca88cd02b6518c0174195816e06546f08e1f1c56518c38484171c463894675852714f6070a0cac0a7038638920c6c2731bfa36e470f80330a6a164c46688290f0e1bf400f415b8b26087c0ad85e305060a440a1415b8b2623346dc8e1f02b63784019801f031a470c715418d8fda1d048e48e2a82b7387c019853504e637f42bd91c5058a1f943d98265050a51842938a7b1be1052e365814b0ff6204cad3414b8e1e1c7c18581cd246905162298002821717dc00140ff8a4e0182007c00f04ce0f1c45e810b0285003e02b88b50ce219bc00788bb000e0d641ae84dd099e136409e81e9028a4a148b6814b0505003e00780ff02b6050a07fc4d9031a22d44588333001e13742678675010a19e4882400f893a01ac267818d116a19d40b984dd00b6003c13380ff06be0ccc03084d90cf2007c76b8019221e005c54a891682b7198c08541498292056c48840ff801e03fa0c6c05705dd0606242954682ef02c4486414780ae519a09bc003028504ce05895f6824f074c093412f8162476a092c0b107b903e61cb814681eb06d445540f3843a0672077c28d0a31034e1a980f28107137424e804d0376020a059d15f1ed60bf4882408381de01d402683330092020c2ba80b28107) (ReplayFast.packedGroup 6 0xd3c0fc811903ea02645c780670da625fc050409981321ad49ed4099893a04641a68b948007000c06740678006019a000c0030001025e00183bc812b000c6664093800607b2046c00309cd022e0018372810f000c44e4085800602b203fc003299901ee0018df080f3000c0e04077800606fa037c0030c9d0196001894280c3000ca63405f8006312a02ec0030375016e0018ff680b3000c2b8405380060502026c0030271011e0018b648087000c53140418006045201dc003021900de0018a228067000c58f403180062eda012c003169100860018aba8037000c04240198006299200ac0031775004e3448048801b000c234400b8006050a004c27b001e133c013800900160034012803b019a032c0098a6f0986005400d82d703d204f41b385a3197a526418d81a5040e00649088445266d006619982750006009c13d8143198e214c00c802b0ae2394a00dc013001e0da400ac27b099e00240658013061a003c0a789131142000c0d98dc12c66250a009c00302ca002406684cf001e09ec2b880851b51002600184cf004e003c13d82750012136426e815101a2026c3128095002605cc0e08003061a009c042857111860522009c4dd09b2133c007801503d2004c09e836503220584267800f0941006607380988027137426c801301a100560688097012a0ed4007813d03220c6c1b34013812a025c1da400980fe136426e81508007041c0018009002a03f400d8453006e00d400c8063002617ac36a84fd031e1f4c38591c1013d004e01e80630025006601b801b08a6002401980a700322064293801b09b2005401880fd1aaa0a8c004809327b6130402640198012006c229801501fa03040c780710179004e0198046801300cc00a80fd001251d469788608013004c0198009014e4c0c07f4009802600cc00482d700361054031803d031a4ec47d24013802600dc00c806b02b200cc021843703720c84004801500360304028845300420ca415180f7038e11da010c01900420a8c02d4021803200cc021806b086e005406080510c0a002447382a300a6006c2608bf68033010400a80c10066002400d8415004202c42f1947111de237c2be84d308ce231c15681b10031010e3b0803301c90106019801b028a157201fc03f2ae900ce00d84db004200240038015008213e402c80030026017416b80b10bc60a8c30186050bee345401982c7050607a41378379056205f42a58b29030210940d495748067000c2fb86050c060a8c00a804106ce002402c80130036114c2e0804303d2044c03c81550065010e004800705ae010c190801b0006114c00a804106ce017c07b817480bf002400382d7034a06e4021405d81fa0ccc00a8d550036000c22980410062024c15193db009b2cd45bd8b87009a2b4a02cc4c100350136334862f0459012e484811680830104004800700960afc00d802101621a3c216404b80120d5c00a80fd09423e6469780fd002a03c4004404181fa00241ab8015004202c400382a30506006c250864702c2136caad80b9126a04f42c6809c805701cc038802b2b2203a2019c1e700b1002600d8145001201840018041020e00cc00a80fd004202c414182a31236012c199804d00ba0c74786405d82b202e419886150b1a0de4193404d802a03f40d986cf2b2204b40388cd08097000c00480fd002a010448d92710546008401980b10bee18140839557064206e407b839d111211da020c0090066010435483191141010601980b1020e006c0018545083e114c2b08009002a03f40208013009a46dc02584a103a20a440e4404d802a06cc07e833306d2564405f804d11010106001801b08a6158400483190082012e0048061020e005448985268083000c0048319006600540318913008d00ce083800900c200f400d8415004202c42f1803328e223bc00c82e104e6167c46387eb01160192019c0090006006c22980150b22157424883688027136400d40098006180c001800900ba0a8c01080b1002a244c36c80330bee004c14140338db200840588965047e19d420340098036000c229801506c20084058891300ba0a0c30285f70546002402580138036114c00a83612aae3e040dc8033110a197a004c01b00060174151801506c2244c07e80091f020102004c22b275608fc4bb80090026068c45081d5088d017600a8361007a0a8c1024015802a00de26d801a802b041c00a805d04e600f401b85610036105401080b1001e0a8c02f929500c251c4463801911de022c53e836b27921d4c032c7012c52237a02fc10705461b6c00a805d000e0f9202ec2a3006e0054083810b02661b6c01080b107ca196c09382830332183c02cc3b503b1012e2b0804700c6149a023c01b0083107c0194015802a00f40208007014d010600a803d020e03f40538333001e031200ac00f020e1b6c08583b92aae0ff432d8037091e01043de891d002a051c0cf4041820e0ee436d810b2aae0ff4020865b05ae12a4021c0211b6202c4aba801b082a178c2304041884a02c4aba864b003610542f184c70cfe247416b81df2a8d00561f089150b2200541ce8379009500fe3448424806f051400d4031972a1b3c03b401b803602c401080370082016424f803f008201641ae805d008e00c40268b71008601c400f405d807e0ccc9ed810e80b300fc02083330936)) (q (ReplayFast.packedGroup 6 0xde01d82d706320d6401b8040807700ec021c21f061901066f780331c8100fe10f804c807700cc0028af1016e0be410f89768073014ca9a4033812a00ec5948033043e02dc01c800505fe0d2c12380848073091c0058033043e0b5c4238063165200ec0c68cab0e7e01ac05b803902ca00cc10f8235008a04fc4b8403b80d60d0c002849d002100de00992e4806700dc5948032806f0ccc04a8d931992013c02482ed000a01e433680118016004c008403380c6065404a90d880570afc14681db06fd009e0138283006e066c005822501260082012c06b1486045c036834f02b5008e51a8a2f26a227f2010c05b04e601ec14f4019807e551a00ac4b12881004e010849b006201ac009802100320d3c0ad8367061e00ac0038057099e0234005828505ae016472f8de9004a005401180da804b015c72f8025003d008e0fb834f10e61a740348c0b0a924aac15b82368033133c046806b09ea0164019803b008607ec4218a591ca61144047808b0b3228240118b9a802700ac035802100b239841a8815b00ae001c72f8de900160d9c1428041002600cc2678a330031010618786cf02b6034c0fb87f716561cdc3bc87430eba1c6c405885102e2194c70b814d0c560c6411b8df4805701ac02c8005006201246ed82fd1cc100963448e608043010403580250042016401a807d15c22cac01587791c4e1e541b481b505ae37a402c806b1ca6006c20a93b107d9010601083512b22008401280350016011c1a88b2b00b2015402f96330081017e134803506a22cac3be870d0ef21d1c0138071014a351c12c405580aa031c091838b0091015601a835116561df438687790ed21d1c367802700e2029423f825910e601240e6822b151e57e4a88873d0d0629bc3f78891165a0ba418a404786a25482018c07100e600ca012c0590046020c035802b00490086010800a804b01547294021810e00c49ed8913066e49e402f8023004a008409d838b008d021e054828500b202240538333013e331c0298086813f0cdc1a789130686008c013822b013e17ac08e8ae1156e0f040388b611afa58ec08d93ff0ef21df434f87470e1a4c6c12a92270149027e115805909f649e43e887d30e8e1c2c3fa809f0bd202b401980ab0782064a056c071014a09549138e06811302a4044833304e60ae2054c1ff03f60472044c05905220a5414980890da60eb49ed816d17362d8402487790efa04742df838d07121e543a3870d00e20fb412c80a5083a4bf2053c6d3075a4f6c22d8779023a2ec43a3807115da331a050c33306ae4f6c08b8b8d1cf22cd2011c0a900460284013809e8047029c0548343000a136c02c8333091a1244013801b103a561409b91b72cb208e4160802281530ccc054947509222072054c4db00b2029c24d80a1003600f480f40a789a21282052c0710201028e01384db0036100a050c3330315027e01e8cc90109020e04184db00ed025e0b186ec811716641784089ac9a002a042c847001501460428050810f190401e833e8103134402ac4db00350136450830d000900ee53384cf14bd00ce019811f007603a400780548077133c08f8033809a023c01d808100660224064404d8066032426c811f072e013493c80e8809b126402684d9023d01560c193da809b0374019803b0102032407c92e680770134261811f0076042401980c9010e03a41cb93210b320152043c04d0986047c01d8109006603245e9914c807700ec261811e807700eca168120807700cc064803b009a16641c89509103e1fd42f4804c807700ec07480558976023a01dc03326a20322019c4dd023e00ec0748033038a001201dc4cf023e00cc002804d072a126406e815d0c361944a00403389b600cc26e811e8067023c01d80e9009a166401987cf10020c0c09081e9057e040c070403b899e047c24c804d011e166436284d100662be402680e9035600cc59287d9071a1dfc09081e9057e054c91b4037832e0152019c04d01d206ac27d4005800a00ec0338499006600140d98439093600da01dc03b0066001426781fb011606cc4898b9b010e10e424d809681171264002403b806607ec00284cf0076244c1a7809f0da6022c24f84bb08a213545138a1f026e27ec12b858a8117027c0198005093e28644218a1c8077001424c808b00760da2045c0050936035c0ce4033800a1264019403b89360012019c0050936057409581b3007658cc0944005800a00cc48993da8067022c24e80330255022e0508005255a1f643bf86551226028c0508005255a1f643bf865524ba1f4c3fa870b0fa21e540fe849d01ae2d9c082810101aa0284b4885e902be289c04583ed034e165c40240a3800a028495687d90efe19540078912814302840d9807d00090286019809f893a00da019c983000b00145b68d8f000b0014019812d0142028c01e806b0016020c36981fb18161d5c0b68a7710e602a4588869f0456027c161825b26362bd2051c033025a0284002800b0da607ec3ab8873162208ac161801f123e2a3c007808312360d92050cb0100e204b2002c12d000a056c0388b00800b00140d980a1160200cc096814b144102860d980331602018c2488b17055e204440787730fea0fac96b95ad07962c4456280852671027e02b8282813b09ac241409b850a002a04cc099171e026c24d8a488137) (q (ReplayFast.packedGroup 5 0x28dc00d838d002e0124006800a80070d0c0098499004200f4018801f0026003c139827b00020cdc1a78003000a5a2c06f80150456006495787d10e8e001a00cca3b14c10056010801504e6000400e80188007003c3ac8023000600a2010c04d0003015c02e8000800b009c002400b8042002a014c02b000900460088004803b0274005401b8122002a00cc00b01e6001200bc521000900561138004801b03b40054009844a0012003c00d04a9000e134800a80032ca40018007001200a405981ef09fe000402940098012136c00d872a801313fc395400780060b5c19980150032003c00380090062007c0c48393072a018450594070ab22ac4115800080130064007801500060b5c19981a30132007c0e58499292e58440b54007802a001c006801c800f003400c800f002a000c16b80670346026400f8fab1f66166401680072a8e021413a800b002e108c14280088033000c16b8369002b000c16b8333093a126c009807f006a019c1d680492c66144a004c00d1f663e240c28fac80072ca40014007801a3eba001c0090006001400380812a6900260068005000e000c00a8009001e006404c801d806237a2004c005000e000caa3801500160ccc0098367003a00bc26784a1027a058400484d9098600dc456401d857e09a419e80ee8007003400a8005000e0ccc00e800300660d6400788190d2e019c04c86bd003622b42cc8fce803b003411580070666053c00e8359001e206434b80672a3a1de43a38040803b004c01f807f003900ce07a8015800a01d401980050016001c00a8275198e126c01c4015800a001c019954706ba004c00582830c9a09a414987bf002a0ed2019c00d000a0d740098007066608ac019849b0006006c7e6403380ce00cc01a93db00ca58cc5c6403380ce133c04c803b00920e5c3bc8655015d005600695472aea07a4a208015098e00ca020c00d0666094401881cb0406525c35e804a807f0034129403b801a1d1c1294037801a1424742403382de106c7e3402f801a06846f4400d801a07a40029681001b00ec01b821f005e00cc006804c806700ec0198004805f00ec01b802f008200fa017c03b006e0014331802e806700cc10f841302d60bfc252402f8066087c18482fb005d0106583806e807700dc02182d71806198c00980e6806f00dc0028413009100de01d803700820d7400986bd0141010601d80370066087c02b955305ae088c39e87ef008a0ccc15586bd25ca019c0d580412a3a4f6c115877914860c4c59a4045806201241b38661001e192c16b8333001600cc35e848f008a136c00d80a30a16457a022c13d27b65444a16809700a1) (ReplayFast.packedGroup 3 0x14267800700b2000c00084d900ed0016002849b000e004c04c80670042016401e8001000a062c001803500ca1df48f38049072e46cc95680ae800f1274002c0210002000c139827b04fa001401e815b006201648708ec9207e026c13287530f16084c8614005804200f4000800302b600c4139827b04fa003c04c809b000a001c75f90b7206e09943a9878b042642ba003c031072e13440e54005804200f4000800302b600c401281ab001e026403386c5036e1df48f384fa80070d0c008849d0686000c0028099001e257a002c0210012000c139800112be28ac1a7863d0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33973 : (runProg 6 (evenMask 217) (s33973,get4 s33973 0) p33973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h32 h40 h52 h84 h86 h88 h94 h96 h100 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33973 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R (R Z7346 u40 40) u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),(R Z4911 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1900,Z6023,Z1900,Z1900⟩,⟨(R u88 Z2903 88),(R Z6783 u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4106,(R Z7586 u94 94),(R (R Z191 u84 84) u100 100)⟩,⟨(R u86 Z1121 86),(R Z5117 u100 100),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2212 u44 44),(R (R Z6168 u74 74) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,Z6905,Z3175,Z3175⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4422,(R (R Z7711 u94 94) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1316,(R Z5547 u100 100),Z1316,Z1316⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z6466 u40 40),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨Z3378,(R Z7036 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u108 Z611 108),Z4708,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1495 u94 94),(R Z5775 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2731 113),(R (R Z6643 u40 40) u52 52),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R Z7185 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R Z7381 u40 40),(R u65 Z32 65)⟩,⟨(R u20 Z878 20),Z4975,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1953,(R Z6059 u94 94),Z1953,Z1953⟩,⟨(R Z2989 u42 42),Z6820,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),Z4154,(R Z7616 u40 40),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5156 u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6210 u105 105),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3241 63),(R Z6931 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z399 88),Z4478,(R Z7746 u98 98),(R u88 Z399 88)⟩,⟨Z1376,Z5582,Z1376,Z1376⟩,⟨(R u113 Z2532 113),(R (R Z6507 u40 40) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,(R (R Z7081 u74 74) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z659 79),(R Z4741 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1618 32),Z5807,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2778 u22 22),(R Z6703 u52 52),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3670,Z7229,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3996,(R (R Z7434 u94 94) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z965 u84 84),(R Z5013 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2009,Z6095,Z2009,Z2009⟩,⟨(R u127 Z3057 127),(R (R Z6845 u52 52) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4316,(R (R Z7646 u98 98) u105 105),(R u86 Z283 86)⟩,⟨Z1264,Z5419,Z1264,Z1264⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z6256 u98 98),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3263 127),(R Z6972 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4573 u100 100),(R (R Z7781 u40 40) u122 122),(R Z481 u42 42)⟩,⟨Z1404,Z5630,Z1404,Z1404⟩,⟨(R u113 Z2571 113),(R (R Z6547 u98 98) u105 105),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3496,(R (R (R Z7118 u74 74) u94 94) u98 98),Z3496,Z3496⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4817,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1733 u42 42),(R Z5943 u52 52),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u63 Z2811 63),Z6723,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3733,(R Z7258 u40 40),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,Z4048,Z7466,Z139⟩,⟨(R Z1044 u22 22),Z5053,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2076,(R (R Z6131 u74 74) u98 98),Z2076,Z2076⟩,⟨(R u108 Z3116 108),(R (R Z6882 u52 52) u122 122),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z318 15),Z4366,(R Z7685 u52 52),(R u15 Z318 15)⟩,⟨Z1293,Z5503,Z1293,Z1293⟩,⟨(R u110 Z2398 110),(R Z6346 u122 122),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R Z3316 u96 96),(R (R Z6998 u52 52) u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z557 79),Z4632,(R (R Z7832 u40 40) u122 122),(R u79 Z557 79)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5703,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2636 113),Z6594,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,(R (R Z7142 u52 52) u74 74),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z750 79),(R Z4866 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5986 u94 94),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2855,Z6752,Z2855,Z2855⟩,⟨Z3773,(R Z7300 u40 40),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R (R Z7355 u40 40) u98 98),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),Z4919,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,(R Z6028 u122 122),Z1911,Z1911⟩,⟨Z2912,Z6791,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z195 1),Z4116,(R (R Z7591 u98 98) u105 105),(R u1 Z195 1)⟩,⟨Z1142,Z5126,Z1142,Z1142⟩,⟨(R u108 Z2225 108),Z6186,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3195,(R Z6914 u52 52),Z3195,Z3195⟩⟩,⟨⟨(R u88 Z382 88),Z4440,(R (R (R Z7717 u40 40) u94 94) u122 122),(R u88 Z382 88)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5551,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u49 Z2510 49),(R Z6483 u52 52),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3394,(R (R Z7043 u74 74) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z621 15),Z4716,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1501 32),(R Z5780 u100 100),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2739 113),(R Z6648 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7191 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R (R Z7396 u52 52) u122 122),(R u1 Z37 1)⟩,⟨(R Z914 u84 84),Z4979,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u110 Z1964 110),(R Z6064 u98 98),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u63 Z3019 63),Z6827,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z247,Z4168,(R Z7630 u52 52),Z247⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5161,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2318 u46 46),(R Z6224 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3250 127),Z6938,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4494,(R (R Z7752 u40 40) u98 98),(R u1 Z411 1)⟩,⟨Z1388,Z5586,Z1388,Z1388⟩,⟨(R u113 Z2536 113),(R (R Z6522 u52 52) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,(R (R Z7100 u40 40) u74 74),Z3456,Z3456⟩⟩,⟨⟨Z676,Z4748,Z676,Z676⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5813,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u86 Z2788 86),(R (R Z6708 u52 52) u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3686,(R Z7237 u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u100 100),(R (R Z7443 u94 94) u122 122),(R u1 Z91 1)⟩,⟨(R u20 Z972 20),(R Z5020 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2025,(R Z6102 u74 74),Z2025,Z2025⟩,⟨Z3068,(R Z6856 u40 40),Z3068,Z3068⟩⟩,⟨⟨(R u86 Z289 86),Z4334,(R Z7653 u40 40),(R u86 Z289 86)⟩,⟨Z1273,Z5430,Z1273,Z1273⟩,⟨(R u110 Z2383 110),(R Z6284 u52 52),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6979 u52 52),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4584 u100 100),(R Z7796 u122 122),(R Z485 u42 42)⟩,⟨(R u20 Z1408 20),Z5650,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2607 49),(R Z6562 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3512,(R (R (R Z7125 u52 52) u74 74) u94 94),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z731 15),Z4825,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1737 u42 42),(R Z5958 u74 74),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2823 63),Z6729,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3741,Z7270,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z148,Z4064,(R Z7486 u52 52),Z148⟩,⟨(R u86 Z1051 86),Z5088,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2080,(R Z6138 u74 74),Z2080,Z2080⟩,⟨(R u63 Z3127 63),(R Z6886 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4376,(R (R Z7689 u94 94) u98 98),(R u79 Z334 79)⟩,⟨Z1297,Z5512,Z1297,Z1297⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6410 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3323,(R Z7006 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z579,Z4644,Z579,Z579⟩,⟨(R (R Z1446 u84 84) u96 96),Z5707,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R Z2694 u100 100),(R Z6604 u40 40),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3575,(R (R Z7151 u74 74) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z754 79),Z4874,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6761 u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3814,(R Z7322 u98 98),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R (R Z7361 u98 98) u122 122),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4957,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1922,Z6034,Z1922,Z1922⟩,⟨(R u49 Z2932 49),Z6810,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4134,(R Z7598 u40 40),(R u1 Z207 1)⟩,⟨(R u88 Z1156 88),Z5135,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6196 u98 98),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u110 Z3211 110),Z6920,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u88 Z391 88),Z4454,(R (R (R Z7731 u52 52) u94 94) u122 122),(R u88 Z391 88)⟩,⟨Z1343,Z5562,Z1343,Z1343⟩,⟨(R u49 Z2524 49),(R (R Z6494 u94 94) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R (R Z7057 u74 74) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),Z4726,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5786 u100 100),Z1510,Z1510⟩,⟨Z2750,(R (R Z6662 u52 52) u105 105),Z2750,Z2750⟩,⟨Z3644,Z7215,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3902,Z7415,(R u1 Z41 1)⟩,⟨(R u20 Z926 20),Z4988,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1989,(R Z6075 u40 40),Z1989,Z1989⟩,⟨(R u63 Z3030 63),(R (R Z6832 u40 40) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4176,(R Z7634 u94 94),(R Z268 u22 22)⟩,⟨Z1248,Z5171,Z1248,Z1248⟩,⟨(R u110 Z2330 110),(R Z6230 u122 122),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3254 127),(R Z6960 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4506,(R (R Z7766 u52 52) u98 98),(R u65 Z446 65)⟩,⟨Z1393,(R Z5608 u100 100),Z1393,Z1393⟩,⟨Z2541,(R (R Z6531 u94 94) u122 122),Z2541,Z2541⟩,⟨Z3463,(R (R Z7107 u74 74) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z688,Z4756,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5833,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2794 86),Z6714,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3701,(R (R Z7245 u52 52) u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R (R Z7450 u52 52) u98 98),(R u65 Z116 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z5026,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2058,(R Z6112 u74 74),Z2058,Z2058⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z6863 u40 40) u105 105),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z295,Z4348,(R Z7660 u40 40),Z295⟩,⟨Z1285,(R Z5464 u100 100),Z1285,Z1285⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6292 u122 122),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u63 Z3272 63),(R Z6983 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4592,(R (R Z7805 u52 52) u105 105),(R u15 Z519 15)⟩,⟨(R u32 (R u20 Z1412 20) 32),(R Z5670 u100 100),(R u32 (R u20 Z1412 20) 32),(R u32 (R u20 Z1412 20) 32)⟩,⟨(R u113 Z2621 113),(R (R Z6567 u98 98) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3522,(R (R (R Z7130 u40 40) u74 74) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z742 79),Z4840,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1774,Z5963,Z1774,Z1774⟩,⟨(R u127 Z2837 127),(R Z6736 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R (R Z7277 u40 40) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4076,(R Z7571 u40 40),(R u20 Z160 20)⟩,⟨Z1075,Z5103,Z1075,Z1075⟩,⟨Z2096,(R (R Z6147 u74 74) u105 105),Z2096,Z2096⟩,⟨(R u127 Z3152 127),(R (R Z6891 u74 74) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4400,(R (R (R Z7696 u94 94) u98 98) u122 122),(R u79 Z343 79)⟩,⟨Z1301,(R Z5522 u100 100),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6428 u105 105),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R Z7015 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R Z590 u44 44),Z4680,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1465,(R Z5757 u100 100),Z1465,Z1465⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6620 u52 52),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3595,(R (R Z7170 u52 52) u74 74),Z3595,Z3595⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4898,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1873,(R Z6004 u40 40),Z1873,Z1873⟩,⟨Z2886,(R Z6768 u94 94),Z2886,Z2886⟩,⟨Z3826,(R Z7333 u98 98),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R Z7370 u40 40),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4969 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨Z2966,Z6816,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R Z7604 u122 122),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z5149 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6203,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3234 63),(R Z6925 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z395 88),Z4464,(R Z7739 u98 98),(R u88 Z395 88)⟩,⟨Z1369,Z5574,Z1369,Z1369⟩,⟨(R u113 Z2528 113),(R Z6499 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R (R Z7071 u74 74) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z648 79),Z4736,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,Z5794,Z1519,Z1519⟩,⟨Z2767,(R (R Z6670 u105 105) u122 122),Z2767,Z2767⟩,⟨Z3658,(R Z7224 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R Z7424 u98 98),(R u1 Z45 1)⟩,⟨Z960,Z4993,Z960,Z960⟩,⟨(R Z2002 u40 40),(R Z6090 u52 52),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3049 127),(R (R Z6838 u94 94) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4184,(R (R Z7642 u94 94) u122 122),(R Z272 u22 22)⟩,⟨Z1257,Z5189,Z1257,Z1257⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6242,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3258 127),(R Z6968 u52 52),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z465,(R Z4556 u100 100),(R Z7770 u105 105),Z465⟩,⟨(R u32 Z1400 32),(R Z5615 u100 100),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2549 49),(R Z6540 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R (R Z7111 u40 40) u74 74),Z3489,Z3489⟩⟩,⟨⟨(R Z696 u46 46),Z4766,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5870,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2799 86),Z6719,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3716,(R (R Z7250 u40 40) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R Z7454 u40 40),(R u65 Z127 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z5034,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨Z2065,(R (R Z6126 u74 74) u94 94),Z2065,Z2065⟩,⟨Z3106,(R (R Z6871 u52 52) u105 105),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z308 15),Z4358,(R (R Z7670 u40 40) u52 52),(R u15 Z308 15)⟩,⟨Z1289,Z5479,Z1289,Z1289⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6308 u94 94),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3292 127),(R Z6990 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4610,(R (R (R Z7820 u40 40) u52 52) u105 105),(R u79 Z544 79)⟩,⟨Z1424,Z5677,Z1424,Z1424⟩,⟨(R u113 Z2632 113),(R Z6579 u105 105),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R (R (R Z7136 u74 74) u98 98) u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),(R Z4860 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,Z5970,Z1791,Z1791⟩,⟨(R u127 Z2847 127),(R (R Z6741 u40 40) u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,Z7295,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z178,Z4092,(R Z7579 u94 94),Z178⟩,⟨(R u86 Z1108 86),Z5112,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2108 u42 42),(R Z6162 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3163 127),(R (R Z6898 u52 52) u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,Z4414,(R (R Z7704 u94 94) u122 122),Z353⟩,⟨Z1305,Z5530,Z1305,Z1305⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6450 u94 94),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3359,(R (R Z7021 u40 40) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z601 108),Z4692,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1491,(R Z5762 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2706 49),(R (R Z6630 u40 40) u105 105),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,(R Z7177 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z765 15),Z4906,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1893,(R Z6018 u52 52),Z1893,Z1893⟩,⟨Z2897,(R Z6778 u122 122),Z2897,Z2897⟩,⟨Z3831,(R Z7342 u122 122),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R (R Z7350 u52 52) u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4912,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1901,Z6024,Z1901,Z1901⟩,⟨(R u88 Z2904 88),Z6785,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4108,(R (R Z7587 u94 94) u122 122),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5118,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2214 u44 44),Z6170,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z6907 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4432 u100 100),(R (R (R Z7712 u40 40) u94 94) u105 105),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5548 u100 100),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u110 (R u108 Z2493 108) 110),(R Z6467 u40 40),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨Z3380,(R Z7040 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R Z612 u74 74),Z4710,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1496 u94 94),(R Z5776 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2732 113),(R (R Z6644 u40 40) u52 52),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7186,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R (R Z7382 u40 40) u122 122),(R u65 Z34 65)⟩,⟨(R Z889 u22 22),Z4976,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1954,(R Z6060 u94 94),Z1954,Z1954⟩,⟨(R Z2990 u42 42),Z6821,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z4156,(R (R Z7617 u40 40) u122 122),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5157,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2295,(R Z6212 u105 105),Z2295,Z2295⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6934,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z401,Z4482,(R (R Z7747 u98 98) u122 122),Z401⟩,⟨Z1381,Z5583,Z1381,Z1381⟩,⟨(R u113 Z2533 113),(R (R Z6510 u94 94) u105 105),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R Z7095 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z660 79),Z4742,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1619 32),Z5809,(R u32 Z1619 32),(R u32 Z1619 32)⟩,⟨(R Z2779 u22 22),(R Z6704 u52 52),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3680,(R Z7231 u40 40),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,Z3998,(R Z7436 u94 94),Z88⟩,⟨(R Z966 u84 84),(R Z5017 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2010,(R Z6098 u122 122),Z2010,Z2010⟩,⟨(R u127 Z3061 127),(R Z6846 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,Z4318,(R (R Z7649 u52 52) u98 98),Z284⟩,⟨Z1265,Z5422,Z1265,Z1265⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6268 u40 40),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3265 63),Z6973,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4576 u100 100),(R (R Z7784 u52 52) u105 105),(R Z482 u42 42)⟩,⟨(R u32 (R u20 Z1405 20) 32),Z5639,(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,⟨(R u113 Z2574 113),(R (R Z6548 u98 98) u105 105),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3498,(R (R Z7119 u74 74) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),Z4822,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1734 u42 42),Z5954,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u63 Z2814 63),(R Z6724 u40 40),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R Z7262 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4050,(R Z7467 u122 122),Z141⟩,⟨(R Z1045 u22 22),Z5054,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2077 u100 100),(R (R Z6132 u74 74) u98 98),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u108 Z3117 108),(R Z6883 u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4368,(R (R Z7686 u52 52) u122 122),(R u15 Z320 15)⟩,⟨Z1294,Z5505,Z1294,Z1294⟩,⟨Z2401,(R Z6348 u122 122),Z2401,Z2401⟩,⟨Z3317,(R Z6999 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z562,Z4634,(R (R Z7840 u52 52) u105 105),Z562⟩,⟨(R Z1443 u96 96),Z5704,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2645,Z6595,Z2645,Z2645⟩,⟨Z3560,(R (R Z7144 u74 74) u122 122),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z751 79),(R Z4867 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R Z5987 u94 94),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2859,(R Z6753 u94 94),Z2859,Z2859⟩,⟨Z3792,(R Z7304 u52 52),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R (R Z7356 u98 98) u105 105),(R u65 Z20 65)⟩,⟨(R Z810 u96 96),Z4920,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1918,(R Z6030 u74 74),Z1918,Z1918⟩,⟨(R u49 Z2920 49),(R Z6792 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4118,(R (R Z7594 u52 52) u98 98),(R u1 Z200 1)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5128 u100 100),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2241 u105 105),(R Z6190 u94 94),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3200 u46 46),Z6915,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u88 Z385 88),Z4448,(R (R (R Z7720 u52 52) u94 94) u105 105),(R u88 Z385 88)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5555,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u49 Z2511 49),(R Z6484 u52 52),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R (R Z7046 u40 40) u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),Z4718,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1503 32),(R Z5783 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2743 113),(R (R Z6650 u40 40) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z7194,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R Z7397 u122 122),(R u1 Z38 1)⟩,⟨Z917,(R Z4981 u100 100),Z917,Z917⟩,⟨(R u110 Z1965 110),Z6067,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u63 Z3023 63),(R Z6828 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z249,Z4170,(R (R Z7631 u52 52) u122 122),Z249⟩,⟨Z1235,Z5162,Z1235,Z1235⟩,⟨(R Z2319 u46 46),Z6226,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3251 127),(R Z6939 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4498,(R (R (R Z7753 u40 40) u98 98) u122 122),(R u1 Z414 1)⟩,⟨Z1389,Z5589,Z1389,Z1389⟩,⟨(R u113 Z2537 113),(R (R Z6524 u52 52) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,(R (R Z7101 u74 74) u105 105),Z3458,Z3458⟩⟩,⟨⟨Z677,Z4749,Z677,Z677⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5815,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u86 Z2789 86),(R Z6711 u122 122),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3688,(R (R Z7238 u94 94) u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4014,(R Z7445 u98 98),(R u1 Z92 1)⟩,⟨(R u20 Z973 20),Z5021,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2027,(R Z6104 u74 74),Z2027,Z2027⟩,⟨Z3071,(R Z6860 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u86 Z290 86),Z4336,(R Z7657 u52 52),(R u86 Z290 86)⟩,⟨Z1274,Z5434,Z1274,Z1274⟩,⟨(R u110 Z2384 110),Z6286,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3269 63),Z6980,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z512,(R Z4586 u100 100),(R (R Z7800 u40 40) u52 52),Z512⟩,⟨(R u20 Z1409 20),(R Z5663 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2608 49),(R Z6563 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3514,(R (R Z7126 u74 74) u94 94),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z732 15),Z4829,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5959 u74 74),Z1765,Z1765⟩,⟨(R u63 Z2824 63),(R Z6730 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3756,(R (R Z7272 u40 40) u105 105),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z150,Z4068,(R Z7488 u122 122),Z150⟩,⟨(R u86 Z1053 86),Z5093,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2081 u100 100),(R Z6139 u74 74),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3128 63),(R Z6888 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4384 u100 100),(R (R (R Z7690 u40 40) u94 94) u98 98),(R u79 Z335 79)⟩,⟨Z1298,Z5517,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6412 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z7008 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R Z587 u44 44),Z4646,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,(R Z5753 u100 100),Z1447,Z1447⟩,⟨(R Z2695 u84 84),(R Z6606 u105 105),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3589,(R (R (R Z7155 u40 40) u52 52) u74 74),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),Z4875,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6000,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6762,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3816,Z7324,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R Z7363 u40 40),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4962,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z6035,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z6811 u40 40),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4136,(R Z7599 u105 105),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z5136,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2274 108),Z6198,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u110 Z3217 110),(R Z6921 u94 94),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z392,Z4456,(R (R Z7732 u94 94) u122 122),Z392⟩,⟨(R Z1362 u31 31),Z5563,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u113 Z2525 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R (R Z7058 u74 74) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z645 79),Z4730,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1512 32),(R Z5787 u100 100),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2753,(R (R Z6664 u52 52) u105 105),Z2753,Z2753⟩,⟨Z3652,(R Z7216 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3922,(R Z7420 u52 52),(R u1 Z42 1)⟩,⟨Z935,Z4989,Z935,Z935⟩,⟨Z1990,(R Z6078 u105 105),Z1990,Z1990⟩,⟨(R u63 Z3036 63),(R (R Z6833 u94 94) u105 105),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z269,Z4178,(R (R Z7636 u40 40) u94 94),Z269⟩,⟨Z1251,Z5179,Z1251,Z1251⟩,⟨(R u110 Z2331 110),(R Z6231 u122 122),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3255 127),(R Z6961 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4508,(R (R (R Z7767 u52 52) u98 98) u122 122),(R u65 Z449 65)⟩,⟨Z1394,(R Z5611 u100 100),Z1394,Z1394⟩,⟨(R u49 Z2546 49),(R (R Z6532 u94 94) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R (R Z7108 u74 74) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z693 u46 46),(R Z4758 u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5857,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2795 86),Z6715,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3703,(R Z7246 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R Z7451 u98 98),(R u65 Z117 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z5027,(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨Z2059,(R Z6118 u74 74),Z2059,Z2059⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z6866 u40 40) u52 52),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z300,Z4350,(R Z7664 u52 52),Z300⟩,⟨Z1286,(R Z5469 u100 100),Z1286,Z1286⟩,⟨(R u110 Z2388 110),Z6302,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6984 u94 94),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4600,(R Z7815 u52 52),(R u15 Z531 15)⟩,⟨(R u32 Z1413 32),(R Z5671 u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2622 113),(R (R Z6568 u98 98) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R (R (R Z7131 u74 74) u98 98) u105 105),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z743 79),Z4845,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,Z5964,Z1787,Z1787⟩,⟨(R u127 Z2840 127),(R (R Z6737 u74 74) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R Z7290 u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4084 u100 100),(R Z7575 u52 52),(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5105 u100 100),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2104 u42 42),(R (R Z6148 u74 74) u105 105),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3153 127),(R Z6892 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4404,(R (R Z7698 u40 40) u94 94),(R u79 Z344 79)⟩,⟨Z1302,Z5523,Z1302,Z1302⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6438 u52 52),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3335,(R (R Z7016 u40 40) u105 105),Z3335,Z3335⟩⟩,⟨⟨(R Z591 u44 44),Z4684,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1470 u31 31),(R Z5758 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6623,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3613,(R (R (R Z7171 u52 52) u74 74) u122 122),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z762 15),Z4899,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1879,(R Z6006 u105 105),Z1879,Z1879⟩,⟨(R u88 Z2889 88),(R Z6772 u40 40),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3828,(R Z7336 u40 40),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,Z7375,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4970,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,Z6050,Z1934,Z1934⟩,⟨Z2978,(R Z6817 u122 122),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z227 65),Z4144,(R Z7606 u105 105),(R u65 Z227 65)⟩,⟨Z1167,(R Z5153 u100 100),Z1167,Z1167⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6206 u40 40),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3235 63),(R Z6926 u105 105),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4466,(R (R Z7740 u98 98) u122 122),(R u88 Z396 88)⟩,⟨Z1370,Z5575,Z1370,Z1370⟩,⟨(R u113 Z2529 113),(R Z6500 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R Z7074 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z656 79),Z4737,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5795,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2775 u22 22),(R (R Z6671 u105 105) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3661,(R Z7226 u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,Z7426,(R u65 Z62 65)⟩,⟨Z961,Z4998,Z961,Z961⟩,⟨Z2004,(R Z6091 u52 52),Z2004,Z2004⟩,⟨(R u127 Z3050 127),(R Z6840 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4186,(R Z7643 u98 98),(R Z273 u22 22)⟩,⟨Z1259,Z5190,Z1259,Z1259⟩,⟨(R u110 Z2376 110),Z6246,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3259 127),Z6969,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z470,(R Z4560 u100 100),(R Z7775 u122 122),Z470⟩,⟨(R u32 Z1401 32),Z5621,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2550 49),(R (R Z6543 u40 40) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,(R (R Z7115 u52 52) u74 74),Z3491,Z3491⟩⟩,⟨⟨(R Z697 u46 46),Z4767,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5872,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2800,(R Z6720 u94 94),Z2800,Z2800⟩,⟨Z3719,(R (R Z7254 u52 52) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R Z7458 u52 52),(R u65 Z128 65)⟩,⟨Z1023,Z5043,Z1023,Z1023⟩,⟨Z2066,(R (R Z6127 u74 74) u94 94),Z2066,Z2066⟩,⟨(R u108 Z3107 108),(R Z6872 u105 105),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4360,(R Z7671 u40 40),(R u15 Z309 15)⟩,⟨Z1290,Z5480,Z1290,Z1290⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z6310 u98 98),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3295 127),(R Z6992 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4616,(R (R Z7821 u40 40) u105 105),(R u79 Z550 79)⟩,⟨Z1430,Z5678,Z1430,Z1430⟩,⟨(R u113 Z2633 113),(R Z6580 u105 105),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R Z7137 u74 74),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z747 79),(R Z4863 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨(R u127 Z2849 127),(R (R Z6745 u52 52) u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,(R Z7296 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4098,(R (R Z7581 u40 40) u94 94),(R Z188 u84 84)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5113,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2189,(R Z6163 u74 74),Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z6899 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z354,Z4416,(R (R Z7705 u40 40) u94 94),Z354⟩,⟨Z1306,Z5531,Z1306,Z1306⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6454 u98 98),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3372,(R (R Z7024 u52 52) u105 105),Z3372,Z3372⟩⟩,⟨⟨Z608,Z4696,Z608,Z608⟩,⟨Z1492,(R Z5764 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2707 49),(R (R Z6631 u40 40) u105 105),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,(R Z7178 u98 98),Z3617,Z3617⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4907,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1894,(R Z6019 u52 52),Z1894,Z1894⟩,⟨(R u88 Z2898 88),Z6780,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3832,(R (R Z7343 u94 94) u98 98),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R Z7351 u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),Z4917,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1905,(R Z6026 u122 122),Z1905,Z1905⟩,⟨(R u88 Z2905 88),(R Z6786 u40 40),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4112,(R Z7589 u98 98),(R (R Z193 u84 84) u100 100)⟩,⟨Z1129,Z5123,Z1129,Z1129⟩,⟨(R u108 Z2223 108),Z6174,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3182,Z6909,Z3182,Z3182⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4436,(R (R (R Z7715 u40 40) u52 52) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5549 u100 100),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u108 Z2497 108),(R Z6472 u105 105),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3392,(R Z7041 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨(R Z1497 u94 94),(R Z5778 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6646 u40 40),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,(R Z7187 u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7386 u105 105),Z35⟩,⟨(R u86 Z907 86),Z4977,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u110 Z1958 110),(R Z6062 u98 98),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z2991 u42 42),(R Z6822 u40 40),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),Z4158,(R (R Z7620 u52 52) u105 105),(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),Z5159,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2312,(R Z6222 u52 52),Z2312,Z2312⟩,⟨(R u127 Z3248 127),(R Z6935 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z406,Z4484,(R (R (R Z7748 u40 40) u98 98) u105 105),Z406⟩,⟨Z1382,Z5584,Z1382,Z1382⟩,⟨(R u113 Z2534 113),(R (R Z6511 u94 94) u105 105),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3454,(R (R Z7096 u74 74) u94 94),Z3454,Z3454⟩⟩,⟨⟨Z669,Z4746,Z669,Z669⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5811,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨Z2781,(R (R Z6706 u52 52) u122 122),Z2781,Z2781⟩,⟨Z3683,(R Z7235 u52 52),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,(R (R Z7437 u40 40) u94 94),(R u1 Z89 1)⟩,⟨(R Z967 u84 84),(R Z5018 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,(R Z6099 u122 122),Z2016,Z2016⟩,⟨(R u127 Z3062 127),(R (R Z6847 u98 98) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4322,(R Z7650 u98 98),(R u86 Z285 86)⟩,⟨Z1267,Z5427,Z1267,Z1267⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6270 u105 105),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 Z3266 63),Z6974,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4580 u100 100),(R Z7794 u52 52),(R Z483 u42 42)⟩,⟨(R u32 Z1406 32),Z5647,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2593 u98 98) u122 122),(R (R Z6558 u52 52) u98 98),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3500,(R (R Z7120 u74 74) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z727 15),Z4823,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1735,Z5955,Z1735,Z1735⟩,⟨(R u63 Z2815 63),(R Z6725 u105 105),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3737,(R Z7265 u40 40),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z146,Z4052,(R (R Z7471 u40 40) u52 52),Z146⟩,⟨(R Z1046 u22 22),Z5055,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2078 u100 100),(R Z6135 u74 74),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3119 u122 122),(R Z6884 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z328 79),Z4372,(R Z7687 u122 122),(R u79 Z328 79)⟩,⟨Z1295,Z5509,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6406 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,(R (R Z7000 u98 98) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z565,Z4636,(R (R Z7852 u52 52) u122 122),Z565⟩,⟨(R Z1444 u84 84),Z5705,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2678,(R Z6599 u122 122),Z2678,Z2678⟩,⟨Z3561,(R (R Z7149 u52 52) u74 74),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z752 79),Z4868,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R Z5988 u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6754 u98 98),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3810,Z7305,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R (R Z7359 u52 52) u98 98),(R u65 Z21 65)⟩,⟨Z811,Z4953,Z811,Z811⟩,⟨Z1919,(R Z6031 u74 74),Z1919,Z1919⟩,⟨(R u49 Z2921 49),(R Z6807 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4120,(R Z7595 u98 98),(R u1 Z201 1)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5129,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6192 u94 94),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3201 u46 46),Z6917,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z386,Z4450,(R (R Z7721 u94 94) u105 105),Z386⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5557,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u49 Z2515 49),Z6486,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R (R Z7050 u52 52) u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z632 15),Z4720,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 Z1504 32),(R Z5784 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2744 113),(R (R Z6651 u40 40) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7195 u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7412 u94 94),(R u1 Z39 1)⟩,⟨(R u20 Z922 20),Z4982,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1973 u98 98),Z6071,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u63 Z3024 63),(R (R Z6829 u94 94) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z256,Z4172,(R Z7632 u122 122),Z256⟩,⟨Z1236,Z5163,Z1236,Z1236⟩,⟨Z2321,Z6227,Z2321,Z2321⟩,⟨(R u127 Z3252 127),(R Z6943 u52 52),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R (R (R Z7756 u52 52) u98 98) u105 105),(R u1 Z415 1)⟩,⟨Z1390,Z5594,Z1390,Z1390⟩,⟨(R u113 Z2538 113),(R Z6527 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R (R Z7104 u52 52) u74 74),Z3460,Z3460⟩⟩,⟨⟨Z682,Z4750,Z682,Z682⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5816,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨Z2790,(R Z6712 u122 122),Z2790,Z2790⟩,⟨Z3697,(R Z7240 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R (R Z7446 u40 40) u98 98),(R u1 Z104 1)⟩,⟨(R u20 Z978 20),Z5023,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2028,(R Z6106 u74 74),Z2028,Z2028⟩,⟨(R (R Z3092 u44 44) u52 52),Z6861,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u86 Z292 86),Z4340,Z7658,(R u86 Z292 86)⟩,⟨Z1282,Z5445,Z1282,Z1282⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z6290 u122 122),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u63 Z3270 63),(R Z6981 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4588 u100 100),(R Z7801 u40 40),(R u15 Z517 15)⟩,⟨Z1410,(R Z5668 u100 100),Z1410,Z1410⟩,⟨(R u49 Z2610 49),(R Z6564 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R (R (R Z7127 u74 74) u94 94) u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),Z4836,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,(R Z5960 u74 74),Z1770,Z1770⟩,⟨(R u63 Z2826 63),(R Z6731 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R (R Z7275 u40 40) u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4072,(R Z7567 u94 94),(R u20 Z158 20)⟩,⟨(R u86 Z1057 86),Z5098,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2082 u100 100),(R Z6140 u74 74),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3140 63),(R Z6889 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4388,(R (R (R Z7694 u52 52) u94 94) u98 98),(R u79 Z340 79)⟩,⟨Z1299,Z5519,Z1299,Z1299⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6414,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R Z7009 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R Z588 u44 44),Z4648,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,(R Z5755 u100 100),Z1452,Z1452⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6607 u105 105),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3591,(R (R Z7156 u40 40) u74 74),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z759 15),Z4877,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6002 u40 40),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6763 u122 122),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3817,(R Z7331 u122 122),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7367 u52 52),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4965,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R u113 Z2956 113),(R Z6812 u105 105),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4138,(R Z7602 u52 52),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),Z5137,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2275 108),Z6200,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3225 u94 94) u122 122),Z6923,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u88 Z393 88),Z4458,(R Z7733 u98 98),(R u88 Z393 88)⟩,⟨(R Z1364 u31 31),Z5564,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2526 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R (R Z7061 u40 40) u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z646 79),Z4732,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1513 32),(R Z5788 u100 100),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2761,(R Z6666 u105 105),Z2761,Z2761⟩,⟨Z3654,(R Z7217 u98 98),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3958,(R Z7422 u122 122),(R u1 Z43 1)⟩,⟨Z937,Z4990,Z937,Z937⟩,⟨(R Z1999 u40 40),(R Z6079 u105 105),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3037 63),(R (R Z6836 u52 52) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4180,(R (R Z7640 u52 52) u94 94),(R Z270 u22 22)⟩,⟨Z1254,Z5187,Z1254,Z1254⟩,⟨Z2341,(R Z6232 u122 122),Z2341,Z2341⟩,⟨(R u127 Z3256 127),(R Z6964 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4510,(R (R Z7768 u98 98) u122 122),(R (R Z455 u74 74) u105 105)⟩,⟨(R u32 Z1395 32),(R Z5613 u100 100),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u49 Z2547 49),(R Z6536 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R Z7109 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R Z694 u46 46),Z4759,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5863,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u86 Z2797 86),Z6716,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3704,(R (R Z7247 u94 94) u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R (R Z7452 u98 98) u122 122),(R u65 Z118 65)⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),Z5028,(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨Z2060,(R Z6122 u74 74),Z2060,Z2060⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6867 u40 40),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z302 15),Z4354,Z7665,(R u15 Z302 15)⟩,⟨Z1287,(R Z5471 u100 100),Z1287,Z1287⟩,⟨(R u110 Z2389 110),(R Z6306 u94 94),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6985 u40 40) u94 94),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4606,(R (R Z7816 u52 52) u122 122),(R u79 Z539 79)⟩,⟨(R u20 Z1414 20),Z5674,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2623 113),(R Z6574 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R (R (R Z7134 u52 52) u74 74) u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z744 79),Z4847,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,Z5967,Z1788,Z1788⟩,⟨(R u127 Z2841 127),(R (R Z6738 u74 74) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,(R (R Z7291 u52 52) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,Z4086,(R Z7577 u122 122),Z163⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5106,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2105 u42 42),(R (R Z6158 u52 52) u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3154 127),(R Z6893 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4408,(R (R Z7702 u52 52) u94 94),(R u79 Z346 79)⟩,⟨Z1303,Z5528,Z1303,Z1303⟩,⟨Z2454,(R Z6446 u122 122),Z2454,Z2454⟩,⟨Z3341,(R (R Z7019 u40 40) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨(R Z1471 u31 31),(R Z5759 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2700,(R Z6626 u122 122),Z2700,Z2700⟩,⟨Z3614,(R (R Z7172 u74 74) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z763 15),Z4900,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1880,(R Z6007 u105 105),Z1880,Z1880⟩,⟨(R u88 Z2892 88),(R Z6776 u52 52),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3829,(R Z7340 u52 52),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R Z7376 u122 122),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4971,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,Z6054,Z1943,Z1943⟩,⟨(R Z2986 u42 42),(R Z6818 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4150 u100 100),(R (R Z7612 u40 40) u105 105),(R u65 Z232 65)⟩,⟨Z1168,(R Z5154 u100 100),Z1168,Z1168⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6207 u40 40),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3237 63),(R Z6929 u52 52),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z397,Z4468,(R (R Z7741 u40 40) u98 98),Z397⟩,⟨Z1371,Z5579,Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R Z6503 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,(R (R Z7075 u40 40) u74 74),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z657 79),Z4738,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5803,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u22 22),(R (R Z6672 u105 105) u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3665,(R Z7227 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R Z7427 u40 40),(R u65 Z64 65)⟩,⟨Z962,Z5001,Z962,Z962⟩,⟨Z2006,(R Z6092 u52 52),Z2006,Z2006⟩,⟨(R u127 Z3051 127),(R (R Z6841 u40 40) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4188,(R Z7644 u98 98),(R u86 Z276 86)⟩,⟨Z1260,Z5191,Z1260,Z1260⟩,⟨(R u110 Z2377 110),(R Z6250 u94 94),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3260 127),(R Z6970 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z471,(R Z4568 u100 100),(R (R Z7779 u40 40) u52 52),Z471⟩,⟨(R u20 Z1402 20),Z5623,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2551 49),(R (R Z6544 u40 40) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R Z7116 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u110 Z706 110),(R Z4803 u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1724,Z5875,Z1724,Z1724⟩,⟨Z2806,(R Z6721 u98 98),Z2806,Z2806⟩,⟨Z3721,(R Z7255 u98 98),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R Z7461 u40 40),(R u65 Z129 65)⟩,⟨Z1037,Z5051,Z1037,Z1037⟩,⟨Z2070,(R (R Z6128 u74 74) u94 94),Z2070,Z2070⟩,⟨(R u108 Z3114 108),(R (R Z6873 u105 105) u122 122),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4362,(R (R Z7672 u40 40) u122 122),(R u15 Z315 15)⟩,⟨Z1291,Z5482,Z1291,Z1291⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6338 u52 52),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3296 127),(R (R Z6994 u40 40) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4618,(R (R Z7830 u40 40) u52 52),(R u79 Z555 79)⟩,⟨Z1436,Z5679,Z1436,Z1436⟩,⟨(R u113 Z2634 113),(R Z6590 u52 52),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R (R Z7138 u40 40) u74 74),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z748 79),(R Z4864 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z5982,Z1809,Z1809⟩,⟨(R u127 Z2850 127),(R Z6746 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,(R Z7297 u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4100,(R (R Z7582 u94 94) u105 105),(R Z189 u100 100)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z5114,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2203,(R Z6164 u74 74),Z2203,Z2203⟩,⟨(R u127 Z3165 127),(R (R Z6900 u74 74) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z364,Z4418,(R (R Z7709 u52 52) u94 94),Z364⟩,⟨Z1307,(R Z5542 u100 100),Z1307,Z1307⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6456 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3375,(R Z7034 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z609 108),Z4704,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1493,(R Z5765 u100 100),Z1493,Z1493⟩,⟨(R u49 Z2719 49),(R (R Z6632 u40 40) u105 105),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7180,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z767 15),Z4908,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,(R Z6020 u52 52),Z1896,Z1896⟩,⟨(R u88 Z2900 88),Z6781,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3842,(R Z7344 u94 94),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R (R Z7352 u94 94) u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),Z4918,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1907,(R Z6027 u122 122),Z1907,Z1907⟩,⟨Z2906,(R Z6790 u52 52),Z2906,Z2906⟩⟩,⟨⟨Z194,Z4114,(R (R Z7590 u40 40) u98 98),Z194⟩,⟨Z1141,Z5125,Z1141,Z1141⟩,⟨(R u108 Z2224 108),Z6182,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3188,(R Z6910 u40 40),Z3188,Z3188⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4438,(R (R Z7716 u40 40) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5550 u100 100),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u108 Z2498 108),(R Z6482 u52 52),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3393,(R (R Z7042 u74 74) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z619 15),Z4714,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,(R Z5779 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2738 113),(R Z6647 u40 40),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,Z7190,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R Z7395 u52 52),(R u1 Z36 1)⟩,⟨(R u86 Z908 86),Z4978,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u110 Z1959 110),(R Z6063 u98 98),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3018,(R Z6826 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z244,Z4160,(R Z7621 u105 105),Z244⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5160,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2313,(R Z6223 u52 52),Z2313,Z2313⟩,⟨(R u127 Z3249 127),(R Z6936 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4492,(R (R (R Z7751 u40 40) u52 52) u98 98),(R u1 Z408 1)⟩,⟨Z1383,Z5585,Z1383,Z1383⟩,⟨(R u113 Z2535 113),(R (R Z6512 u94 94) u105 105),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,(R (R Z7097 u74 74) u98 98),Z3455,Z3455⟩⟩,⟨⟨Z671,Z4747,Z671,Z671⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5812,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u86 Z2783 86),(R (R Z6707 u52 52) u122 122),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3684,Z7236,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4002,(R (R Z7441 u52 52) u94 94),(R u1 Z90 1)⟩,⟨Z969,(R Z5019 u100 100),Z969,Z969⟩,⟨Z2024,(R Z6100 u122 122),Z2024,Z2024⟩,⟨(R u127 Z3063 127),(R Z6853 u52 52),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4332 u100 100),(R (R Z7651 u98 98) u122 122),(R u86 Z287 86)⟩,⟨Z1268,Z5429,Z1268,Z1268⟩,⟨(R u110 Z2382 110),(R Z6282 u52 52),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3267 63),(R Z6975 u40 40),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4581 u100 100),(R (R Z7795 u52 52) u122 122),(R Z484 u42 42)⟩,⟨(R u32 Z1407 32),Z5648,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2594,(R (R Z6560 u52 52) u98 98),Z2594,Z2594⟩,⟨Z3510,(R (R (R Z7121 u40 40) u74 74) u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z728 15),Z4824,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u42 42),Z5956,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2821 63),(R Z6728 u52 52),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3739,(R Z7269 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4062,(R (R Z7473 u40 40) u122 122),(R u20 Z147 20)⟩,⟨(R Z1048 u22 22),Z5056,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2079 u100 100),(R Z6136 u74 74),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3124,(R Z6885 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),Z4374,(R (R Z7688 u94 94) u98 98),(R u79 Z331 79)⟩,⟨Z1296,(R Z5511 u100 100),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6407 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7002 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z567,Z4640,Z567,Z567⟩,⟨(R (R Z1445 u84 84) u96 96),Z5706,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2684,(R Z6600 u122 122),Z2684,Z2684⟩,⟨Z3572,(R Z7150 u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z753 79),Z4872,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z5992 u98 98),Z1817,Z1817⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6757 u40 40),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3813,(R Z7321 u94 94),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7360 u98 98),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4956 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1920,(R Z6032 u74 74),Z1920,Z1920⟩,⟨(R u49 Z2926 49),(R Z6808 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4130,(R (R Z7596 u98 98) u122 122),(R u1 Z206 1)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5134,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6194 u98 98),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3203 u46 46),Z6919,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u88 Z389 88),Z4452,(R (R Z7730 u52 52) u94 94),(R u88 Z389 88)⟩,⟨Z1341,Z5558,Z1341,Z1341⟩,⟨(R u49 Z2518 49),(R Z6492 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R (R Z7052 u74 74) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z633 15),Z4724,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1506,(R Z5785 u100 100),Z1506,Z1506⟩,⟨(R u113 Z2745 113),(R (R Z6652 u40 40) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7199 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7413 u98 98),(R u1 Z40 1)⟩,⟨(R u20 Z924 20),Z4987,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1977,(R Z6074 u40 40),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R Z6831 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z262,Z4174,(R (R Z7633 u94 94) u98 98),Z262⟩,⟨Z1247,Z5164,Z1247,Z1247⟩,⟨(R u110 Z2329 110),Z6228,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3253 127),(R Z6945 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4502,(R (R Z7757 u98 98) u105 105),(R u1 Z426 1)⟩,⟨Z1392,Z5597,Z1392,Z1392⟩,⟨(R u113 Z2540 113),(R (R Z6530 u94 94) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3462,(R (R Z7106 u74 74) u122 122),Z3462,Z3462⟩⟩,⟨⟨Z685,Z4754,Z685,Z685⟩,⟨Z1659,Z5824,Z1659,Z1659⟩,⟨(R u86 Z2792 86),(R Z6713 u74 74),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3699,(R (R Z7241 u40 40) u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R (R Z7447 u98 98) u105 105),(R u65 Z115 65)⟩,⟨(R u20 Z984 20),Z5025,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2029,(R Z6110 u74 74),Z2029,Z2029⟩,⟨(R Z3094 u44 44),(R Z6862 u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u86 Z293 86),Z4346,(R Z7659 u122 122),(R u86 Z293 86)⟩,⟨Z1283,Z5453,Z1283,Z1283⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6291 u122 122),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6982 u94 94) u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4590,(R (R Z7802 u40 40) u122 122),(R u15 Z518 15)⟩,⟨(R u32 (R u20 Z1411 20) 32),(R Z5669 u100 100),(R u32 (R u20 Z1411 20) 32),(R u32 (R u20 Z1411 20) 32)⟩,⟨(R Z2619 u52 52),(R (R Z6566 u98 98) u122 122),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3521,(R (R Z7129 u74 74) u98 98),Z3521,Z3521⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4839 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨(R u127 Z2834 127),(R Z6732 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3759,(R Z7276 u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z159,Z4074,(R Z7568 u98 98),Z159⟩,⟨(R u86 Z1058 86),Z5102,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2095,(R (R Z6144 u40 40) u74 74),Z2095,Z2095⟩,⟨(R u127 Z3151 127),(R (R Z6890 u74 74) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4392,(R (R Z7695 u94 94) u98 98),(R u79 Z341 79)⟩,⟨Z1300,Z5520,Z1300,Z1300⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6426 u105 105),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,(R Z7013 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z589 u44 44),Z4676,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1464,(R Z5756 u100 100),Z1464,Z1464⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6618 u52 52),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3593,(R (R (R Z7157 u40 40) u74 74) u122 122),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z760 15),Z4894,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z6003 u40 40),Z1871,Z1871⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6767,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3823,(R Z7332 u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,Z7368,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4966,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1930,Z6039,Z1930,Z1930⟩,⟨(R (R Z2961 u105 105) u122 122),(R Z6815 u52 52),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4140,Z7603,(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),(R Z5148 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2278 108),Z6202,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3233 63),Z6924,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z394,Z4460,(R (R Z7738 u52 52) u98 98),Z394⟩,⟨(R Z1366 u31 31),Z5573,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2527 113),(R Z6498 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z7070 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z647 79),Z4733,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1516 32),Z5792,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2764,(R Z6667 u105 105),Z2764,Z2764⟩,⟨Z3656,(R Z7220 u40 40),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R Z7423 u94 94),(R u1 Z44 1)⟩,⟨Z943,(R Z4992 u100 100),Z943,Z943⟩,⟨(R Z2001 u40 40),(R Z6080 u105 105),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3045 127),(R Z6837 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4182,(R Z7641 u94 94),(R Z271 u22 22)⟩,⟨Z1256,Z5188,Z1256,Z1256⟩,⟨(R Z2347 u105 105),Z6234,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3257 127),(R Z6965 u105 105),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z460,(R Z4554 u100 100),(R Z7769 u40 40),Z460⟩,⟨(R u32 (R u20 Z1399 20) 32),(R Z5614 u100 100),(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,⟨(R u49 Z2548 49),(R Z6538 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R Z7110 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R Z695 u46 46),Z4764,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5869,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u86 Z2798 86),Z6718,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3706,(R Z7249 u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,Z7453,(R u65 Z126 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z5032,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨Z2064,(R Z6124 u74 74),Z2064,Z2064⟩,⟨(R u108 Z3105 108),(R (R Z6868 u40 40) u122 122),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z305 15),Z4356,(R (R Z7667 u40 40) u105 105),(R u15 Z305 15)⟩,⟨Z1288,Z5477,Z1288,Z1288⟩,⟨(R u110 Z2390 110),(R Z6307 u94 94),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3291 127),(R (R Z6989 u52 52) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4608,(R Z7817 u122 122),(R u79 Z543 79)⟩,⟨Z1423,Z5676,Z1423,Z1423⟩,⟨(R u113 Z2624 113),(R Z6576 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3539,(R (R Z7135 u74 74) u98 98),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z745 79),(R Z4859 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨(R u127 Z2846 127),(R Z6739 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R Z7292 u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z172,Z4088,(R (R Z7578 u94 94) u98 98),Z172⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5111,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2107 u42 42),(R (R Z6160 u52 52) u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z6894 u40 40) u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z349,Z4412,(R Z7703 u94 94),Z349⟩,⟨Z1304,Z5529,Z1304,Z1304⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6448 u122 122),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3352,(R Z7020 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z600 108),Z4690,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1490,(R Z5760 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2701 49),(R Z6628 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3615,Z7173,Z3615,Z3615⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4903,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1892,(R Z6008 u105 105),Z1892,Z1892⟩,⟨(R u88 Z2895 88),Z6777,(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3830,Z7341,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R (R Z7380 u40 40) u52 52),(R u65 Z30 65)⟩,⟨Z864,Z4974,Z864,Z864⟩,⟨(R u110 Z1952 110),(R Z6058 u94 94),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2988 u42 42),(R Z6819 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4152 u100 100),(R (R Z7615 u40 40) u52 52),(R u65 Z233 65)⟩,⟨Z1181,(R Z5155 u100 100),Z1181,Z1181⟩,⟨(R u108 Z2287 108),(R Z6208 u40 40),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3238 63),Z6930,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4474 u100 100),(R (R Z7745 u52 52) u98 98),(R u88 Z398 88)⟩,⟨Z1375,Z5581,Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R (R Z6506 u40 40) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3439,(R (R Z7079 u52 52) u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z658 79),Z4739,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5805,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2777 u22 22),(R Z6702 u52 52),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3668,(R Z7228 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R Z7431 u52 52),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z5012 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2007,Z6094,Z2007,Z2007⟩,⟨(R u127 Z3056 127),(R (R Z6842 u98 98) u105 105),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4314,(R (R Z7645 u40 40) u98 98),(R u86 Z281 86)⟩,⟨Z1262,Z5192,Z1262,Z1262⟩,⟨(R u110 Z2378 110),(R Z6254 u98 98),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3261 127),(R Z6971 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z480,(R Z4572 u100 100),(R Z7780 u40 40),Z480⟩,⟨(R u20 Z1403 20),Z5624,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2568 113),(R (R Z6546 u98 98) u105 105),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3495,(R (R Z7117 u74 74) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u110 Z712 110),(R Z4816 u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1725,Z5879,Z1725,Z1725⟩,⟨(R u63 Z2808 63),Z6722,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3722,(R (R Z7256 u98 98) u122 122),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R Z7465 u52 52),(R u65 Z130 65)⟩,⟨Z1038,Z5052,Z1038,Z1038⟩,⟨Z2071,(R (R Z6130 u74 74) u98 98),Z2071,Z2071⟩,⟨Z3115,(R Z6881 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z317 15),Z4364,(R (R Z7675 u52 52) u105 105),(R u15 Z317 15)⟩,⟨Z1292,Z5484,Z1292,Z1292⟩,⟨(R u110 Z2394 110),Z6343,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3298 127),(R (R Z6995 u98 98) u105 105),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4620,(R (R (R Z7831 u40 40) u52 52) u122 122),(R u79 Z556 79)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5702,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2635 113),(R Z6592 u52 52),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,(R (R Z7139 u74 74) u105 105),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z749 79),(R Z4865 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),Z5984,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2852 127),(R (R Z6747 u74 74) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3771,Z7299,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4104,(R (R Z7585 u52 52) u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5115,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2204,(R (R Z6166 u74 74) u122 122),Z2204,Z2204⟩,⟨(R u127 Z3166 127),Z6901,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4420,(R Z7710 u94 94),(R Z374 u24 24)⟩,⟨Z1308,(R Z5543 u100 100),Z1308,Z1308⟩,⟨(R u110 (R u108 Z2491 108) 110),Z6460,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨Z3376,(R (R Z7035 u52 52) u122 122),Z3376,Z3376⟩⟩,⟨⟨(R u108 Z610 108),Z4706,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1494 u94 94),(R Z5766 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2727 113),(R (R Z6642 u40 40) u52 52),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R Z7181 u40 40),Z3619,Z3619⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4909,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1897,Z6022,Z1897,Z1897⟩,⟨(R u88 Z2901 88),(R Z6782 u94 94),(R u88 Z2901 88),(R u88 Z2901 88)⟩,⟨Z3845,(R Z7345 u94 94),Z3845,Z3845⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33973 ok33973)
