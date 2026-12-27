import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s28339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 15436529838) (lf 138546787287064) (lf 15436529838) (lf 15436529838)) (node (lf 50033483997203) (lf 1004392886252634124) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 7305712375291212873748) (lf 16846315699) (lf 16846315699))) (node (node (lf 900799099506311300) (lf 107214061174830) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170917) (lf 131948912050220) (lf 12148170917) (lf 12148170917)) (node (lf 8120901657) (lf 1004423675128807474) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 909817291662245924) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 1080981571400237142) (lf 1204243) (lf 1204243)) (node (lf 97926681115943860034904130) (lf 963870381587464246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8657805401) (lf 7453151213295266594824) (lf 8657805401) (lf 8657805401)) (node (lf 17249018097) (lf 945863680867319876) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 1116971880478834704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233316286277107722) (lf 1117004865827668044) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726091) (lf 6567779557548658819084) (lf 15906726091) (lf 15906726091)) (lf 3408193))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 128655344124075) (lf 783712101364776988) (lf 128655344124075) (lf 128655344124075)) (node (lf 48933972369477) (lf 1004400583371014164) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576181) (lf 909808495569223700) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476885643) (lf 1135014320695902262) (lf 11476885643) (lf 11476885643)) (node (lf 12282388631) (lf 119852807864364) (lf 12282388631) (lf 12282388631)) (node (lf 121510733439179) (lf 1004421477447696454) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 1098968476817358884) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1220629) (lf 702640709660016656) (lf 1220629) (lf 1220629)) (node (lf 47834057990151) (lf 112155823800384) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 8707836089169320017990) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 112155286667288) (lf 121506572181645) (lf 121506572181645)) (node (lf 59929625469003) (lf 1135039055815114830) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 9002776796880513089548) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 1116999919636250640) (lf 10000343173) (lf 10000343173)) (node (lf 1958063) (lf 8855337961075482624028) (lf 1958063) (lf 1958063)) (node (lf 51132995510293) (lf 891817740586237988) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 9003074038853966594068) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321394720901) (lf 131954482479168) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550758555) (lf 819750795330633774) (lf 12550758555) (lf 12550758555)) (node (lf 6241869909) (lf 1004423677276291154) (lf 6241869909) (lf 6241869909)) (node (lf 1056891) (lf 8117540263416377835562) (lf 1056891) (lf 1056891))) (node (node (lf 1677910023) (lf 7379508356586416799760) (lf 1677910023) (lf 1677910023)) (node (lf 5973286983) (lf 1135043453861691456) (lf 5973286983) (lf 5973286983)) (node (lf 6778560549) (lf 8707745983091911983112) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 8117540285406610391122) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 102259816349720) (lf 1564827) (lf 1564827)) (node (lf 130306960629963) (lf 122608700391487) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399366860) (lf 8707773006888699510796) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3359063))) (node (node (node (lf 1122439) (lf 878297595318222876) (lf 1122439) (lf 1122439)) (node (lf 102816619602099) (lf 8043744272225569259548) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 1099000915631702052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 7305793448880598712356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731956871) (lf 1135019269370642508) (lf 9731956871) (lf 9731956871)) (node (lf 516143) (lf 918833285265195060) (lf 516143) (lf 516143)) (node (lf 51132995575837) (lf 6051162634893771505672) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 1062947375842918450) (lf 2023615) (lf 2023615))) (node (node (lf 10330573011789929414664) (lf 8855337954478412857360) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 119310502125765) (lf 8855401035659521736776) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892551) (lf 972852293282758664) (lf 1892551) (lf 1892551)) (lf 3457327)) (node (node (lf 10805805200) (lf 112155421147160) (lf 10805805200) (lf 10805805200)) (node (lf 5302181903) (lf 1004410478170505224) (lf 5302181903) (lf 5302181903)) (node (lf 17248952557) (lf 7231862348601457147924) (lf 17248952557) (lf 17248952557)) (lf 3514795)))) (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 7046733833) (lf 1135024762163740696) (lf 7046733833) (lf 7046733833)) (node (lf 102157552558725185994768402) (lf 1004411577950584844) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867123) (lf 7748515297854340235284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 109960827576452) (lf 1080971124630487086) (lf 109960827576452) (lf 109960827576452)) (node (lf 134702322573461) (lf 109956397858860) (lf 134702322573461) (lf 134702322573461)) (node (lf 136354006221000) (lf 1099000916571226162) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 8117513238520078680100) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 1135026965952036954) (lf 5570256915) (lf 5570256915)) (node (lf 97926681115943859833552900) (lf 1116994970222854202) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 8707529810309797806088) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 972885278631592004) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 9298122862643030704144) (lf 51129237020685) (lf 51129237020685)) (node (lf 981896882577490058) (lf 8855419052257054507084) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16846250187) (lf 7748371178268217606156) (lf 16846250187) (lf 16846250187)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 900805692213428252) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045651) (lf 1004418175557320724) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461493) (lf 945837292588253204) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 107214866595898) (lf 1155085) (lf 1155085)) (node (lf 16577388695) (lf 117653516222508) (lf 16577388695) (lf 16577388695)) (node (lf 121510733373595) (lf 1062958376529264710) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 7305793452179133595690) (lf 16980599029) (lf 16980599029))) (node (node (lf 46730922074117) (lf 8043483056850111528976) (lf 46730922074117) (lf 46730922074117)) (node (lf 127008023060679) (lf 119852807864384) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 7748398197666958622728) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 1062958370959196230) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 119852807585816) (lf 270363) (lf 270363)) (node (lf 7315497029) (lf 1135024762163740756) (lf 7315497029) (lf 7315497029)) (node (lf 110016824881924623227781164) (lf 7453367388276404027404) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3293515))) (node (node (node (lf 11074117765) (lf 107214597963800) (lf 11074117765) (lf 11074117765)) (node (lf 1966254) (lf 7896125283639350624284) (lf 1966254) (lf 1966254)) (node (lf 48934106587207) (lf 945860936114782244) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 7453250307880231714852) (lf 16712130775) (lf 16712130775))) (node (node (lf 702640716170477700) (lf 109964249645128) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550840477) (lf 1135002771931004974) (lf 12550840477) (lf 12550840477)) (node (lf 51133398294605) (lf 1004423677678944344) (lf 51133398294605) (lf 51133398294605)) (node (lf 14093889000144529899582) (lf 990885383489945642) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 5838921751) (lf 819734302656217104) (lf 5838921751) (lf 5838921751)) (node (lf 48933166964745) (lf 9150503904843137646664) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 891787499989942280) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 1062964968028962898) (lf 3490079) (lf 3490079))) (node (node (lf 1826959) (lf 117653516058648) (lf 1826959) (lf 1826959)) (node (lf 121509793800333) (lf 134155384815679) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 945832894541742092) (lf 7449960527) (lf 7449960527)) (lf 3359067))) (node (node (node (lf 1237127) (lf 900827138327379996) (lf 1237127) (lf 1237127)) (node (lf 133603213631667) (lf 98961684070444) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882133) (lf 1004418177033715754) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130777) (lf 882795693897973796) (lf 16712130777) (lf 16712130777))) (node (node (lf 783705509597364358) (lf 119859854393422) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 175926223028256) (lf 98961684283444) (lf 175926223028256) (lf 175926223028256)) (node (lf 139103053766861) (lf 7305541231908302716936) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105473) (lf 8117459212916736180292) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 918813494458548240) (lf 3959660571) (lf 3959660571)) (node (lf 118760746303684) (lf 9150666034429723279432) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121098345) (lf 1062924286098735112) (lf 8121098345) (lf 8121098345)) (lf 3227955)) (node (node (lf 1351717) (lf 1080976068271767576) (lf 1351717) (lf 1351717)) (node (lf 647185) (lf 1004413776705437704) (lf 647185) (lf 647185)) (node (lf 7852679251) (lf 7969732111551181389844) (lf 7852679251) (lf 7852679251)) (lf 3260771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1135039055815114776) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 1004423672578670604) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 8707745989688981749780) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5033287691) (lf 107214463991860) (lf 5033287691) (lf 5033287691)) (node (lf 12148056213) (lf 112155421147180) (lf 12148056213) (lf 12148056213)) (node (lf 51133398278219) (lf 1004421477313478724) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 8117540260117842952228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 79169132363792) (lf 12013707411) (lf 12013707411)) (node (lf 125907840311429) (lf 1080966172667183162) (lf 125907840311429) (lf 125907840311429)) (node (lf 942187) (lf 7231862342004387381256) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 9003002007648207601732) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 900805692213133336) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 119852807913550) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8707601870102859120652) (lf 1941613) (lf 1941613)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 878287698908119056) (lf 4630585349) (lf 4630585349)) (node (lf 1351139264859242508) (lf 981870486714056732) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 64327135158293) (lf 1062972117538930708) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498612) (lf 972858890352525332) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 80999653353768227677749252) (lf 1116999922454822970) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2031798) (lf 138546787287084) (lf 2031798) (lf 2031798)) (node (lf 138003407855771) (lf 1004421477716131914) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050869) (lf 891806191687614506) (lf 17249050869) (lf 17249050869))) (node (node (lf 83418980840616371454885892) (lf 918813493921415184) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1035937878814244998) (lf 119852807913536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 8707628889501600137224) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 9002956974950468698186) (lf 3326229) (lf 3326229))) (node (node (lf 10551816850932691550222) (lf 95661806960664) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7315496973) (lf 1117024657037197396) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091621) (lf 8707745985290935238668) (lf 139104396091621) (lf 139104396091621)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 112163272884248) (lf 13221798021) (lf 13221798021)) (node (lf 63225610018867) (lf 85767544750108) (lf 63225610018867) (lf 63225610018867)) (node (lf 12618104419557713788950) (lf 990896932388569124) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 8707628904894762926116) (lf 16577781975) (lf 16577781975))) (node (node (lf 918820095354028164) (lf 1117002671837872200) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12483723420) (lf 95663149400110) (lf 12483723420) (lf 12483723420)) (node (lf 68725718605853) (lf 122610311299164) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 1098971775352242218) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 918813493921579024) (lf 14429642887) (lf 14429642887)) (node (lf 4899512329) (lf 981894675969982536) (lf 4899512329) (lf 4899512329)) (node (lf 1892455) (lf 909801898499457032) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 9003002018643323879512) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 138546787123224) (lf 4362346525) (lf 4362346525)) (node (lf 990904631520952460) (lf 1004384089891045384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 8707836057283482812428) (lf 16175194287) (lf 16175194287)) (lf 3539291))) (node (node (node (lf 1677795335) (lf 981891931620196380) (lf 1677795335) (lf 1677795335)) (node (lf 1089973376620322962) (lf 100061195714604) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5973401625) (lf 122606955855914) (lf 5973401625) (lf 5973401625)) (node (lf 1153058410315284696) (lf 7969885242734605287460) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10035172900632860393480) (lf 138551552344142) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 581699) (lf 963869282075836468) (lf 581699) (lf 581699)) (node (lf 121510666272924) (lf 8117197971152999383048) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658034801) (lf 7748542345840383574084) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 963849490866487312) (lf 10537361547) (lf 10537361547)) (node (lf 118760746303624) (lf 963882476215320652) (lf 118760746303624) (lf 118760746303624)) (node (lf 1925227) (lf 6272559594774731063308) (lf 1925227) (lf 1925227)) (lf 3424565)) (node (node (lf 15302295717) (lf 117653516173336) (lf 15302295717) (lf 15302295717)) (node (lf 925773) (lf 105012488110088) (lf 925773) (lf 925773)) (node (lf 7718199347) (lf 9002749779680795328532) (lf 7718199347) (lf 7718199347)) (lf 3260777)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 85767544471580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 1099000914021089292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676543674628493180980) (lf 891794097059708948) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11476770955) (lf 107214598160438) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 1080976068271767596) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398212635) (lf 1062972120760156228) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558109) (lf 990882084955062308) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013756563) (lf 963849490866044944) (lf 12013756563) (lf 12013756563)) (node (lf 1026930679425286276) (lf 1080973869248479296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 7969732104954111623176) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 8707773038774536716358) (lf 3211529) (lf 3211529))) (node (node (lf 10805813397) (lf 1134992876326060056) (lf 10805813397) (lf 10805813397)) (node (lf 5167996941) (lf 1080981565829988430) (lf 5167996941) (lf 5167996941)) (node (lf 68727060930637) (lf 7453250294686092181516) (lf 68727060930637) (lf 68727060930637)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 107212048023568) (lf 2483200005) (lf 2483200005)) (node (lf 1433771) (lf 7527172387765978988572) (lf 1433771) (lf 1433771)) (node (lf 64327403610181) (lf 860285396368900132) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147495) (lf 8707854076080038838292) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017453136398098436) (lf 13086867520) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11585104751532957843482) (lf 1080983764853276716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029675162) (lf 1062972121162809418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549869) (lf 9002920928561263624234) (lf 16980549869) (lf 16980549869))) (node (node (lf 98966046916740) (lf 1116971880478507024) (lf 98966046916740) (lf 98966046916740)) (node (lf 4899528773) (lf 981902372551442496) (lf 4899528773) (lf 4899528773)) (node (lf 7315693637) (lf 7305793433487435923464) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 8707854105766852788298) (lf 3490073) (lf 3490073))) (node (node (lf 1564833) (lf 98961684070424) (lf 1564833) (lf 1564833)) (node (lf 59929625468941) (lf 9298140915524447191126) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399416036) (lf 9002902897670079692812) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227987))) (node (node (node (lf 4764852231) (lf 119859854393368) (lf 4764852231) (lf 4764852231)) (node (lf 92487031319406406334308386) (lf 981870486714220572) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311441649815) (lf 1062939679261188132) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393833) (lf 7453286336677250744356) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723147) (lf 981896882039767116) (lf 5301723147) (lf 5301723147)) (node (lf 16912908444) (lf 900818886352961588) (lf 16912908444) (lf 16912908444)) (node (lf 8389369933) (lf 129757338239080) (lf 8389369933) (lf 8389369933)) (node (lf 2056415) (lf 9002902918560800620594) (lf 2056415) (lf 2056415))) (node (node (lf 48929945346069) (lf 7527172381168909221904) (lf 48929945346069) (lf 48929945346069)) (node (lf 7047159881) (lf 963880277192114248) (lf 7047159881) (lf 7047159881)) (node (lf 16040911047) (lf 945830695518486536) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 1099008059235991656) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 981894675969933336) (lf 4362346513) (lf 4362346513)) (node (lf 1062970472097415308) (lf 1004396184519131144) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194665) (lf 1062926485121990668) (lf 7584194665) (lf 7584194665)) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 13086752812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64324987412501) (lf 5235015724) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 1004411580500721714) (lf 5973385241) (lf 5973385241)) (node (lf 8389615675) (lf 9002902910864219226148) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 131948912214083) (lf 9731940489) (lf 9731940489)) (node (lf 1630403) (lf 100061195796534) (lf 1630403) (lf 1630403)) (node (lf 138553297830044) (lf 6051198663690790535176) (lf 138553297830044) (lf 138553297830044)) (node (lf 8657969217) (lf 8707773037675025088580) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 1134986279256702992) (lf 14698111123) (lf 14698111123)) (node (lf 50032947060747) (lf 1135019264605536332) (lf 50032947060747) (lf 50032947060747)) (node (lf 8255266891) (lf 666609717644263436) (lf 8255266891) (lf 8255266891)) (lf 3359035)) (node (node (lf 12282355847) (lf 117653516222488) (lf 12282355847) (lf 12282355847)) (node (lf 925713) (lf 1098983321566609416) (lf 925713) (lf 925713)) (node (lf 16443662515) (lf 765693307493105684) (lf 16443662515) (lf 16443662515)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 15436464262) (lf 981902372551442456) (lf 15436464262) (lf 15436464262)) (node (lf 63228026216531) (lf 1004396184787566604) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 7969795161945964691476) (lf 16309182643) (lf 16309182643))) (node (node (lf 900799099506311300) (lf 918841538044854318) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170901) (lf 136347495432236) (lf 12148170901) (lf 12148170901)) (node (lf 136903762043081) (lf 105015306682418) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599003) (lf 8707773020082839044132) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675923) (lf 1135024766928781398) (lf 1543675923) (lf 1543675923)) (node (lf 97926090784102505085681668) (lf 1080963973643927606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1056861) (lf 7748299118475156291592) (lf 1056861) (lf 1056861)) (node (lf 141304157634800) (lf 8707809066472044118084) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1286173) (lf 1134986279256752144) (lf 1286173) (lf 1286173)) (node (lf 129207314784459) (lf 1135019264605585484) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726059) (lf 7231862344203410636812) (lf 15906726059) (lf 15906726059)) (lf 3440961))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 128654538793098) (lf 8043591149838238384156) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327403610195) (lf 1004410478975811604) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 9002920916466635718676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 107214866481210) (lf 13624369291) (lf 13624369291)) (node (lf 16577388723) (lf 131948912164908) (lf 16577388723) (lf 16577388723)) (node (lf 138003542139091) (lf 1004423676470984774) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227553884) (lf 9003074047650059616292) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 46730922074131) (lf 7379400270195359711248) (lf 46730922074131) (lf 46730922074131)) (node (lf 98531217821735768226848834) (lf 1080976068271767616) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892547) (lf 7231889363602151653384) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 990900776652734534) (lf 3244301) (lf 3244301))) (node (node (lf 14832345237) (lf 5234851864) (lf 14832345237) (lf 14832345237)) (node (lf 51132458688525) (lf 981902372551442516) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016382146554406048989228) (lf 7305712370893166362636) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 1135014318145765392) (lf 11074084997) (lf 11074084997)) (node (lf 16040452239) (lf 9298059818845317169180) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045589) (lf 1004411579561197604) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 6567806592340562624548) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787525) (lf 136352529055808) (lf 112709673787525) (lf 112709673787525)) (node (lf 16845856939) (lf 900815587818078254) (lf 16845856939) (lf 16845856939)) (node (lf 6241869901) (lf 122609640210514) (lf 6241869901) (lf 6241869901)) (node (lf 1056887) (lf 972870984980430890) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 810727102998806544) (lf 3691192343) (lf 3691192343)) (node (lf 7047028807) (lf 918844280381472840) (lf 7047028807) (lf 7047028807)) (node (lf 16443613413) (lf 9002893888271801679880) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 8707836095766389784658) (lf 3359007) (lf 3359007))) (node (node (lf 1826971) (lf 109955995140120) (lf 1826971) (lf 1826971)) (node (lf 121509793849485) (lf 122609103093823) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 9002920912068589207564) (lf 1957999) (lf 1957999)) (lf 3408215))) (node (node (node (lf 13355786375) (lf 878301993364799516) (lf 13355786375) (lf 13355786375)) (node (lf 102816485367955) (lf 9150566931048665137180) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 1004410480452206634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417176) (lf 7453367401470543560740) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 11745239183) (lf 5637783619) (lf 11745239183) (lf 11745239183)) (node (lf 1564859) (lf 918833285667848244) (lf 1564859) (lf 1564859)) (node (lf 68725718556701) (lf 6272523563778688778248) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 1098976173398753330) (lf 1958111) (lf 1958111))) (node (node (lf 10330573015638421454856) (lf 9150485859658302554128) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 110514274869385) (lf 9150548940839411433544) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161895) (lf 8707836055084459556872) (lf 7584161895) (lf 7584161895)) (lf 3506479)) (node (node (lf 303139) (lf 112155823800344) (lf 303139) (lf 303139)) (node (lf 647245) (lf 891817738707189768) (lf 647245) (lf 647245)) (node (lf 140753663541484) (lf 7305649324896429572116) (lf 140753663541484) (lf 140753663541484)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3342709) (lf 155655) (lf 155655)) (node (lf 19864518664) (lf 1080983764853276696) (lf 19864518664) (lf 19864518664)) (node (lf 102158438002440724053245970) (lf 1004413776973873164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 7969876226739257507860) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1138699) (lf 1135014320159031342) (lf 1138699) (lf 1138699)) (node (lf 1482917) (lf 109956800512044) (lf 1482917) (lf 1482917)) (node (lf 136354006221000) (lf 1004411581708681284) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250203) (lf 945846088681275428) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 1117024662070427760) (lf 5570453523) (lf 5570453523)) (node (lf 125907840344261) (lf 900822185290563642) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 9002677715489687502856) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 8707836088069808390212) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 8855419019271705673744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053954476615417994) (lf 9298140910026889052236) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16846250155) (lf 7969732107153134878732) (lf 16846250155) (lf 16846250155)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 85767141982236) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 1004421474092253204) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 8707809040083765051412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 24740957888523) (lf 107214866645050) (lf 24740957888523) (lf 24740957888523)) (node (lf 16711606453) (lf 119852807913516) (lf 16711606453) (lf 16711606453)) (node (lf 138003542139035) (lf 1062972120894373958) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599021) (lf 7453367404769078444074) (lf 16980599021) (lf 16980599021))) (node (node (lf 46732801155093) (lf 837748699420786704) (lf 46732801155093) (lf 46732801155093)) (node (lf 118210990497927) (lf 131948912164928) (lf 118210990497927) (lf 118210990497927)) (node (lf 1089999768121016514) (lf 7969759126551875895304) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178773) (lf 1098987168515031110) (lf 3178773) (lf 3178773))) (node (node (lf 270359) (lf 131948911886360) (lf 270359) (lf 270359)) (node (lf 5167947789) (lf 1080983764853276756) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091627) (lf 7969876222341210996748) (lf 139104396091627) (lf 139104396091627)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 107214866432024) (lf 13221601413) (lf 13221601413)) (node (lf 16107552912) (lf 8043699236229295472668) (lf 16107552912) (lf 16107552912)) (node (lf 65426781003847) (lf 1004418176631062564) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 7969759141945038684196) (lf 16712130743) (lf 16712130743))) (node (node (lf 7526974222789667537028) (lf 109964249694280) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16980074677) (lf 7527172397661583638574) (lf 16980074677) (lf 16980074677)) (node (lf 68725718605909) (lf 122610042863704) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 8707854088174666743850) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 9297978747454954586128) (lf 12282159251) (lf 12282159251)) (node (lf 57729259986953) (lf 9298077857433082495048) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 1098993765584797778) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627507527822) (lf 119852807749656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 130305886822541) (lf 860264503768612872) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 9002956940865608237068) (lf 7449731119) (lf 7449731119)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 107212853329948) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 981883680853491756) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106603545) (lf 1004421475568648234) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018101) (lf 8707745998485074772004) (lf 17249018101) (lf 17249018101))) (node (node (lf 1187857) (lf 131948912164899) (lf 1187857) (lf 1187857)) (node (lf 1441222253865320480) (lf 963869282075787316) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 121510733389981) (lf 7453115184498247565320) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067577) (lf 891820485338775620) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 9150503874056812068880) (lf 6107144219) (lf 6107144219)) (node (lf 972888033719779464) (lf 9298239987019668127816) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161865) (lf 1098953083654569992) (lf 7584161865) (lf 7584161865)) (lf 3277107)) (node (node (lf 3557138469) (lf 1117004865827602456) (lf 3557138469) (lf 3557138469)) (node (lf 7583948817) (lf 1004418174752014344) (lf 7583948817) (lf 7583948817)) (node (lf 7852679219) (lf 8117306064141126238228) (lf 7852679219) (lf 7852679219)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 32438747504683) (lf 810733698323677212) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 105012756545548) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 9002893894868871446548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033517067) (lf 963877534721294388) (lf 5033517067) (lf 5033517067)) (node (lf 16443154597) (lf 112155823800364) (lf 16443154597) (lf 16443154597)) (node (lf 67626206978131) (lf 1004423676336767044) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 972867686445547556) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 918813493921251344) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878649893058) (lf 918844280247222336) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 876579) (lf 7305649318299359805448) (lf 876579) (lf 876579)) (node (lf 3293443) (lf 1062957271447568452) (lf 3293443) (lf 3293443))) (node (node (lf 10537361549) (lf 85767544340504) (lf 10537361549) (lf 10537361549)) (node (lf 5167996997) (lf 131948912214094) (lf 5167996997) (lf 5167996997)) (node (lf 62129722712109) (lf 9002749775282748817420) (lf 62129722712109) (lf 62129722712109)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 107212047908880) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1080949679992602652) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 1099000914557960212) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135041812513980596) (lf 8707836061681529323540) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 81000833945388945089052676) (lf 1135014320964337722) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2031796) (lf 981902372551442476) (lf 2031796) (lf 2031796)) (node (lf 138003407790235) (lf 1004423676739420234) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050861) (lf 8707755008982864412714) (lf 17249050861) (lf 17249050861))) (node (node (lf 810733704834072708) (lf 79170072051728) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486466154191170060422) (lf 131948912214080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 7969795155348894924808) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 8707836091368343273546) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 837768490630152216) (lf 1319067) (lf 1319067)) (node (lf 59929625468997) (lf 1135039055815114836) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823949) (lf 9002893890470824935436) (lf 132507057823949) (lf 132507057823949)) (lf 3293521))) (node (node (node (lf 7231862348606289805445) (lf 13086867480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 63225878454323) (lf 963856087936253980) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104419557713690646) (lf 1004423674189283364) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781943) (lf 9002776810074652622884) (lf 16577781943) (lf 16577781943))) (node (node (lf 918820095555379332) (lf 112163272900684) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16912957620) (lf 963865983540953134) (lf 16912957620) (lf 16912957620)) (node (lf 6241820749) (lf 1062972122370768988) (lf 6241820749) (lf 6241820749)) (node (lf 2105535) (lf 9003074050948594499626) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 79170072215568) (lf 14429905047) (lf 14429905047)) (node (lf 57730333745221) (lf 1080973869248528456) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 8707773004689676255240) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 1062968266563846232) (lf 3309861) (lf 3309861))) (node (node (lf 270365) (lf 109956397858840) (lf 270365) (lf 270365)) (node (lf 1062962225558880396) (lf 860277697908342792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943791) (lf 990868890815528972) (lf 16040943791) (lf 16040943791)) (lf 3277149))) (node (node (node (lf 1677860873) (lf 1080971123422527516) (lf 1677860873) (lf 1677860873)) (node (lf 1482805) (lf 102258876825644) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 1062972119015325738) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 8117459195324550135844) (lf 2056315) (lf 2056315))) (node (node (lf 9731956877) (lf 117653516222499) (lf 9731956877) (lf 9731956877)) (node (lf 614467) (lf 981883680853753908) (lf 614467) (lf 614467)) (node (lf 138553297944732) (lf 630578721601978376) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056889) (lf 7969903274725300846660) (lf 1056889) (lf 1056889))) (node (node (lf 12550643867) (lf 981863889644404752) (lf 12550643867) (lf 12550643867)) (node (lf 118760746287240) (lf 981896874993238092) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742795) (lf 7305577262904345001996) (lf 7315742795) (lf 7315742795)) (lf 3424567)) (node (node (lf 15302172804) (lf 119852807864344) (lf 15302172804) (lf 15302172804)) (node (lf 630801) (lf 122604674154504) (lf 630801) (lf 630801)) (node (lf 16577896691) (lf 7453250299084138692628) (lf 16577896691) (lf 16577896691)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 981870486713892892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1089990970752647314) (lf 860277698713649172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187076642734132) (lf 9002902902068126203924) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13624254603) (lf 107214598209590) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1135019264605519916) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1099000917779185732) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 8707854084876131860516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 981863889643962384) (lf 14161240211) (lf 14161240211)) (node (lf 1026932878448541828) (lf 1117002666804314176) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990885) (lf 8117306057544056471560) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 9002920943954426413126) (lf 3293449) (lf 3293449))) (node (node (lf 10805813389) (lf 98959536521240) (lf 10805813389) (lf 10805813389)) (node (lf 51132458688581) (lf 1080983764853276750) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 7969759128750899150860) (lf 68727060930605) (lf 68727060930605)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 107212048072720) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 900805692616146972) (lf 11745452175) (lf 11745452175)) (node (lf 48933972254741) (lf 1004400584444756004) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 9003001981259928535060) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720907) (lf 13086916672) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550824107) (lf 1117012562409111596) (lf 12550824107) (lf 12550824107)) (node (lf 9224371956933029609626) (lf 1098989367538040895) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549853) (lf 7969939289228668715050) (lf 16980549853) (lf 16980549853))) (node (node (lf 810733704834072708) (lf 1134986279256424464) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 48933166964805) (lf 1135024762163740736) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 7748515291257270468616) (lf 7315693605) (lf 7315693605)) (node (lf 3522841) (lf 9003002010946742485066) (lf 3522841) (lf 3522841))) (node (node (lf 1826977) (lf 981883680853491736) (lf 1826977) (lf 1826977)) (node (lf 121509793849541) (lf 9150666042126304673878) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080994218402152652) (lf 7969903243938975268876) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3277139))) (node (node (node (lf 4764917767) (lf 131954482479128) (lf 4764917767) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 1080949679992766492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 1062954526426628132) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122665) (lf 7969795170742057713700) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301723143) (lf 1080976073842098252) (lf 5301723143) (lf 5301723143)) (node (lf 532543) (lf 98961684168756) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 134155384815720) (lf 6241755165) (lf 6241755165)) (node (lf 2056383) (lf 8117477217419641045042) (lf 2056383) (lf 2056383))) (node (node (lf 48929945329673) (lf 900799095546380304) (lf 48929945329673) (lf 48929945329673)) (node (lf 5973286921) (lf 981894675970031688) (lf 5973286921) (lf 5973286921)) (node (lf 1958119) (lf 8707809033486695284744) (lf 1958119) (lf 1958119)) (lf 3326251)) (node (node (lf 270353) (lf 1080973869248479256) (lf 270353) (lf 270353)) (node (lf 5302214727) (lf 860285394489851912) (lf 5302214727) (lf 5302214727)) (node (lf 8657969257) (lf 1098955282677825548) (lf 8657969257) (lf 8657969257)) (lf 3408225))) (node (node (node (lf 110510650499207) (lf 109964249595948) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987297813) (lf 5637668908) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426865689) (lf 1004413779524010034) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255266907) (lf 7748542328248197529636) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805715085) (lf 131954482479188) (lf 10805715085) (lf 10805715085)) (node (lf 1663171) (lf 1135007169977516086) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 6272559592575707807752) (lf 1827035) (lf 1827035)) (node (lf 1056833) (lf 9002920942854914785348) (lf 1056833) (lf 1056833))) (node (node (lf 12550627467) (lf 963849490866536464) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 963882476215369804) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 8707529812508821061644) (lf 7181262891) (lf 7181262891)) (lf 3391803)) (node (node (lf 15503646895) (lf 119852807913496) (lf 15503646895) (lf 15503646895)) (node (lf 12396716463577138528272) (lf 1099000913752653832) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577880275) (lf 8707628896098669903892) (lf 16577880275) (lf 16577880275)) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 155653) (lf 155653)) (node (lf 15436529798) (lf 1080981565829988376) (lf 15436529798) (lf 15436529798)) (node (lf 50033618214931) (lf 1004400582834143244) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 801722104512135188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 109960357789828) (lf 107214061289518) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170917) (lf 138546787123244) (lf 12148170917) (lf 12148170917)) (node (lf 14564376776) (lf 122607492726834) (lf 14564376776) (lf 14564376776)) (node (lf 16980598971) (lf 9002920925262728740900) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 1080983770423492698) (lf 3422724115) (lf 3422724115)) (node (lf 97926681079912863791333380) (lf 102260219052090) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761889) (lf 8117233999950018412552) (lf 761889) (lf 761889)) (node (lf 3162371) (lf 9002956971651933814852) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 8855401004873196158992) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410282221707) (lf 8855401037858544992332) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 7305649320498383061004) (lf 16040943819) (lf 16040943819)) (lf 3473729))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 128655344099466) (lf 8855247889082935050268) (lf 128655344099466) (lf 128655344099466)) (node (lf 48933972369429) (lf 1004411578487455764) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028021) (lf 7969939277134040809492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624500363) (lf 900827140340645946) (lf 13624500363) (lf 13624500363)) (node (lf 1499287) (lf 136347495546924) (lf 1499287) (lf 1499287)) (node (lf 121510733439131) (lf 108864469794886) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824900700) (lf 7453286339975785627690) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 29139004497941) (lf 7526974222785304559632) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217785703672605851654) (lf 5637783616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 7305676339897124077576) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 8707854103567829532742) (lf 3293453) (lf 3293453))) (node (node (lf 14832345229) (lf 5637505048) (lf 14832345229) (lf 14832345229)) (node (lf 59928551710733) (lf 1080981565829988436) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630434348) (lf 801717706465624076) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 107212852920344) (lf 13221568645) (lf 13221568645)) (node (lf 16174669969) (lf 918820091125661724) (lf 16174669969) (lf 16174669969)) (node (lf 64327135043605) (lf 909832139095752740) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 7231889378995314442276) (lf 16712130803) (lf 16712130803))) (node (node (lf 112710479126669) (lf 138551552344128) (lf 112710479126669) (lf 112710479126669)) (node (lf 16845856923) (lf 95663149285422) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 1062972121699680338) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 8707836073776157229098) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 810727103401459728) (lf 5838675991) (lf 5838675991)) (node (lf 4899528713) (lf 918844280784126024) (lf 4899528713) (lf 4899528713)) (node (lf 15906676933) (lf 7969885227341442498568) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 9002984000946279481426) (lf 3408159) (lf 3408159))) (node (node (lf 1237135) (lf 5235015704) (lf 1237135) (lf 1237135)) (node (lf 130305886871693) (lf 122609640030271) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211023) (lf 7969939272735994298380) (lf 7584211023) (lf 7584211023)) (lf 3424599))) (node (node (node (lf 1171591) (lf 878304192388087836) (lf 1171591) (lf 1171591)) (node (lf 133603213615283) (lf 9298140883638609985564) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777753) (lf 1004411579963850794) (lf 1777753) (lf 1777753)) (node (lf 13872528070710125199448) (lf 7748515306650433257508) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 11745222795) (lf 13086916686) (lf 11745222795) (lf 11745222795)) (node (lf 1564855) (lf 8043699249423435006004) (lf 1564855) (lf 1564855)) (node (lf 68725718491165) (lf 6567671468958578475016) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 7748524331441874059332) (lf 1958079) (lf 1958079))) (node (node (lf 10330573015638421438472) (lf 9298059812248247402512) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 119310502125705) (lf 8855419050058031251528) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032807) (lf 8707854069482969071624) (lf 8121032807) (lf 8121032807)) (lf 3522863)) (node (node (lf 352291) (lf 963882476215304216) (lf 352291) (lf 352291)) (node (lf 647241) (lf 1004411577682149384) (lf 647241) (lf 647241)) (node (lf 1990771) (lf 7453223277486374420500) (lf 1990771) (lf 1990771)) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 19865075748) (lf 1135026961187029016) (lf 19865075748) (lf 19865075748)) (node (lf 102158438020455122562727954) (lf 1004418175020449804) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 8117450179329202356244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 878304193998700596) (lf 2885787659) (lf 2885787659)) (node (lf 1482901) (lf 1080973869248479276) (lf 1482901) (lf 1482901)) (node (lf 16644776136) (lf 1004413780731969604) (lf 16644776136) (lf 16644776136)) (node (lf 16846250171) (lf 8707809048879858073636) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 1135043458626453624) (lf 10134659219) (lf 10134659219)) (node (lf 112713432342661) (lf 102260219166778) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 6272631650169745866760) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 9002983993249698086980) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875818004) (lf 9298140877041540218896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8634058123378647646346) (lf 9150666036628746534988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 8117306059743079727116) (lf 15772246187) (lf 15772246187)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 85767544635420) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158341) (lf 1004423673115541524) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 9002956945263654748180) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 24740957921293) (lf 963877535123947578) (lf 24740957921293) (lf 24740957921293)) (node (lf 1491124) (lf 131948912214060) (lf 1491124) (lf 1491124)) (node (lf 138003407855819) (lf 1099000917913403462) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599005) (lf 882798992432857130) (lf 16980599005) (lf 16980599005))) (node (node (lf 83417800140907063963435012) (lf 79169132527632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1035945575462789314) (lf 138546787237952) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 8117333079141820743688) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 7969939306820854759498) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 136347495268376) (lf 221207) (lf 221207)) (node (lf 7315628109) (lf 1117012562409111636) (lf 7315628109) (lf 7315628109)) (node (lf 132507057873101) (lf 8117450174931155845132) (lf 132507057873101) (lf 132507057873101)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 13086752792) (lf 11074183301) (lf 11074183301)) (node (lf 16107552912) (lf 8855355975473992138780) (lf 16107552912) (lf 16107552912)) (node (lf 47834326425623) (lf 972882533879054372) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 8117333094534983532580) (lf 16577880279) (lf 16577880279))) (node (node (lf 918813498284261508) (lf 963880284506996808) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16980074653) (lf 900815588220796974) (lf 16980074653) (lf 16980074653)) (node (lf 51133398294557) (lf 1062972122102333528) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 9003001993354556440618) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 837748701165731856) (lf 14429642899) (lf 14429642899)) (node (lf 5973286981) (lf 109956800561224) (lf 5973286981) (lf 5973286981)) (node (lf 15369543845) (lf 9002902895471056437256) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 990910672257384536) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 131948912050200) (lf 1318945) (lf 1318945)) (node (lf 130306960629901) (lf 1004379691844468744) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194347) (lf 8117540246923703418892) (lf 16175194347) (lf 16175194347)) (lf 3440987))) (node (node (node (lf 1630343) (lf 107212853379100) (lf 1630343) (lf 1630343)) (node (lf 1089971177462849682) (lf 1080962874132037676) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5973401673) (lf 1004423674591936554) (lf 5973401673) (lf 5973401673)) (node (lf 16712114393) (lf 9002893903664964468772) (lf 16712114393) (lf 16712114393))) (node (node (lf 9346855575561) (lf 131954482479182) (lf 9346855575561) (lf 9346855575561)) (node (lf 1441222253865320480) (lf 981883680853704756) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139103053652125) (lf 7748263089678137262088) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056893) (lf 8707755023276515573828) (lf 1056893) (lf 1056893))) (node (node (lf 6107389979) (lf 9298077826646756917264) (lf 6107389979) (lf 6107389979)) (node (lf 110514207752328) (lf 9298276015816687157320) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121032777) (lf 9003074032256896827400) (lf 8121032777) (lf 8121032777)) (lf 3309875)) (node (node (lf 88255274414894044026257412) (lf 1135019264605519896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 630857) (lf 1004421473286946824) (lf 630857) (lf 630857)) (node (lf 7986896979) (lf 738671709728833556) (lf 7986896979) (lf 7986896979)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 58827026571307) (lf 85766202294300) (lf 58827026571307) (lf 58827026571307)) (node (lf 1089990970954113218) (lf 122604942589964) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 7748524305053594992660) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9597722763) (lf 878304194132918326) (lf 9597722763) (lf 9597722763)) (node (lf 16443154581) (lf 963882476215304236) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278171) (lf 107764958167108) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084829) (lf 8707836070477622345764) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12013723795) (lf 79170071887888) (lf 12013723795) (lf 12013723795)) (node (lf 918844288368394372) (lf 109956397858880) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106994141370981130044981282) (lf 7453223270889304653832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1098986069003403332) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 981870486713761816) (lf 121506572230797) (lf 121506572230797)) (node (lf 6241755211) (lf 136347495596110) (lf 6241755211) (lf 6241755211)) (node (lf 68726792478765) (lf 7231889365801174908940) (lf 68726792478765) (lf 68726792478765)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 900799095143424016) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 1116978477548437532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672078421) (lf 860280998322323492) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135043461982748852) (lf 9002983966861419020308) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 81000834017446539126980612) (lf 109964249595968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1531963) (lf 1080981565829988396) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 111063493050442) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 909820590197129258) (lf 17249050845) (lf 17249050845))) (node (node (lf 85771907383428) (lf 79170474704912) (lf 85771907383428) (lf 85771907383428)) (node (lf 1035945575395639430) (lf 136347495596096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 8707664918298619166728) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 9002983996548232970314) (lf 3408153) (lf 3408153))) (node (node (lf 1319063) (lf 98960341893144) (lf 1319063) (lf 1319063)) (node (lf 51132458639373) (lf 1135043453861691476) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091597) (lf 891789699013197836) (lf 139104396091597) (lf 139104396091597)) (lf 3342673))) (node (node (node (lf 1105927) (lf 13086916632) (lf 1105927) (lf 1105927)) (node (lf 63225610002451) (lf 981870486714171420) (lf 63225610002451) (lf 63225610002451)) (node (lf 119311441748167) (lf 105014367158308) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7231925407792333471780) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 112155823800355) (lf 3154255887) (lf 3154255887)) (node (lf 138550948823196) (lf 1080959575597416494) (lf 138550948823196) (lf 138550948823196)) (node (lf 8389369941) (lf 1099000919389798492) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 7748515314347014651954) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 79170474868752) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933166948361) (lf 1117002666804363336) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 9002920909869565952008) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 1062970465587101788) (lf 3326245) (lf 3326245))) (node (node (lf 4362346521) (lf 109956800512024) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464460) (lf 1004392885984198664) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 8707854071681992327180) (lf 16040911023) (lf 16040911023)) (lf 3293533))) (node (node (node (lf 4899086345) (lf 1116999920441557020) (lf 4899086345) (lf 4899086345)) (node (lf 29140480991253) (lf 109955995140140) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 1099000916034355242) (lf 5973385289) (lf 5973385289)) (node (lf 8389615731) (lf 891802893152731172) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956873) (lf 117660831105108) (lf 9731956873) (lf 9731956873)) (node (lf 680003) (lf 1080962874132299828) (lf 680003) (lf 680003)) (node (lf 1135028616763637916) (lf 8707493781512778776584) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658034753) (lf 8117477227315245695044) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 1080943082922950672) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 1080976068271784012) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 7748299120674179547148) (lf 7315742763) (lf 7315742763)) (lf 3473719)) (node (node (lf 125356406513796) (lf 131948912164888) (lf 125356406513796) (lf 125356406513796)) (node (lf 925769) (lf 1062954524547579912) (lf 925769) (lf 925769)) (node (lf 16846332147) (lf 7969759133148945661972) (lf 16846332147) (lf 16846332147)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 1080949679992438812) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 1004392886789505044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 7748542319452104507412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 981891933365026870) (lf 11476787339) (lf 11476787339)) (node (lf 1396180759832092694) (lf 5637783596) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 12765696388745191374874) (lf 1004413780866187334) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419804) (lf 9003001990056021557284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 1116971880478343184) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 1135017065582231616) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 738665112659066888) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 9002956972751445442630) (lf 3326217) (lf 3326217))) (node (node (lf 14832378013) (lf 4295327768) (lf 14832378013) (lf 14832378013)) (node (lf 59928551710789) (lf 1135026961187029070) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 8117333081340843999244) (lf 62129722466349) (lf 62129722466349)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 981891930814890000) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 900805693018800156) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610133) (lf 882810541331480612) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 1062930883168501780) (lf 8121147447) (lf 8121147447))) (node (node (lf 112709673787531) (lf 117660831105088) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824091) (lf 1135026961187029036) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956382669815962) (lf 1099000918181838922) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484317) (lf 945849387216158762) (lf 16980484317) (lf 16980484317))) (node (node (lf 98966516703364) (lf 7527055287578597376016) (lf 98966516703364) (lf 98966516703364)) (node (lf 57729259987013) (lf 1080983764853276736) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 1062960569982451786) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 100059853537304) (lf 1269911) (lf 1269911)) (node (lf 130305886871749) (lf 122605479125012) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399416012) (lf 8117477196528920117260) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3293523))) (node (node (node (lf 9597689991) (lf 136352529055768) (lf 9597689991) (lf 9597689991)) (node (lf 92487031319405306755432466) (lf 1116978477548601372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 1062972118612672548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 801730900605157412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301985295) (lf 1117004870861127756) (lf 5301985295) (lf 5301985295)) (node (lf 516155) (lf 963869282075672628) (lf 516155) (lf 516155)) (node (lf 8389369885) (lf 1099008066416705644) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 9002983983354093436978) (lf 2023663) (lf 2023663))) (node (node (lf 84628054144109948558278664) (lf 900799095949033488) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7047028745) (lf 1080973869248577608) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 9002956938666584981512) (lf 16577781959) (lf 16577781959)) (lf 3457325)) (node (node (lf 532513) (lf 1117002666804314136) (lf 532513) (lf 532513)) (node (lf 7449731147) (lf 1004400582565707784) (lf 7449731147) (lf 7449731147)) (node (lf 13577380161132323242088) (lf 9003074034455920082956) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3440993))) (node (node (node (lf 110510650499205) (lf 112163272884268) (lf 110510650499205) (lf 110510650499205)) (node (lf 1387172460461588500) (lf 117653516058668) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901705) (lf 1004418177570586674) (lf 8120901705) (lf 8120901705)) (node (lf 8255135803) (lf 7969903257133114802212) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715081) (lf 136352529055828) (lf 10805715081) (lf 10805715081)) (node (lf 1728707) (lf 100061195911222) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 6567707497755597504520) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 7969939303522319876164) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111115) (lf 981863889644453904) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 981896874993287244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960235) (lf 9002677717688710758412) (lf 16040960235) (lf 16040960235)) (lf 3350935)) (node (node (lf 15503646855) (lf 131948912214040) (lf 15503646855) (lf 15503646855)) (node (lf 1728595) (lf 1004384090159480844) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 9002776801278559600660) (lf 16577880243) (lf 16577880243)) (lf 3342701))))) (node (node (node (node (node (lf 548869) (lf 3277173) (lf 548869) (lf 548869)) (node (lf 126456052433030) (lf 1117010363385823256) (lf 126456052433030) (lf 126456052433030)) (node (lf 102158438020456222141603906) (lf 1004410478438940684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 7305793440084505690132) (lf 2007157) (lf 2007157))) (node (node (lf 109960827576454) (lf 107214061338670) (lf 109960827576454) (lf 109960827576454)) (node (lf 99517816152213) (lf 918844280247222316) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644776150) (lf 1062972119552196658) (lf 16644776150) (lf 16644776150)) (node (lf 16846315739) (lf 7969939285930133831716) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 1117012567442522202) (lf 5570207763) (lf 5570207763)) (node (lf 97926681115941660810297348) (lf 1080966172667019322) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585337443753328672) (lf 666607518621007880) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3187075) (lf 8117540277710028996676) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069845) (lf 9150548910053085855760) (lf 51129237069845) (lf 51129237069845)) (node (lf 1053962173263995074) (lf 9150548943038434689100) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040943787) (lf 7453223273088327909388) (lf 16040943787) (lf 16040943787)) (lf 3506497))) (node (node (node (lf 873778601320824964) (lf 3383707) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1053944579064422538) (lf 819740898383806492) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995625029) (lf 1004413777510744084) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205941) (lf 8117513229723985657876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7453250302387237781643) (lf 918841538850160698) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2023607) (lf 138546787237932) (lf 2023607) (lf 2023607)) (node (lf 138003542139083) (lf 122608834904134) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 801734199140040746) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46731190542357) (lf 702640712344371216) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821732469624815622) (lf 117653516173376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 7453250292487068925960) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 9003002008747719229510) (lf 3326221) (lf 3326221))) (node (node (lf 8117288054694580748428) (lf 117653515894808) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6241755205) (lf 1117010363385823316) (lf 6241755205) (lf 6241755205)) (node (lf 110016824868412175078228012) (lf 7305793435686459179020) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3260747))) (node (node (node (lf 10000375941) (lf 107214463729688) (lf 10000375941) (lf 10000375941)) (node (lf 1425552) (lf 918820091528314908) (lf 1425552) (lf 1425552)) (node (lf 1761367) (lf 1004413778584485924) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7305676355290286866468) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479093893) (lf 918844280247222307) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227823600260169882) (lf 1116988373153087534) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869853) (lf 1099000918718709842) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 9002983978956046925866) (lf 974959) (lf 974959))) (node (node (lf 5838659603) (lf 8043591143241168617488) (lf 5838659603) (lf 5838659603)) (node (lf 57730333745223) (lf 8855355999663247949896) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 8117459179931387346952) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 9003002015344788996178) (lf 3440927) (lf 3440927))) (node (node (lf 1564815) (lf 5637668888) (lf 1564815) (lf 1564815)) (node (lf 130306960629957) (lf 14966128703) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 8117513225325939146764) (lf 7584210991) (lf 7584210991)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 107212853215260) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 95661806960684) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401685) (lf 1004413778987139114) (lf 5973401685) (lf 5973401685)) (node (lf 16712130805) (lf 7969876235535350530084) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745222791) (lf 117660831105102) (lf 11745222791) (lf 11745222791)) (node (lf 1564847) (lf 8855355988668131672116) (lf 1564847) (lf 1564847)) (node (lf 105181121517887267174711324) (lf 7231754255613330292744) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445859000902036996286) (lf 7969885260326791331908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 918813494055895056) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 9298140907827865796680) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274569) (lf 9003001974662858768392) (lf 7047274569) (lf 7047274569)) (lf 3162419)) (node (node (lf 417827) (lf 981896874993221656) (lf 417827) (lf 417827)) (node (lf 925775) (lf 909832137216704520) (lf 925775) (lf 925775)) (node (lf 8255348851) (lf 7748371182666264117268) (lf 8255348851) (lf 8255348851)) (lf 3228003)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 19865075720) (lf 1117024657037197336) (lf 19865075720) (lf 19865075720)) (node (lf 133605361377491) (lf 1004421473555382284) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 882786897804951572) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033271307) (lf 900827139937992756) (lf 5033271307) (lf 5033271307)) (node (lf 2007221) (lf 1135017065582231596) (lf 2007221) (lf 2007221)) (node (lf 1794139) (lf 1004418178778546244) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 9002956954059747770404) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 79167790186512) (lf 10403094675) (lf 10403094675)) (node (lf 125907571875973) (lf 981886979388588090) (lf 125907571875973) (lf 125907571875973)) (node (lf 942183) (lf 6567779555349635563528) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 8707854102468317904964) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875817996) (lf 85766202163224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1053962173196812426) (lf 117653516222542) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 738667311682322444) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 963856087936139292) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 122605479460884) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863540) (lf 8117540251321749930004) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 42334217805837) (lf 981891933633462330) (lf 42334217805837) (lf 42334217805837)) (node (lf 16644489396) (lf 136347495596076) (lf 16644489396) (lf 16644489396)) (node (lf 120410684874907) (lf 1004418179181199434) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 8707746001783609655338) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840614172431630340) (lf 900799095143497744) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 963880284776317062) (lf 117653516222528) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 765686710423339016) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 8117513259410799607882) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 138546786959384) (lf 188431) (lf 188431)) (node (lf 6241755149) (lf 1135026961187029076) (lf 6241755149) (lf 6241755149)) (node (lf 139104127639757) (lf 882782499758440460) (lf 139104127639757) (lf 139104127639757)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 109964249595928) (lf 13221666949) (lf 13221666949)) (node (lf 1966224) (lf 9298077833243826683932) (lf 1966224) (lf 1966224)) (node (lf 12618104419557713788998) (lf 1004421475165995044) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577880247) (lf 765702103586127908) (lf 16577880247) (lf 16577880247))) (node (node (lf 918820095555379338) (lf 1080973874818842696) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16980025501) (lf 918829986730311726) (lf 16980025501) (lf 16980025501)) (node (lf 51133398229021) (lf 1099000919121363032) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 1062942977796407338) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 900799095143661584) (lf 12282159239) (lf 12282159239)) (node (lf 7047028805) (lf 963880277192065096) (lf 7047028805) (lf 7047028805)) (node (lf 1099008066820014244) (lf 7969903241739952013320) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227941) (lf 8707854113463434182744) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 136347495432216) (lf 2214830105) (lf 2214830105)) (node (lf 1062970472097464516) (lf 860268901815189512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 972854492306014220) (lf 16175194343) (lf 16175194343)) (lf 3490139))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 1089973376486105234) (lf 100059853537324) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8120901719) (lf 105014769811498) (lf 8120901719) (lf 8120901719)) (node (lf 17249018073) (lf 7453376408669798318116) (lf 17249018073) (lf 17249018073))) (node (node (lf 1140957193) (lf 136352529055822) (lf 1140957193) (lf 1140957193)) (node (lf 565315) (lf 1080962874132250676) (lf 565315) (lf 565315)) (node (lf 138553297944780) (lf 7969624018563054534664) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658067521) (lf 9002902928456405270596) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 79170474983440) (lf 10537361555) (lf 10537361555)) (node (lf 972888033719779464) (lf 112155823816780) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807751488355205487820872) (lf 6051198665889813790732) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326259)) (node (node (lf 12080947332) (lf 5637783576) (lf 12080947332) (lf 12080947332)) (node (lf 7583932489) (lf 1004423672310235144) (lf 7583932489) (lf 7583932489)) (node (lf 8255332403) (lf 8707601874500905631764) (lf 8255332403) (lf 8255332403)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 85767141818396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981902380672499858) (lf 1062972117002059788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434528969722038816768052) (lf 8117459186528457113620) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403029131) (lf 107214598045750) (lf 10403029131) (lf 10403029131)) (node (lf 16443154597) (lf 981896874993221676) (lf 16443154597) (lf 16443154597)) (node (lf 67626206978123) (lf 122608700686404) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558125) (lf 9002983975657512042532) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 79170474541072) (lf 14161207443) (lf 14161207443)) (node (lf 8412634141899923931268) (lf 109956800512064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 7748371176069194350600) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 9003074065242245660740) (lf 3326211) (lf 3326211))) (node (node (lf 14832345243) (lf 1080949679992307736) (lf 14832345243) (lf 14832345243)) (node (lf 7315497035) (lf 138546787287118) (lf 7315497035) (lf 7315497035)) (node (lf 62129722662957) (lf 7305676342096147333132) (lf 62129722662957) (lf 62129722662957)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 900827137522073616) (lf 4630618117) (lf 4630618117)) (node (lf 1360147564766552078) (lf 1134992876326354972) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 51133264076821) (lf 1004396186398179364) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147507) (lf 990873288862040084) (lf 8121147507) (lf 8121147507))) (node (node (lf 81000834017453136196747268) (lf 112163272884288) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11585104751532957909018) (lf 1117010363385823276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8191345281055680184474) (lf 122609103339594) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 8707773023381373927466) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98966516703378) (lf 1080943082922672144) (lf 98966516703378) (lf 98966516703378)) (node (lf 1646665) (lf 138546787287104) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 9002812823478508863496) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 990902975675990090) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 918833285130780696) (lf 1319055) (lf 1319055)) (node (lf 59928551661581) (lf 9150566962934502342742) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 8707754992490189996044) (lf 139104127590605) (lf 139104127590605)) (lf 3162451))) (node (node (node (lf 4764803079) (lf 117660831105048) (lf 4764803079) (lf 4764803079)) (node (lf 63225878437907) (lf 1080949679992717340) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441748119) (lf 122606553202724) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 7305712384087305895972) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 112163272949836) (lf 5301739535) (lf 5301739535)) (node (lf 16912957596) (lf 9298140893534214635566) (lf 16912957596) (lf 16912957596)) (node (lf 6241820701) (lf 129755190755432) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 9002893911361545863218) (lf 2056431) (lf 2056431))) (node (node (lf 13745439023113) (lf 1134986279256588304) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259970569) (lf 1135017065582280776) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 8117513223126915891208) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 1098999263142936668) (lf 3424553) (lf 3424553))) (node (node (lf 270361) (lf 963880277192015896) (lf 270361) (lf 270361)) (node (lf 8707854107422429315212) (lf 860280996443275272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 9003001976861882023948) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 4899151881) (lf 1135014318951071772) (lf 4899151881) (lf 4899151881)) (node (lf 64324987412517) (lf 112155286831148) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901717) (lf 1004410480989077554) (lf 8120901717) (lf 8120901717)) (node (lf 8389615707) (lf 8707755005684329529380) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520417976457) (lf 119859854393428) (lf 88520417976457) (lf 88520417976457)) (node (lf 1614019) (lf 7527109351664846848054) (lf 1614019) (lf 1614019)) (node (lf 1135028616763637916) (lf 9002641686692668473352) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056881) (lf 909834883848290372) (lf 1056881) (lf 1056881))) (node (node (lf 12550627475) (lf 1116971880478785552) (lf 12550627475) (lf 12550627475)) (node (lf 50033081294923) (lf 1117004865827618892) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960523) (lf 8117234002149041668108) (lf 7449960523) (lf 7449960523)) (lf 3506487)) (node (node (lf 125356406513796) (lf 138546787237912) (lf 125356406513796) (lf 125356406513796)) (node (lf 598033) (lf 1062972116733624328) (lf 598033) (lf 598033)) (node (lf 16443662547) (lf 8117333085738890510356) (lf 16443662547) (lf 16443662547)) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 102266259726474) (lf 1134992876326191132) (lf 102266259726474) (lf 102266259726474)) (node (lf 51133264076883) (lf 1004396185324437524) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641320629) (lf 8117477200926966628372) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624270987) (lf 1080971125167358006) (lf 13624270987) (lf 13624270987)) (node (lf 1499315) (lf 117653516173356) (lf 1499315) (lf 1499315)) (node (lf 12765696388745191309338) (lf 1004418178912763974) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020102025499227619436) (lf 1062939679261524004) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7748434236364146507923) (lf 1134986279256260624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47833655336967) (lf 112155421147200) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 972886378143219782) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 109955994976280) (lf 10537312397) (lf 10537312397)) (node (lf 42336231399437) (lf 1117024657037197390) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 765688909446594572) (lf 68726792233005) (lf 68726792233005)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 1080971122617221136) (lf 9463472261) (lf 9463472261)) (node (lf 1433743) (lf 8043681221830785957916) (lf 1433743) (lf 1433743)) (node (lf 64327672045637) (lf 1004410480049553444) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896951) (lf 1098959680724336660) (lf 7986896951) (lf 7986896951))) (node (node (lf 112710479093899) (lf 119859854393408) (lf 112710479093899) (lf 112710479093899)) (node (lf 16845856947) (lf 1117024657037197356) (lf 16845856947) (lf 16845856947)) (node (lf 1810525) (lf 1004421478253002834) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 8707809052178392956970) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237015) (lf 783705505234534416) (lf 1237015) (lf 1237015)) (node (lf 40136939708425) (lf 1135039055815114816) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 882780300735184904) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 1098989367538286666) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 100061195714584) (lf 1269903) (lf 1269903)) (node (lf 112713566560397) (lf 122606552866852) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 909804097522712588) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342675))) (node (node (node (lf 10134560903) (lf 138551552344088) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319406406267060242) (lf 1134992876326518812) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571222) (lf 1098983323445657636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515480) (lf 8707664933691781955620) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 9731956875) (lf 1135019264605519907) (lf 9731956875) (lf 9731956875)) (node (lf 516151) (lf 900818886755680308) (lf 516151) (lf 516151)) (node (lf 68725718556749) (lf 5460866824533992112136) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023647) (lf 990889781536456754) (lf 2023647) (lf 2023647))) (node (node (lf 10330573015638421454868) (lf 8043681215233716191248) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 57730333745161) (lf 1117002666804412488) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023655) (lf 8117540244724680163336) (lf 2023655) (lf 2023655)) (lf 3359023)) (node (node (lf 10805813393) (lf 1135017065582231576) (lf 10805813393) (lf 10805813393)) (node (lf 7449731143) (lf 882810539452432392) (lf 7449731143) (lf 7449731143)) (node (lf 16175194349) (lf 6272631656766815633428) (lf 16175194349) (lf 16175194349)) (lf 3490145))) (node (node (node (lf 79174032212100) (lf 13086916652) (lf 79174032212100) (lf 79174032212100)) (node (lf 1482931) (lf 119852807749676) (lf 1482931) (lf 1482931)) (node (lf 5973286937) (lf 1004421476105519154) (lf 5973286937) (lf 5973286937)) (node (lf 16980599027) (lf 8117477209723059650596) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 138551552344148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1613893) (lf 1135007169977630774) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 7231790284410349322248) (lf 761945) (lf 761945)) (node (lf 17249050865) (lf 8117513256112264724548) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698373275) (lf 1080943082922999824) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 1080976068271833164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 6272631652368769122316) (lf 16846266603) (lf 16846266603)) (lf 3375425)) (node (node (lf 12215238790) (lf 136347495596056) (lf 12215238790) (lf 12215238790)) (node (lf 50033618231379) (lf 860277698176778252) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 7231925398996240449556) (lf 16846315731) (lf 16846315731)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p28339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12d627d84b486270bdc189438f85f60e3a1c4c2fb07110e1e17d8386882b0bf420a42c785c60b1a20ec2fd0839105e17e841686670be4199446389fa118a230c4fd08c1117e27e845e866b0be419a433185f20cc2196c2f906590cbe17c832e87170bec1c5438d85f60e3220dc2fd0835117627e845c897b13ec25e44b989f612e225bc4fb096d12ee27d84baa0cf0be4833502585fa409214cc54b05313e1e27e8f86a0f7013c3d450798346022283bc15f20eb1f7439bc8110e6d3f5e2b08fd68e8b1d140d8507380760c1a3abc8110ead1f1e3f087c68ee720443b950718c2e0c1c3ca8808a0df041481f423b847641b604e8222a0d71cbc40447ef8a8a1fba834c5ab0b6214aa121c6e70486072a833c06d0ac20cd2073c0e701ca009a183c2ef060d419600c851d03e5418e291801f0405418637d8506954b0f9c552505f8df611e426b8127209a1cf482c505da0a2178a77ecefd084610f421c8e089dfb3bf4218842d1c153bf671284451df9106617e8418a0b7135c7e1505983a205a40c64eff88623bfa780c44508623c0282bc17d01be072a82ac6f320aa0ffc3e487cb104e207c3ec87c31fee06ac22847418de611dc26b904d03a61f8c0c6878b0e813f0e0ee8fc2a0ab05b433e905387fe127218cc045063141462e785cd0a55413e3ee880f9022203a826c1d309ae141a825c0612093010403f5047847208827fec54d1ff941163b3878ca087384c78684251e09410671d8f11085e3d1a81fc2ef007604bc7ff83068833180c20c503d89fa19441948460a07730cc663842f1935106608e8418a07327fc03989809f871bec2838fc305d940de291801f04093e360258f8ca06b15d40468515042e1fb43adc77d0eb50c6e1dd831aa067014418d50318226106a817d023204d40b600e807ea05710942178c4f06ce30fa814c4fd090d409e0308204a04b13ec27e8414a047157c2ad86e684b7079c12d502185fa10626e1c54703e51c6e3eb871a9b7336e41ed8dc29ddf3bbc1ed8efa81ab035411b501f8b1a0294112501d8baa174c295430385de0c0a10cc1e5011a086280cd0191e120d2c7734759845a1d6280cc357067e3c7a1d0d019074236b41ce8dd4874340641d0839b1b61406e1ab8533060d0e861d090199b8236f41d98da8a02f0ebc1d583991de940560268132a0270b8c2fa85f9058d40461d1839f1e1d403e01b900d8a720c223acc3b70a7215d417781e5011a00dc10c875906111e563eb8794a01715340fac05103e94026083803904f610c47c4872d8e5a04ba397c7d70e5d401e02481eea00b01240fb50038d7618ba800c2ef076a06247c88fbb1fff1e5c398c77d0e613ff602881f29aaf355c221842b1ab9355e6ab84311acd3fee28f85210d213fe628c851b0d213d8e2b08f629fef11dc2834ff58dda3d6a175c6ef05d50a6614c8fe09fe70bbc1d4853906093fc60468fa89fdf14ec2ba81e5011a3e7410b8fed9ef61d327f5c0d30dfa1b9a7f4c2f909fa0cd27f3c15b087a04ba7f2c093042d1d9e40b87669fc70a447f0c04d03e93f7e08e841c8e3300c418280790e321e3a7eec46708e2278a7adc2db1eb53f6e01883049fb30be403383349faf01b47eac24104053f4e14f8f629fa3119c2388a009f9f074c0ee8a2a9f9b026c1c44fcb82ea05c41c44fc989fa1704013816f03951d7e3bf81c7904e1d7a0dcc1b9038e03fa39ec7db0d03207c39e40d38d0219fc29540cf819e00540694fc781360e2a7e2c09b07193f0e3c387df8fc21f7a7e0c04903e50ade33e816d056d3efe171868d0b9a1b9a7dec4fb05c61a3c3734fa18a2a3e842d34fbb84f2111408281309f730284291851f044e05dc013471990321c627dbc0f900fd3ece0888fb29f6b1a4c27b4fb3808e3ec60cf81329f5f1bfc35f4fad8ff21d3a7d5c69b0772169a7d4c02b076203bc05a4fa78e0e1e327d2c575045a3e4a7d1c5151f431fd440b87e49f3f1a6c22186189f3b078c01a822f03d93e6e2ba822d0b453e6616081ca9f2f0c142d38f958f221fe640687f881ef066c07b80c88eb33e543ac456b8ad6168a3d0c7a11f2b205c3c64f938bb2168a7c8c53d007611141844f8f8a52146c7c6c3c906353e2e218810702613e2629f827b03d93e1e32a815308bd204e0e981b10a0e1d0c41387d88e5b1d4409ec7ff0e5904de39c87e11025022609e8017026d021e0448013010d3e061cb80028b530bec7c045a58b52142c2d24f85821a04ca7c1c5730742169a7c0c58d014a0e2a7b8c099021f08e4111410d821e04340e5431585ee0c52003c289170d000e00380031ee11e7e3eb879e9eff205c3d0479985ee0c6a383c7070f311ea617b87a89efb15d42b98e489ef7205c3ac4f79851a0aca7bbc02102751eee3cd87a28e231c443dd4f75800e00047b9c55706491fbe1e3831a8e171c2c3f7476b8e221daa3cdc70b0f353dc62b9837e9edf0a440f74f6d85ee0c623d4c54906351c5638a87a89ed70a346f04f699b1e15346d74f6783be03040d345c1829a054401345bd8b8214642de4f65829e052c0134f6380da081231ac779104e206a176c2db05d918be31a851b0c5d3d8623c847708ce281a5c3c1110bf209b24f5c9eb08e22e1a7afc06500d2072a7aecf5d1ebe00ac0178d6e9ebf3d7467c803519bd3d760168033007233827adc1dd05d5) (q (ReplayFast.packedGroup 6 0x3dfc39287f906fe02d41f585a2a2bf018c199515d812615ec1c0515b8cba10f430b51598a923e328abc3cb0f3145560258798a2a7451405a515187960c5a8a7c54b03e542ee17182e7217545360cf82d0a297153480251498a8e40128a3c08d016d4516391874ea28719b4157514185c60b4a89fc099043d44f61a5855700ae0c9a89dc5f10216102a89cc113027144de2a4913586ce0c62899c1ed0c2e1ffc3a851318bd6185a897c6b905a544b617282aca257010c2a581f6a2530b94173912780c207fa88bc473222d258616e86790fd1256e4b083f907ce256a4b0c96107d22d4a892c5210662180620984628bfb18042fe51238cf21a8a890c63b028a075c0af87330f82447e229831d06d944760bf868f0971439e37690e6a237037c0708026a233190c0a4829c831f13740c75117828a18ec22849a387ce268a88ac1d302d6131c845d08b0a0d441e0a1863d0539277688389ff08ea2772236c46d140d286e50d8abd098e287a50dc4c509ba286a587c6790cee2c3a236c47f08d9444e0a98462933313144cc4b6383ae058a503ca0716c612044eb4a0788de11c44ee446d88fa11b450351118c76197a887c3a110523bd41db8f38a21b12044f541178236045c0e5510b89b2136c2618a64a21311fc23c8b5ea20f11f423b89d4a20b136426d84d314bd25de1f983e312ed440e1718173039544060ba8383097526065ca83e9130143fe26a84791f8543f637b859b0cee13143514287850e3f8287dc04f027143e6109867d02da0ba43bdc2b90ef61e0287bc5830445429633e90a492c743dc4bb83e512c543de1fb83e916a943d61f183f307da256a879c03f019143c628d9004a1df162c11250ed8cee1a8a39ac77b0e6943a626a81d721d143ae0a98460a1d311e4873c50720ae1a82872c2fd05f612da871c38502fa12ea3a1c7370e85438602380c8a1bf11e483050dd80961fba86dc10d02714366020805d004d435e02e807ea1ab415c28350d3808a0c52868c7370f060bb283ac1d308f2049c83a904ca19f16d42f150cd808204e2865c54b03e14326093818aa18f1f2c3ed50c585da063c39f878682e342c4183416f82de05c40135075a0ea0592861c5a70e4e1ff2860c64d0dcd17f62fe86e6a17f17ac3f250bd82d219e415c50bb8b06088285cc6ef216f0bb435190b5900e1e023f5c7eb0f8a114a859c04b062942c63aa8796a15f0bb439c8162a15b1a3c25e50ab8c860524229426b8d1205dc13582c6a1531a043a250a782da19f415c4d9b9b3608bc76250a582da127a851c061040542862a28312a13f05140b1509d8a8e07c284dc175097542660df80fea12f05ac2688677093d42560bf868f0975424e093818c8e771cec3e850918df20bb2847c5d10bc5423602181f6a1171cf40c747638fbe1d8a844c169031d421e04d80d08e731ce43c3505382d619dc82950858b9608da841c7110f25420633b849c904b201c412507f8a0e1a8c82bc8070fb53f960a28fe4a0ab03140d350438f2a1d2281ac14502bd406e3f487d880bb017402f81caa0231c4c3a4500f83621fb2806c01b00fd402629e9070a003010c0f74ff78dda3fc626e85069fdf33e42188d209fcf180c1374fe58e6e058a7edc6a10a6e1a8a121c2e704853eee0f290349f2f0bbc7cb4fab8c76415238cc2ef0e313e7e77e90429f1300b47f34f738de63fda417c5371f3d20b629b8faa905713ec82b4829874a4042413c3b7201d207e018901a86370bec18d40d585c20352175c2db05d520760f1900890330bbc8064817845e3fba408c2ef1fb5203601d9000900715ec7f247e1845a3fc23ebc2f11ee51f3e01c8f8881ef00fc07b478b80763eea11ac2e10469086e0f2821a842f079410b432385e20c8a193c2f1064d0a7616f829c846f0b8411b437f85e60dfa0f6c1e303d9097e0f3825e84bb079c12e425983ce0962174c2db05d10c16177830486030bbc180430985de0c22205c2f508150c961788324880f0bd4203440985ea10223a3c78b0e8d1e263c587888ecb1e2c3b2473b8f161cea0d8c7e103611cfe3f0873e8efb1f843e747298fc21ca239cc7e10e7100463be80108eab1df43aa47278efa1c9a38ec77d0e391dbe3be876e8e271f5c38947d58fae1f523d9c7d70f651c963eb87248f7b1f5c3de4801900620023b0c8030ec11d76401875c8ee320443b847c590221f12403c81f10391f2e40f87ca8ef7207c3bd47e9904e1fa238bc8270e2d1f2641387c88f83209c3e04779904e1de23ffc7ff100d1f4e3ff87d28f6320343d847a5901a1e92391c80d0e451ebe40c87ae8fcb205c3f24705902e1c123dbc8170f6d1b2641786c8904b20a436447ed905a1b223f5c82b0d911fa641286c88a2b1fa428a47e78fce14523f2c7e50a291d2e3f685148e931fac28a41b18e9206c23a3c74b03611d0e3a381b08e2f1d0c0d840118e2e0042389c71300211c3e38780108e1b1c3400847098e120042382c705002141f6027879885730b7415c437d85e60df21c0c2f30701103617a840c8fdf0bdc3f7506183ba418218cc2f706313e3617b8f8ca0670bdc819503185fa40c27e9c5611fa53f7e37d8f5a9f970bec7e54fcd85f63f327e3c6031fbd3f1617d8fc49f230bbc7c84f9d8a763e7215bc2dd056d3e3e17d8fc69edf012c7c7404d809a3dba18bc2f7062d) (ReplayFast.packedGroup 6 0x5c01080ca95ef0c1c566d083081520b628d85250b7d1cee39d81628db70f147e242718aea20b2128c49107010936128824d17a60824894827117b515ae7d685a284af015c12a425184a2095c62483cb0dca1b4c2f191868a1702dc2688f8284af095c36d8acd0a1615ac5e9822923011b6e5e9824d04121b6c5eb86db17a6093429a8251072245943a9879515ee461212bc25717a609341048bcb0db62f4c126853505c62f7c0f6827304ea44a48a68bce97bf2f4c126853504a20e448b287530f2a2bde57b830497af2f4c126853518792f2e89486db04ae15ac5e9824d0a6a09441c89165225a0c143c68f7f159a2f8c5eb822b17ea0f145f380930af62c2e1ed837e959b2f4c104824c84af2f4c12b824c8db72f4c01e8035005e142c8c28251079644a45e9802f006a00f4126825122ca2f7c5e58be317ea0d0c1df87bb17cd142e8948bca84ab0f6c192424da25245946528bd304a21b6c17181c105ce2fc4017824d04aa142c66b83cb079a0f146418c95097632d41a8836d17fe0f6c5668b51162a2c2c3cb81dd0eaa43e40f6450b97a6142c1158c448a172fc412682550a1632545ff87910ff22fe4128839105ce168c2eb82488a172fe41269165194a2fc402b825107220efc65a834507b615ac637809306fe0b9417387a30f3645a4192425597a607a412882550a760f2c66b424d97e2304c1268cd7186a142c6204c35982631541268cd717a62fc40178251186a15ac637857b196a0ef46418c9503da42c45ff4c5597a608a4622c56b18dd31068b28ca500ae2f4c0f482510722142412a83bd196a0d141ed808f23160c9261ac24d19ae304c5e98bf1005e30d461ecc8303d930d68b28ca504a20e443a687531efe1e545ff8c95077a32d41ed808f06fd2ffe5e9802f04a20e441a88304849b16441264bf98aea15cc637917f19692f4e8948c35188a2fe45e9802b17fd30d65fc8c348f770f6c7c087bb1ee930d68948c45000209448b28c5518822f4c8b3834b187a316c2b58c34989344a40dc9160988b3124128839122ca0b8c17282e703fe080489480550036147c1138bf918aa31045e98c35187a0d2c62d8bff011a463c1de8c4507b615ec8c6518f85c60b9c17282010a3e07fc00d822718922fe461a825100aa31548b28c41187a44a45e9834b049a316e1c883bf0796311462d857307b6024c8c6c7d723171eec1bf424d8dca1b4c17381b90bc60932624cc4917f23152624c2e705ca08042a8853304a20e448b29129225a0c143c7870b230e175c2b786571891461e1738248a2fb17dc8105167807a00c45e9425197f209428b1c79f0e912fe617282e717f144b619e835717c52fe68be8bf89873147c2df4bf985ca0b9c0ff801303e515ae17182e505ce08848b1821e84a3459c128825584aa14d42998c3c84ab32542a08c5484a3459c128912922ca329464a8bf1067e0b9417381ff0402006c28f838b06da32d41ed8393168509468b38c39225a0944641916704aa44a4104828f17f10956894856b04a945a62a882008ad700f417781e305c60b94173820903fe08048948271230e004c00d85170a3e2f6c11385eb17ae45a43a687e50af615aa8b4c2e305ce089c5eb81ed045216fc5e582cf01a1314628b851f0b7504de09b815e987344b461e8c39189131362c08f8e98930b941584c39a2ca310462a82e505ce44a45e981ff040209c4009801b003a147c2908c3905c60b9c1138c3503ce015c19e855705de31343c68707064e111c1c59021188a31242bd9168989b0bbc40f881118a2317c14a866d183610ec6264c51887e10b42228c511892306c20d813509420684622839f17fd41be222906e8c5b149431651838026007409c4ca98d7218ca128c251190709cc896425184a2325461e8257a25209561048bde84a34594641825504ae3104104916504a232a212bc25504ae316c104918284af095419e855705c60b94173918b22522f4c02b803103fe080400d851f04ad462e104825084ab45946528c5519ae44a45f8833f04aa304c1db8f9d21622042641d18b04e2320a8c5d18b04e30b8c17282e703fe007413885210401462e17282e7187207fc030820917b52bde19e835715ed09568b28ca5067e015c01e82e505ce462c65a820105c60b9c28f855104aa31bc04c8226a3170b9417382010a3e3e3a8c4c08d016946168948bdea30744a45fa425184a215ae17282e703fe0804894801b0a3e0e2c5f34251807a0bbc8c381e706ea0e742b99183230a09443a487e70f2a1fe42b58304a30f459417282e70aa2155c103806117c5460e36d82e30dca0b9417391830a3e163c103801b043d46161ce803d22ca07b43a98795060a0cf457bd12917c5094617182e504a6094457b518385c60b9c1158221230344a45eb4257844e30d412a838b188909562ba82ef03ce0b8c172839d01260c143c687e50e0a095c12a8af6a2ff0b8c173858d014a089a8b3c2e505ce459c8bec517040145ee1cb85a2a2f315d43f249eb93d644344f2517780260c5a8bac57b06fd45ce00b879893d7111c23789eaa2db14c413c916c930f261c238891ca2e303740d8516f8f361c228b6c5eb22b545ae3de8752a2d317c43f2516785ca0b9c3cc801303fd459617282e70ac201b410351638a3e006c1034fc58b023f128b0c2e7048d0fae3a687530e9e))) (q (q (ReplayFast.packedGroup 6 0x55c2188401021e35b47f78cf7103a129a27bc3b11f25129e7ce874f0ff208bc18f838b1aa9043e0098015002e00a40ab84310802043c2188c5a821f004c00a80170052055c21584250862100428c872d1d463a7474b84a7045a043c72944a798be318428c852d0a2e1d6c742838d094e13da3adc75b0e4e1ff418f475b811e3ea2396c013002a005c014815708620824200c51b0a2e3d647508ddb189210022cac08f074a02d2200c013040608cc11c88171da1055e28d851702ae38f471f8ded1af21cb410182330472205c6fc4349891a100438086e682af145c1a48d0919f2342c66f8157040608cc11c881719f50d2628c852d0a2e16541a4875b0f7b08246f8475b8a32145c2118429041237946f48deb071a129c60e8c1b09ef08141018241054e1b9c337848c881305d425e4401891a1924242434989ee08241a48f7f0fea0c7c116810f1bbd0d261d28573011e0bd41c083ff08020cc46f185570696015c19388c722dd0c7e2b985d922f500460148017002a0d24008831f081216561048d6e8813102427bc2091bdd0de6047857306f10c7e28d85190a5a342467c8d0b19be08bc2f481571f3a1d343a987511ef61edc39287ff0c321a4c34d8d05063e33f45f8848f071a13dc6808183011e0e9405b431f84fe09bc15a82bb18de33ea0abc51b04e609dc6528cfc8023146c28c852d0a2e00a400b80150026041c62a85e902ae004468f8ce1063e1efc3db87310eb620142ca827304f2343c13782b5057631bc68645959a3e17a47c58619105e060c34984f91a350c7e17a840b081a111c2478333071a344c68a8557011e15cc1d28b4511aa0c7c80840118bd2041c17a81e304f6004467a859508161034223848f06660e346748ceb0aae15cc248851519e21ffc09e86191f161d2e349818309ed165613d81e30f7e1c443db8755100a1f3c30c86170aca165428a401184f6078c2f480110f7e1edc3988755100a3e2c3e786170ada02bc5a240118e9617a4083840b081a111c2478333071a352c6a98449011e358c008831f07322d123a5c27b0bd2041c6418f9d0e9a1d4c3a887b70e5e1ffc2068f8b0c32456c417848f03061a4c27b8d5e82af14b428b874b192a082428c852d0a2e10240ab44898aae0d2c02b832482af17a40838e5f04f2335c12d825d0f7a202430c915b0c2e1bac33c86570cb212243df87311f1604bc0c481570d46208414ec77305391ef62f481070f3e1ef4205840d088e123c199838d1cee3a0c12bc5570696095a66bc5e9020e1db43b3872f0f7a20147c486170cae122264ac5170edd31be2ba822d043112262f4810708161034223848f06660e342448e951cfa39c41d2834b16891d2e3a5876f853e08123a5c74b04f209ec6c0474b8bd2041c17a82091b023644102820303ce0a6c11c825b1afe1d9c3b78575100a1d2c2b2861698ab315467b8c5b8412364a62acc551d4608246b64c55820e146c28c852d0052005c00a84091a4208bc40e8f9d0e9a1d4c3a787b70e5e1fe409881830312359c62a8d3717e2123c1c684f71aaa1a4c2b983a50b4d315613f83b115c5207613a8d3704e63292204c3b106ba2d121bcc3a506fd0d2628d85190a2e00a400b8015002620741a483791eb23a846ed8d6b18923e748b584089893005c13a8c49053e3b8a204c107002a004c62a8447081610242f8848f1dc60e3413f8f3f074a2b8a62ac33318b63caa1bcc1070a5a00a42f483791ea63a4c6e78d6103c608bc13d8d070f9e10343a98751091e1cbc3ff8f8b0c3220bc0c1869309ee3d321bcc1070a3214b428b8029002e005400983791d3e35a46ec81e304f631543df87310eaa04bc7c587cf015e335a62ac5e9020e00a400a801308161034223848f06660e347948f3d00ae023c00843798bd2041c28d85190a5a145c64a8f6919e609ec63780111a0e102c2068447091e0ccc1c68db51b7e0de462a4d0784f6078c3df87b70e621d54402812f0f9e18642cf8cd780ee2d12637c10700ae36d4199844708161efc3988071025d004613d81e30bd2041c17a8705002220143df8c6e992b320c64a827304f23974652c29f04d932566418d1d0bd2041c64a840b0f7e1edc39888051f16186441781830d2613e474c4c959906111c1998c5b1ce9320e2f4810703c608bc13d87cf0e9a1d443db87ff18df102c30b84470cae122240ece3d1c7e37b46838d790e5a207422383331c32316e1d88c55868a2d12396c2770e5a0a7c702481d845e17a47ce874d0ea61edc392840b001a3ea2396c27304ee09b4702434988ca0ff41a48333088e3e1c62a872d1ad220747ac4c559bb633cc40ec15b10391cb6083872d02b635ac62a8d1c8e5b041c40e8ea118921cb47ce4c4984e609d41368ee2903b041c2f4840b0f7e1cc4097827304f209ec1368e5c86930d246da8e751e523cac6a4822f02b620721a4c107089231241a48d691ad634746798c558bd2078c117840b22d61f3a624cb4513aa056c6b48cf3074a0e2c4ea8e2102b63542622c65522253106196833500c60dca61ec03d03d930d601080d098270b8c147912e8c5f0a3c3174bff8e2e1dfa5fcc28f0cda400a5fac1d121892fc608585f108192f9e8b887ec97c7150c31948158f1220525efc25d17b71dbc3a54bd789420e225e9c7951f212f3e00b802101992f2e2ba85a28197) (ReplayFast.packedGroup 6 0x2eb24f9c4fd09f611142188c9719861fbc4dbc017082d26ce18490b11879247e7a68c2e84e308b4138491b89fa13ec1c483870042149420e477b89f6297c2638bae8e5713ec350c0a50b1a0e3a303c2291a6e315a20cc3bb1fcd0dde35d84f2827b1a4c279412d8c0e332c50181c909fa06ec27d8485025a330c09e8c1506ee32dc20c8ca706ca03fc5f980ef12360ffc48b4377940604b4661837713661dec37186d109f60f042f180db07fe26da20cca03025a330c1ed837789f627cc1ff89ee827b04b466184fb0ef60ddc34984f313660f240d09083192e10bc617412d93661dec7a68c2f025a30541e490831eea325a096c4fb204a149427e841700420e3c65b82f30a4200747f48ca71e9a30bc2fb8cdb0832321413c81e70202146c3bd83770d2613cc0c18607199626cc1c88033011e04b4395813d0e0a1e4c02b8f9117e644d464b4607923e39c41bb8a03200a247c30383ff0d42271a841c9b30ef61b8c36883cd0bc6036a802c4fb08ce27ea48fc4650da21b7c338891e94173d34661435589fa0cdc1aa832f00c62fca4dbc3e7141526ce1bb86930ef613ec277437793660ddc3bd8a0309fa13ec27884ef200a279c4f183ff1986409420c8f4d0bee32146178cdb04f20b3c4db500589f613c466c8fd1192e3f9c65b83a5034a30527f3c4fb07120e1c00a85190f313f467d4839d196d27a61f183e713d135564f083f113e926ce1bb877b097e280c37186d1136630bc2f180db1eea325c1dd8cb71aaa119c7e189c49aab0f6c6538a0308ce0f9c1f28ccb06c2276a06dc9ef07ce27f206cc0d901b61c124ddc7ff0c2926ce50184fb1e9a330c4d98a0d07fe28024d9c77b09da264e1468088923f280c27e848719963d844c9437789f6247c6838cb7136628344fb837713d926ce35e877a932711bc4ff491f8ef61af43bd83c1196e0f3450181c9037627dc1ed83e907ca329c48f89df01fe0d947e88cca8ef71dec66884fb1325265685a869e9327131485b477b99a213ec3bd909914191dee36c86d11366315c3bd8e5d0d7d1dee4d98c570ef630bc8898cd10376070c27d854b200a30540d38189132a13044c949b399a21dec6179113210609d464289a9198610ac8a4499389f6264a4d4c4fd09f63b8a3bdd1130112444c36c86d10ef6315c6aa82990d7d1dee7f38c85033e3054166911319a213ec3bd827719b61ae48978cd9045e13044d4477b89f626ec4d989b5133605b433e86fb03ba08a43bd82eca25f067c60a86b919b208bc4d24fe7833e305416691130d263344088826f1fce179428d85f919863f8466d842918ae14fc01a912f0cae1854404879522c243ec64b5161876a0c228a4c1eb134944be6688cdb198610a450184fd090e27fc2378ccaa227334488982730d2609fc35c828d0516321466d8c2f18ae04142f584430a7e00e4097912da0d61862889c6d90da243e614786bea18b40a466549999332131c26e8a0c932727ec2638992a16f13544fd509989822802841ccd109f626ec26089b8935f26a426289aea09f17e43195011a292315a801c29918ad3fbe1b28cf0941313f450489f09f8b00f401d8c57009a30ba7d6cd070bc53ea627d8fcd1a0e30541db8cd89eeb11142178cdb1ce33d4c6614d518df23d6a501c4fd13e2269c5018a0987ce2812501ca0909fa27c427d8a0313ca39c46a88377182a336465b822d0b5231c2504c4fd09f6280c37186d10bc616442da8a09098a27240ee8c829aa313f44f884fb1406341c6a84e7189fa27c427d8a031f9a35464f28377196d1a860ee86fb0cee131417590b50d4133ee17f8e711eea354467d4fa388423d346064d51982a13f414c8c0104122f34030906700820da40424cfb9eea39c46078c1519f614cc36886df183219c421c865d056609cc7d18d5120e13e8e27e84fb0bca17a46068f93822610727bace71181e305467d85330da21b7c5fe803b08760c1c3c987ff1eea306433882b322da09fc6024f7597fa30547388c0f08760a3c01d8cfb0a660c1c3cb87311ee93e262b785d70b713dd67ba86b91cba300416c8183026209d46028f83853e0ab27c0c28f056539c67388c149eeb13f427d8101020e04146068c050c0610727a6c4fd09f63d327b4c42d18193d4e2fb90249e9b044c20b4ee385fa3f1a738ccfb0a6613ec6a88e5d180239c415682b3053e195c3368c05183209dc2f59071087e11146088bfd0d7a39f60d184f29ce309cc146828f04fe2ff460c8c05088a04142f5830720e21e3432b876705620a6c12d4e5d8a8e386614581f09c0b010c6e14d678cae40a26afd067181135562a38fe09aa300f401d8c0117fa34de2a38fe29a0f13ec680c581070d33f627d86bd09dd33ee27e833706ae0cf45e68c0919e3018c19746a58dda1a9266bca5f192b131452c4c838dde19dc85b45ef8bde19e412e4c5f89aa18347b9904f0cbd26664cc8994836706cc84c49878902261a62dc53122b5094604783a304a1315611787ce989308a469843eb811e15cc1f54c1b8e02231e338882f8dba178a410c40b00160c9a40bcfa309ed1cb61fe84bf0e591d6e34184b48e5b12d424883a316f9129e2488b7c8803160c2df43118b020e2a187c48113c5055e28f8202821f16341c6401180960114028804f0052005c00a801305fe14b428c851b0a921514188830f0022)) (q (ReplayFast.packedGroup 6 0x3d4c5c3849117d6327c07783db098225ba5c3c0a9039206ec89b80ff09f62e1c5e3cb91176f0fa44be4b87815207240dd913701fe2d8435c84fb09aa0fa45ce4b6189f6135435c898c92533d4c05481c90376070c27d8c2d184e069c614849116c22964213841f184630ac89b8bd101fe03bc4944b61984e30b47a98c29092202a436c84fb09ae1cb426e8baf0d720f52505c535006a07b24f9c49117e1247e385856e91e70ee401b83090f1a1e5c3c88f7f0e4e142e3fc850a8f9b15447f48ca28f9317e4088828904dd1d1e1178299188d142e047857304a20e04285822f0532312a285c08f0a151c362a08c3c8d2f0f04683412983ae04a22f6c4fd07ce2d820acc44907b6056224dc48109fa11c45d3415989fa04b623c8b8e81db03bc1ed80d712dd024604884fd01da056466540ed8d2e03b464b80911ea6330c09684fd09f61aec27984ef03460eec6178cb70936332c212815b17e642d4653850188920f6c5c7449b81220f7627e815881db02447a98cc309f603b47ba8427185e334435d8e7c81db02441ee80ed007600f48018c2e87bb14b42a08c5701220d5614981f081db024427e80ed02b319b424341298e8e0f7c28186c882470f0c7e640ed82460c1c66587970e4e1e343db80911ea6330c0968bc709fa13ec2388b8f11e62e8c2808ba9098a334427784f3072203b40c1849b196e0564617829502520d5464285f10815056633b86ed08e2075c3db82f5020e056420580d90bda1d1c1ee86c88a0304b423884fd09022e9c27d8ba311e62e3c0eb87b701223d4c66182f5178e18941aa840b01b217c46428129185e056435d8cd1165e12542808bff05d904a6094809086ab02447a98cc3020e042c6178c8502530a7c5c3412389fa0cdc1aa84851995024627e84fb19b602441c88123192e3ea429e8fd1196e33641cd839f19a2305450584f109de060c0d08693185e00ec808812919860bf47e39025190a179483541298bd244b47c5412381220e440918c1507320ec465b8d0719b102460488c970252048e8b28cd10246336c37186d90da2181c66c86bf0bc61a6c5cb83e71765181e025854522ad127e812851b0f3104a60488c97024604a418d8ccb0dbe1b44338849f196e04b430383bb0d2f13fc668460789fa443224fd0b5194e04b427e83db172a11cc5c7431b89fa0d9c2424129982a024464b812319b61b640e486d103762fcc0948cb71fce03fc1dd83bd01de334466c86bf0d36260a094c12917e630540488c97024607240dd80ff01de0f6c653849f0636334437186d112d20f9c1e385e312fd17be27e84fb082e409400e85211fd10c6e25f84910636330a24fc4fb176e0d841f2895e8637334460a81bb03863d3461781a70312249a094cbf3182a024464b8123039206ec07f80ef12dd048e17b8cdb025a13f427d849f185e04a4218843d0886048c6618ccb19a23f1c8128417090a27cc642851b1ede005c1b0836719b2079c18d8c15194e2fcc65b82f100ae023c1ed870d0f4a0de224fccdb039213f40dd8f4d198610a42118cd1199612148b2836106ce305407f8ca717e603bc06b83db083232da06bc4fd09f625c41ff89728123336c5058fc519b614f409683090f1a1e4c3db87ff01ae17bc2f48607020e102c48f86150c2e09ec0928c57093e1a5c23880908d2f1a5c72e8cd8893f131466840918cee1a4c09683090f1a1edc20581450f2e1c9c5e384fb097e13bc27980ed034a024460a449b8e561f32076c49b02da32dc39583c1078631c466c8759182902460eb85070fba1f6439b87c90e2e058c24f809101da02ca48fc12d19b617bc2f4853d06121e343db8607020e431420547cd87820f0c6388cd9182a08b48a34607825a181c32b90290902332a303cc2f19b617bc2f480d70a7a0c243c987ff0f2e1c9c30a861704e6181c83c8cd08c0f13ec24884d10d3632dc66c872b1a0e0f142c0838f18e230540458607016d17be06b8cdb0a7a0c243c987ff0f1a1d9c3cb812d09fa13ec66182fd1f8e321448f85eb0e6214f413c878b020a186430b816b0bde096c268849d0f9a280e3b9910681af336c29e83090f261ffc3cb873109fa13ec06b8cc305fa3f1c64285eb140633447a68c2f04f21e2c26e8618976f04b436884fd0dbe13ec6658671090211c45db4a0399b61e4c3ff87970e6214f4501869309fa13ec17e8fc7190a3d342798c2f03061e2a501ccdb09fa13ec17e8fc7190a17ac30a86571746121c50140d799b614f418487930ffe1e343db812d0bd2101c206810701ae45a430a90c58cae11cc8625169825a04260a281d708e21bb483b850681af336c29e83090f1a1edc2f4840d020e30bc0848101001a04b4203814517e232143c987ff0f2e1c9c5e384fb16fa2e4450181d708e240a432b8615050613740af808902721ccc0638717182a035c059516780c63fa2505c445085a282c617516589f60f248a4c1a509e144be85a80fea1bb1a6c5d750b589fa42d21aac3550676329a61cc51718714046139827b202141ae13c84fb079a43744f984ef09e2325c34981830a7a1864835878aa2270f9c5d546b789f61adc1e684eea16f0f2c83d50b580c60d8c197509981de0f6c4b95083815206ec0e184fb024206240d384910856296283ec3c7200b151483e4e71873e0c22501c4fb0da21b7c665867108de) (ReplayFast.packedGroup 6 0x101c64e806f178611941918325089a01641e889e10a0a1d0c0ae440789fa3fba006c3b5006e14cc21383090f2e1c9c3c687b7015213ec5f8840d18f60034080840707a22dca203c041050615e2148c0ed0532044c00783b5006e0244299842706121e343db8f7f011e15cc24889f306fa0a4466e8c89050e31841048bfb12520d941ed8cac8523144414c80ed0226003c21383b5006e024429983090f1a1edc248840d080e051c0808f7f011e0df44f9857b0f261ffc3cb87270ae202a414885530c3608245ee8bd90c1e0aec00a82248c37195c23284fd09160f4427d912113cd154e0478465015213ec03780410c1e19641e889e702c20f6c39987c108a50a46288829901da044c0078427076a00dc048853306121e343db8491081a04047bf808f06fa1e4c3e987ff0f2e1c9c054855300820a44307c61704e615e6099818307d202ca148c4fd0cae122c148836507b6310a2a9c29901da044c0078427076a00dc048853306121e343db89f3092215cc27d85530af20d5c5ad457997ba2fdc1438bd48aa70a640768113001e109c1da8037012214cc184878d0f6e12447bf808f06fa1e3c38587930fa6143419b855307ce15ba2a9c4650122196c32c85110922103408080a905222efc2bc429189f60a4480a818309ce34dc30783d715c9003e7a680a9012213f46468c9b191e0e8c29885e9092210a42a9865709161a643d5800f0ae61a5430d400f89220bcc12887a70e2a1c443a4800f08191eae27e85570f4b419c6454699991a13ec1b28c8b07a20f6c5b94695812208245f045798aee15e43f687c70922101c2068147223d154e64d8f4d191e024429883a3011e2f0423287ab18ee1e9461f81e30aa615ec631820917c21556030829f047207fa2a9c429092217a429882f304a21e9c38a87ff0e221d2430a8407081a154c2aa85570d2a1a640a387ea8f4b023c1d185310f5631dc21484910bd20bcc5e087a5080e103400781470f7209443d387150ffe1d2430a85530aaa155c34a86990fd51ee62b9828719311e963dc87a5070215cc69b8c988f5710a424885e913e61ee43db87a5100a0e0430b857304ee186e64c85479a6e30fa089c0ed0532024436886df0ce2044c6468c9b1922197421a825709223d34647425789f62eb2089c6df05321b4433880ed012214cc01b861b22c21e3438387ab0226197404884fd20ce0da43e68cb11252095c5f64113806e14cc30d91610f1e1c2c2a381128f9b13f48338ca08f5702443d585570a151eae04880370a66186c8b08cbd0f1e1c2c36f86d10ce2044c3d583a50a42146c3e6831d1fc631841b48929137708245fd4929808223ce03080848f9b13f46208cac8f57333c27e84fb198e1d1e248846f1745186e21f8433199d151e01b853309f6143c2ab850b087e45845d68793098a26ea285c4fd20ce32b2089c113197a333c2198f4d09f6331c280c49117590e9627e84fb1f25044e01b853309f610fc8b087930ffe044c5d684c5098e185430d8bb514ba17942f585e904e60b3463e811104dd044e21f853309fa13ec17e8fc7022610742f285250a36185430b86930d3609cc7f0850104ee321c1d28c7e8a0314cc62e8c4f074b0d4c7c440ed853233546598f4d198203b401b802b006a324c5f78c530a9a44d42808cc881db33547a68cc10bd202442988cb3011e03b41d2850b200a324c216839f09fa13ec5bd8b7d16de0c24202837b0f561e321d2cf4d1982024437186d109fa13ec66983a50bc617645c48b8507fe2dfa076ccd501520f547a68cc1196602a40e481bb0a8e324c02785451eda1404664913506c203fc0764501884614022a3c0a905fe0f42285c1e303ce314c64082878a8e0a1a281c4fd0aae30f214cc0a9012224a428187470a16324c1e882988f573dfc17987ab06fd0a661cf8037012214cc7a98cc1011e0bcc27e84fb05322dec5be8b6f11aa0c24201840506f61e343d5c7050fca015419087cc85330e7c7a98cc1053213f427d8a9707fe2a5214cc29918a608bc1148cd318da150c479450b8e8e023c7a986d90746315c6388533006e32143d5834f060a1e5c3c887270a1633142a184d7016e0a64625822918d223ce35c84008f570e8c7a988f30f563312642c4270e5931c61d18f530db213ec64784910e5a13545c586b919322a5c14c822f187d315e05483d0985f160c2dc47479ea602a46578cb3191a0ed4213874719720f443d5c4fb16fa131435c8b828e8f3d4c6578cb3191a109c1da80a90b221d1c1eb8a928a171e94391850a8a0741ec7a980a907aa140c5f987ab199233042808cc909fa11e42338c2f187b419c6514c2f89fa0f6c4f8450189fa2d842808ca296c313f483347ab9ea61eac27f8cbe8f5741ec05484fb09222ffc20f87ab01de2fb485a8ca107b613541fc8b9d0b6a2e6a3d5c08f20f60e4405481c903762d8407f90b50532328462783db006a0df426b87ab182b1c9c0594bff892207240dd84fb172213fc1ed83e9194244bc4be4bf399622e1e27f8cb28a0702a483d83d50a92013c7b68f53039213f40dd913706c203fc5f98bc3195e32cc5f48c9d170e03bc24a8493098225bc4bd85030a0a0f7c1f0844b089a403a5f9c0a9039206ec89b80ff0a92013c7b683611ea62fcc66080ed97de03b46514bf3815207240dd913701fe15240278f6d06c2)))) (q (q (q (ReplayFast.packedGroup 6 0xe442d28183228e1c9c3fe84f68b4b00342e485a5017119663fc84f68b4b02442ba872b0c3614d427b87f50ffa3dec3aa8c6f1f3a0ad413982d08173003439585c9183e1cac30d8c730122196432d844f18da02e42ec84dd0b4a1ff43aa8f9d04e6022232dc4fb07220ee42788c6c817300d429a872b09f602e43a9874f0e4a1fe405b808b071e15c427b40b99f3a09cc05c465983061cac0d1828d18da0ee405cc0350a6a13f41048bd90082419c030892900fe0acc632833701d6195c2ab80b90e42176448f461b845e08a463945c9806a024429a800d0e5613ec683858107220ef41c780150116006c2e48229183e318c14387970e4e183c0c180b301d603bc03f8bd88c2b150c35c904e8c1f13ec2c0838f0277008400a828d027517260068d07072200d404885350c1e1e5c14385c88c1f13ec0068581071e022c6838391006a02443938755016e02d4505818301d609cc12785b505b1172627d800d0b020e3c010808b002a341c1de86970122308c64985c90c171c943a98a0b04e604e22e4c391006a02dc05a818307f216542da82988b2b13ec2638ab88af30c6c5ea449789fa13ec24b449989f612622bbc91f0f1d154e297850b063e0f6c289c7f51efe0de2282c041205a04e2280c357102112663cb87910e4e1fe405b85a7027b060c09e449792fe262c1ff8984892b14bc5f4831f0fea1fec7bf872506f20fa42ca44938a660a1a007d06719550036006800f089f068c4c94377834613ec1bb444d9ffa312a225c3430f750e7e01a829686f701fc5ea4299851a0b6214bc029006e370c61f42918b060892143c34f06090a162ab80eda0ce310a007c00d0122309c0ae808f001e03b46118533006e0e7c19e83050f1a1c1c3b38f7f07b60c941bf800b00aa14442b8857b183e08e482381ff056a0a6c12f82bb1841095e1428297184230cc0f390be822713ec35d84ee81db0bcc048815d0dc61b4427e84fb07320f6c1a180ed078e30c42f1852f0ae617641bc8b5311d62e6c5cc87a31efe1c54185870b0fea1d245c9856f0b421794201860b0cae1a4c812862b1c5903b627e8b71168603b45e883671856119c5b740ed815207240dd806f01de03fc4b340d989fa0cdc1ab832f00c62f42007c4fd02250036054809109fa06ec0e18299001a30b461381a7001e03640898c33185a308c21f8531006e45843c68f7f0746023c05481bb0386069c23280ed07b60df2076c15d087e14c401b91610f261ffc3c6870705e62ef427e84fb0922125c61482fd1f8e30840f385eb01da196432d87e50aee0dec3f687c704ae113c228833d00b60c9212bc4fd098e294a0aec4fd0aae044e8338c2481db17ac30a86170d3609dc6188e5d183903666198c2d184610fc04886d10dbe13ec61586710cba03645d6400f9866024436886df001e30ac338865d086a095c06cc4c714b9003e0078c29092202a40e481bb09f603640768c25216a2f4407f835d022503b627d834307b62d4206cc0a9039206ec27d836106ce30945e880ff2131003e17b808f05e613f427d8fc71842409420b81e70a42146c080801d226a3fa45e88c2500560f6c02b87090f361222006c299015207240dd84fb01da00347a6800f01b20574202836106ce03fc1438c9f17d60f6c077896f098225ca143c29901da003400780d902ba101414384290521101627e8484852302a40e481bb06c20d9c65680ff17f6035e1ed80ef01ad0a1e14c80ed001a003c24880d902ba02a436c81c9037613ec3968b9107aa1514128d13501fe2eda0aecf4d0da21b7c33884ff09f6333c65f84290a0103660768299001a003c7a68d6701b1044e077895e81b313f427d80d9199e331c20f874681b302a4048865d197e10a45ff400f801e044c06c41298cba40a46584113997a3d346578429178602a40e486d109fa06ec36f84fb0ce212141b08367193a2fa407f80ef12de245c4be897b07c2051433d8495089604a206cc4fd170e121c658400f97e63d346578cbd0bd20244298842905ea051c02780a90db21b441d7800f0e921e7c38d80d90a8a1afc65c83d50d362e0a06ccbc30152072427e81bb09f63db489a833706c22fa407f8c9d005603bc4bd80570912113422583e100f225f424a84930251003e0f181e711aa311c63d828707a9003607682990152024436c86d102263d3400782ef0a6600dc1da800d01b232bc65e84270bd20c243c681470fca078c0f38c4718f60a1c35f83d719721a6c46f414789fa155c8338c9c81b30ed401b80910a663d34047815d01b2051a0aec3b5006e109c12887a10611051e04885331e9a331c5f5843f080e0c2464f878d1efe2c2a006c0ed0532044c00783b5006e024429982ef1e9a119405484fb001a2f146578cc70ae610fc66283090f1a1e5c3c987270ffe05745f58407193e0cf40a3805900b60f441ed8b7313c2126428287170e66058a0a3cf4d080e327c3838caf011e331c28985110a1a1c1419387d70202051c1bd855282bb3d3469b820918950366104804d189500360488291001a2fa4104804d188d003614c8291197a2f0c0768113001e0ed401b80910a66109c18487930ffe1e343db87070a26144428682ef0152003433d8495080e327419e815d0b9215e4202844b089a036426286150cb61fb428281b08af31444286882086431014190870482bb) (ReplayFast.packedGroup 6 0x140c3d587110a1a0e6a388c3670e130114479450d8a1a082414246b7a01613f427d8417003a1a6610285958556121a286c5950a07155c28685030acf111421781f583ea142a281c55702221f34281850b0cda40a43e6456385360a7c63c810504b5140e286803b0a12143c281450d8aae04443e685090a1e03642bc82851e9a0f7401e86590a1610b4281c5670aca41c2088c5030aae0444285865d08ca1b7c36886710cf627fa281c6df08ca1b4408886710cf6126a14ac0610edd04462ab811103eb3d4c32c41118cf613f4147811108e22bc2088c28f0222152433d82950a0607d414245038aae0d4e104839a852b155c2878551216a409c030876f0536402c63c82850216096c3b6872f04a600342bc828320f6412c062808884a700e409741478dc61b442f141118f560d4c33d85570a12143c28684fb0d32140c35b800d01b215e40888283050a0a54129803d15e6051c1d98563098a1e443fc85a08d6f142428786b68d331a6435bc107007640fc183878d0f6e11c42054699801a15e414182950342022233dc5570cf6142c7a986990cb210843d5467b8aae108c21e867b0cb11a662ab8f530cb2109420f800d0a0645641414695834213c233dcf4d0af1196e8338c788cb313f48338c9e8b2b3ff43d5439b89fa419c5f241478a1213ec1828391073a3f340a34111822215e400680910aae0a0c32c86d903860b1c146914c850713f46af41118af20a0c088800d073633ec87d8c0687370a0c7d9428589fa0a12144c57901b2003404884fb1e9a16546258c010db642dc35b8c47187e314c299839b084e0c043c687b713e60a2461d46158132088a144c5790512185232cc5831ee116562bc85950cb209c62bc800d04e2304232cc6b90c17067c14c45a782223ec22cac5a70b2a15e400685c904e617b60cf80888b4f15e47a6800d20f60ef485b8c0b181a0f742f645958af23d342a1800d0b4e165432d8271180e3034608804f20f60ef47b68c0b092219641ed860b1811196e7a684fb0db642dc35b8c8d191e324c248865909f61b6c64684fd07b61e9232cc4fb15da1894307cb9109aa2e722cac579001a024417f8cfb04121652253c4270736129a2cac4fb0db61652305c3610bdb303c20f8bfe8b9333ec60345a78af20a541594595852a16522d2c0f92095165627e90670b2a03e45f2836d17d20f6c56f459589fa419c2ca894107d22b7a2cad04b06d915e606c800d01222ff460e820917a2151e030803f1f6d12662a2804b22a1125e27d809b071d100e27d83bf1f990ede2c883ce86f71b8c36884fd169e178c2f64297868e0cf4648428798061cac605427199f641f4603425783ca14bc8bc40d9809a03620aed0d102bd04ce65c8491198903660068bfd0093012405cc28b03dd0106024914e801b13ec00680410172341c2c083bd071e005406c829702ba13ec2c0838f0036022c00a8d07077a0e44048854709261e5c393813301d6370c1bd415d9a0e0ef41c8809102ba1c9c3cb84930a8d05760778d0709f616041c7808b072204ce05981830c1d03666e18c1c8173003404880b9050e04cc3958c1f0a5e10646118037076e036424c830482670a1c2bc8c2b00823074006872b183e02e4616815d186604cc1388c230ff6153489a87250fc22f420aec09101720a1c006872b183e010460e8579185630b405486e303921b440dd8f531852057461191370bc62f4407f85d901de125a0aecf5318520bd42a583b90aea08b40ae852f006e0364201842704ad15e614380b9001a024436c86d10dbe11942bc8c330ce219742ca8c2d0d7e1a6c21a8bb48b2b30cc3958c1f0a5e1064611803701b2126421c83068af300343958287183e024405c852f0af23d4c6148419184600dc06c842109320c1a2bcc28709fe30b212bc8271f2e17943c6869304ae18ca143c0b900820034048804d050e314c2bc84ff189d15e6048872b186e0a1c6298595187e15d4116852f09ee1fec39287e10af116561dc8575045a023429782ef006e04cc6308f4d1896109c41387590f1a1e5c3c882b50f6e1c9c3fc87c9016e169c61d84d117e10a1e3958c37083230fc1db80370a5e0a1c24cc575045a02341db80370931100e1db803705de15d411681e50fce1f947d087230f1a451c271882682670bbc21f82711f2a209a05cc0411862013462e4041801a02442e480b9026630c412980411e9a3312129c4fd0aae003a020c041043308245fb404189f6078c29a872b0c36010410c8571070e0e3c0108015072200d482580eb0c164622020c08d0e56186c01a84fb0e3e1d34505820904e62fdc020904b01d64624058839103063ddc1c4421985ea3dec3f282190be217a415a8c870f923372099c0b9001a1cac2e4861b012214d40f18575026605741298c2901221b8c36885e30805094e09980b9001a1cac2e4861b01220bec05486e30da213f40dd81c309f63f1c48d8c210722094c61183bb185a069c2ec85e30b2a2872129c15d006a14d41778253060a036606c833d1849094e2ba81e30f1a1e5c7bd87e50eaa31bc1298f9c88070bd427e84fb0bb2205c55a8403157104ce05c800d0b92169427d838900420054395861b01220ec42ba8535026619643a741338aea00d429a8f9d04e613dc3fd8725228e060c09945a5817215d4006872b0b92186c01a80910a6a)) (q (ReplayFast.packedGroup 6 0x866003835f0af23d341ee800f052e0a241a9831d06d203642bc800f052e0bc449482191876312c28584490be2042c2108acc843315e406c8533007a126c3c6878f0f6e1c2c10c837b04122fac5ee844922750dee234837a893713ec182830707221a5424d450b97aa312c210881e8a130c14408803d17a9086629981110ade176410c449b884210cc660400786be15e414f8006892b0f9c544435f86a6035c1ee800f052e14cc01d83070f1e1c2c1af81110ade195c7c0435f87ba035c007829706be10161f38b4c874b17e4652435386a63d4c647436f851e2bc21a9c353001e0f74648844901ae0a5c27e8b5906bf003c18e836886a7003406c8c0706a630fa1aac72b0456300a1a9c2090a8e2f8210cc21918b90bd63368f80855f1bcc88a428389fa13ec81284170a36005c7b64281878e33f20f9c1e30f9e3fb440141018da21b7c139827b04ea040464d8c89053e1c4433882ae820309d41398101226e31dc14f9142820309d4139810103e63e0c63b41f38a92011406b800f1ea60a047c684190fde0bd422481f285033d4c00780d703e6112427f8cc083e713f40f58aa8820309d41398f8318fd035e0808f5301ae10ec21783dd197d035e0808f5301ae323c21283dd192104060f9853503c6035c00782f1022213f427d8281193609ec2188c8f05fa3f1c20b902518ee0404010801d0a421794292838f191a08245f090270536080c12d876b0a2a08e42bd8c62850307cc01c853503c6035c090800f05e2044427e84fb088a110419e903b19aa0bf47e38417204a32240808021003a14842f2852504ea0e3c65e828104b60a6c10242818eda1dac3ca8515060a15cc1c88cfd19b907ce06b81f305020a0c61f844518c10a0e09084fd09f60d4c222843b2076333c20b828320490d4e27e84fb1936323c21e8417204a3244141c017003a148428d869903ed0a060f98f531896085e2a5835483e7035c007842f0862109461f8c9b1922140c18e84fd06da121206bc0d70a3615242a6902503e631842188c4a83e7003c06b851b204a1524141854522ca106417a843106a5035e00780d7226a0c6402281f30fde3e3420c8ffd042e0a0421e842505ea3d4c1a9ccbd183233741178552850314d46588c0f0502333217ac535181a32bc662828187b6144c17a4217a056313c625843d1ea6318206bc00f039213f40dd84fb1ffa085c7c6841901ae3d4c20b80170f321fbc0a3839101fe0a041048c01188e010c62e428182423d745ea8bcd17d22fec5fb81e30a6a08bc1f58c5481af04847ae841901ae2f545f58bcd08622fec08983c717ee08bc24a40d7883207240dd82091802311c62580ff01ad085e14082170856312c1048bea85270ef47f34283850633542188cc08507110c2158cc685033d4c10b84431376318210bcc5304122fba0f9c1f31ea607d466a843d199107d62218437199d07ce0f98437085632fa0f9ccc1084a3322021c0ef07b617644ba400f842e03b4021853306a60144298850b0a5e003c29680d90c0e1e645b087ef05060ef46518c9d1ea6420c32c4043842e03b406c804303e6159c1a941f381b207d43e6900b0526142c2188659204a148435b4043842e03b47fe8b61042e03b406c804307360d4c1ab81f30f9a0dbc0ad89d483e7010c1cd8357042e03b406c802d09fa121c32b866d0a1607cc139828120e217ac2f641f383e609e41d241f3a0e222440f940ed89fa03b2007c4fd001d0d4e27e87a4863f0d84202421780860d4a0fac43d084a07d2021c0430a8e0a0a021cb610086140c621831f0dc61b44006835f042e32ac2f1822f14da09d41d2cf830bd9085e1af8043042e148428b8ca886bf0a3c021431f96c2010c10b851f0a2e175c2ec8cab06131ae42dc42f5845e0c7a14ac19f21c1010e10b852309fa142c0f9906700850a1624d89fe83e713f427d85e90bd619647e385ec8087010c62181e30a1614c410b85210a3e044414281f3001a15e414183a5092e196464e82f50fca15ec7b88c6483e70184285804318860a143b3827b0ac607fc29882170a3e145c08886d10dbe08e4632829519161c443e6867122b60acc405875503e608a41158283195603e41e585bf059e033a14ac03903c613ec17784450fca15ec64e8497070e0a0c1c88229061242c43e742858a621e344028285007209ec8ad87cd0e22322c22283070ada185a0f9c1e30f9e0a12021c2170a2e010c0f94217852a459c81390a3050a085c62185030a1609e4281850b0a62010c0308085066e0d7a281c29322550d7e2f585630eda1d9c3ca880522b61f343888c8b007611141834217850a00e413a85350466151c141823918ca08a404681ed0e9a3dec3b382170a22158a142c00d0af2169414141118aae044413985030aae0d7c1cd811104e615442848285211a44ac28d850b04f209b42f6450984ea0a5614a85ec86bf044413985090aa201bc28684650cf60d7c1048565050a0364805802d02b61eac18387970e3a169c7f4836f13a9169e06c802d0da21b7c009805503ee01e42a580eb0ce240e2136c29f04da00743b7450d822209cc2ab850d0a16196c00680d90af20a0c142804704ee169c2f6465b8aae1434285811104e6154413d8279050a17b43b7801303dd17b627e865a8a1b155c1ee87cc8a0700342bc85ed050504462ab81110f9a) (ReplayFast.packedGroup 6 0x131c0b5881298ab0bf488e89088e7b137439e818e9883161c1104c318f8e1e1a02fc05f02a9209633b882498570f9c4e94741881e13a425c41ad976e06b40938740985320547ef4c2798820da23ddc6130f7530961fb8b9a983f103c3024bc389aa3f0a55bc16b0e2d04de0a1863d026d0e7627685b5073928664c28a18935b2f0c55b89ac8cf7075c33d4c098afa16e2602c5870c29283e0e785070fba1f6c39b8681141e057a5ffd11b03952fce2be85ba97e338ac2108e1097cb006401180d097bb05fc16b415d83aa04940ae4bd1808e04d25e2c2fd05f211725e1c477156e26925dec013003606560ca80d0977709e472d4bb788f2075c093907720992eb673a833f1cd119962e084608cc319943618660973f134c26a8a9a973724cc1f2892e96571184595845c971b12f40de8462971305144ee4b8787c60fb458a4b85a1aa448a5b9cb7307da0f945484b7395120f8c5434acf83ae19ec30686c50f7524fe1f1893e826f04dc32f4a6987d20fcc5674a25a14625cc1b646a5a1aa1a920a4c14908a1284e5348a13144929a6092812715e9284e0958a5a8fcf29a43f38a1294d304940938a6896e30fe41f389328e7b1cf42834b61867239a25a7c6ed09aa141a595c14d08352c2e0e99088896b12ec25a817920412bde5cf83e3171926de39c849e88a718ec22945138a2626da578c3570696398256fc47117492b3655884d915252ade23c8481155d046608c81ca953f00f401a8db094db3b3c757833d1d6529866ec8db1067a36da529cd691e260cfc7944a49805e00f469141ab8902215a0b2c7cb0f0105860b281ab02c1283e0d6818c941301b42a549f3941e11c45dd48178726205a4f6c2c901a127760ea90ae93770f2406849b79cf2378c13c8e56904f025c41349b3851640022cec59b0b3a2d2a4c5c4e90d7d261626e8fc292b7256c5078479176125fe59183e3165525d60bf82c692e701b4101496787ca2caa4afc66d05652086034882092b7120423b89fc928335346b5833d1a85247e035845906651e7e3cf89dc9237005400d808491bf19b42a748d588de269a448ce9f1cee0cf47354857935a11c455b482783260322410c2a50409207e04b819301a1205e7c78e829017115c0e54803858208923fec1a5019d1fee1a583571dd91fae33e901a8fcf04ac50c47e187d22a8a3e9c3c31f1d1f3e1f38a788f9b0ea41d88d828f93018c19847c18bd6041412e4159820a05621f5c39707d51ade1168fba83b3193435b40d583b2035233dc6eb0cf513de29784f6831f074c0c747bb8dda43a23dcc46f1f551eae894902e8937074c24d43a38a820e8a3d3c0f921e50c262a183088f4b00dc73841138a66044a3cfc48122111e6e26690528e8715043a146018c9a18023cac4eb22011dbe0e882ea8eb30bbc413474f83c61f3a3a3c12101b11d0e01e83048e5b0d0c1a78e608e470b4c390c2d902e60b1a280c5330a011c7e02583bf210d1c6e250838c8d6f14a42e080270656118234cc4c121bd1a5632a90ea8cf711dc62f45538aa6256a32dc1750971196636e86d70c0a41422d3c6870b4d17f680c8d45067234f22f6c1bd036a069a2d3c175081e13ac25c4567803a053489245638b0a0e3a2a9c3f707ea0f944ba454b8ab20cc2033c067039514b61f683f707ca259a23ac47508fe27ba06ac2e90ebe0352286c1df01c2072a285c50d0a5a142c1a18d3e8a5b14b4286c3510a1914b62858d388a2b0aac10045138a2609dc13a8e1a8a27380413d8ed88a1b0d741a28eea8a170d3c19c8d4884df17f4137449f83aa057a24dc4c70a0d11a642b852a87bb11e426b8e2e874700f44d9439d8d9e1b5c35f437b8dfa19c21b7c1d303190d7e7b48c06868f0e5c1ed8b748643105c28d9172852f15348194289997a1cac63a421986ce0a0a0acc5eb04b5051e13d82791875044e19e9072820313f427d89b7093d001e00782f10376070c27d83dd000e3d4c10c8101181e32fc00680330242035c08981a7199206240a3829702b232c439583891a0e31ac0458ccd03ca08b41dc80b714962914190871e82b312441d18a4a828f003466481890dc61b448418a5119620ef42f183e714b5044e37186d10832044c1e38cb1028e3332080c219000e3d4c00786e30da213fc0808c0d1982003420c8113078e035c6578cc5028f178c1ed85d91725040627f800f068e086400384490202048400682891822051c20c8c0b02b22822080c00f000e086427f844906be13f42bc80d702020f1c5c7814707ce2e92080c57901ae001c27f82ff09fa0dec2818c5302020dba1bdc4fd17de056c4fc435f89fa06ec0e1811320f6069c1bd835f07c6294a1bdc4fd16e21b8c36883db07ce32cc7d68b8486bf304427e80af07c62a7a14bc4fd09f629242618a608433001c2a48f530432003c8ac829722a90d4e26289ec852f100c37186d109fa0f2c2f184ff198232cc66985d907b611245cc4219800e45642018f5307ba003c27d8cb1199232fc2488607028e33342ec83db1735001e1ee800f05e2044427d829706a614cc1af800d01b215e41448f4d000e08646078c4f199a32fc63f81e3007a17c41bd87e50f1a0c141c8839d1f9a32c21bdc5710ae6125c6584219800e0d7c2bc8f4d01b200341a9853307ba003c14b8219180a30346008fa30be2042c224803d15ed))) (q (q (ReplayFast.packedGroup 6 0x51431d86f505da1e0c39b87c5101e127c88b84310cbd114e0a2847308a519fe341867f0daa120c1bd862316560ca40694fe38dfa1afa7f0c1df0d7a069a7eac61d06f53f4637f85e29f8f19242304c858b020e3a196c32d190a3f162ae86e69f770f541e885451ed93ede2a68f6c9f67184c26583ff1e8d3c562fb84149413282478a4fb190f6009a7d6c5170a3e16e27d5c04f06293ea62c483869f3315fc2dc4d3b8dae1b2c2f14bdf800e0242518c4d7098228c23dcc4c10f7125ce2a08d3a8acf19342b348d58ac225ca300c14d0c011e56345879490af079c5ef41ab90ae06ac46a4ec59f323b127d1c6f30a0d3d862d08f9506011fde2d087af0fed31ce00b801d01092c8e73a822b1d6127fe7b089ff090231ca070c0e1164617445634fa1934a11c455449a788ce11e44d34d959b2a08bc1168e449b2b36541158d829df32a441f38a989cfb3a7c73e8dd89d8b3b141cc83ab1df13b166d883931b810fb61fa83ed07ca2dd272dc0630a95392e4f98f611b370f9c5ca848113dd10867cf8efd087610847164c65945a131c5984b098a8a0c62582c1630e720ba2563c061186928ae05184af030128267a5842f1c7d21a650488691be1282621684451bcd07ce11481f2894b366c76240e18dba03842528b23174e0ac458285df051a0a2c2e88c651cb61b9437185c31a7206cc1658a09186a1a54286846d194e329425f8a2b1f862b1c58b4b0581c22c8c2e885cf12e60dc256fc3e514f11d8e25f8fc281c32c8c2e880e10ab508d653c83e314ed03862528b23036617442ef8c650596396c25f828b0dca1b8c69c84650b860aac61a80e10a1a0a3407f81cd14563f0c5638a7b166a2c145628b250de6084c06e85070ec608d2563cadf139e2c245418ac7024e084c6ef8dfb045e35c256fcf730de61f640d681c7138a26c406e823694573f0c51a8a2b145a288406e82370ec63dca2adc55b0401281656f89fd08ce281256fc47915bd125624a8a8c99c73e846714d9b9b36392c1168d8a9f4308b41178d0c9f330e5c1d883a91b513b167628dd104523a526ddc3b1072e36ea7cbc455023d3e4e1a18d2e9f1b2e144ed4d1b99d20cf4679480d901a346a6e1cdc3168d3e2604991749eef109421b8f469eeb10f421a84231c4d343e1148d22901b34846888ce119f220346874f6982a6121a76cc3e7142d3a262a28bf29ccb3a246f584311d39289655683e7153926ee5bf83e716dd229617c82f706d905c63868541007a05c2310c471173112962528b23114a289402582f70ba21b5c3678c350c42006c16789bb0d7d28962e785d1144938461e486be9abb041c217903e9a870e4c1d48d529a7714e42998e9e99ff14d429d85411e2530d62ad820297ff156c7ea4a398062402248fc91f19fe340c2168d0a923f247c222842f1ab9247e6a184311a7521a62178e8e8d77005c61a46618bd21862314c7a106fd174e7328de1086239b228ac5690cc112961458b23048a173c28a88a51cb603cc07d88a5094a031459182cb018602f427483c90d76153c2e9850b091a1aec165886904fe0ac434a8e110cb1174e17c8c850a9600740c08bfe894b174c1678be5094a18863148620894b174c45286dd0b9a3e3c2e780fb01e6247c252837a923f1b5c45286cf0d7e12fc5c3879f1f85188631090508ba71b742e98ba70ba60b3c3cf90b318e2152c2fe8a388ba709242e985d51f1e229407d80f3094b396c48f82cf09492ef61f18b52974f18941bd48a58bbe2c8a434c8a5109e232c45a905f10d12c8e120824894732c8c5898b4520b628e2591c3f1174e2c8a48fc6e50dc6247c2a58bbd0395338e671822b19c139f61148ece989333d46248d1e98cb161c6324d9b8456366a738c3e7171b2e3c23889ee8c0700ec2229008823b180c08e480b8aea08b404690c30169129637286e30dba121427884a510162e3272dc6d70d9e43e2591cb2307e20fd45894e2b898e2df2252c1bd090a13c425284628cc31bd433082ec9c231b943718e01822e105a58ace27085a38321b7c16b098e0dba4b3c967162a2c624b3c3f512cd370e1f38b429abf11842364d49867e36d258ac3e716290f7609383dc96472c8c1f68b18974f290482d8b5c93ff2e9c23889fe9a8b02f40618f64880b10145ae4d39836a071407f4d3785f20bdc1b541158dae05dc08a82c6995332a457b4cfb881213ba414c60d08ee135487343a18742443c41483b9076a3be240ac3e91629198640a866099b7138c8494cd98dd612047f846358c6a42f2668d03d0a55332e08a8026823b047420d4c2ba1ea14b44ac497987ca25e25c6c6d70dba2e325c2c3f51855046626e8b84822b1b943718115023128464c28a1093e727cc240846f1409330e22a836c996f156419a4ca987e20f9c5bb4ca7994e0d741a18d44994f35841a28f1e994b07740e981d7131d327626384d716b5325e34a846c990b15641964665978a19924bfc97f07ce0fc458f45858b0a0e2a63fc097012a072a63ec04b0191310637286e3188241b47cc4c798b0e088a63ac0a1039531ce23789f898e3004c00d80d084d700941359050970f2e1c58f83e5162531be45b8c6987c622e2632c2cb0441317e59283e5162d2ffe37286e30dba41442e0856717fd283e09384e30dda11e45074ab7956e1cca31ac63522451fae3f5849a98af) (ReplayFast.packedGroup 6 0x230e17d82fd0cf23aba3f6ce0d178a230c3758ef71fe2220417082fb05fa074c26e8cdb0a0e1f643ef87ed12c23aba706cff11102172c45c4cdb890221325e2c4dd03a61bb417d82fd1176383481d88a302d22f1445e84670a0e1f6c3408cda978b19245e28483116a0f9445c4e0d917613740c18693004a0bdc00c82f9117e13cc3cd88bd0c922f1442681350906049c70b8e0d067222d23cdc4dd03a61bb4233879b218e141a800cbe51d8923062da88c09fe322e476b824511830f9c4604fdb85ee0bec06284ed07ad3ede15382049f4f216481d884a9ee342a486446f78de61bdc4854f3391e20f8c470486f90c63114437475b85f60bf43ad4cdb99b6213278bc4831e0719245e248798b3e21e277bc2f905fa18f431d8897188a22f276bc8b907d220ca757c8a30cee40ec45f4e9d82ea4392719c4df09922422701c48108e2380c47e864911e9226e17c82fd0286051444d4e0388ca11c45e288f49137226c62288f49bdb120c8124de1802e00540cb8180895b1b9c2568ca28d4b40041fd455d8aba19548af44db8986136c2698a588af737842bd457d8afa15fc37346138c2611e43524de99c6a37a413b8e028d4b13543524dbb94b62ccc4c28bb298db31b46f44937894213ca3f0c7e1126d36ce1d483971cc51f2e388865d0f9518b628c862c8bef17dc20d497399fe25cc735852f1cd1039617380e50146072a6d5ce13086a38326cac55d0c920cd26aac3ab006e0c12388c7111aaa376266ac3a919a9355638883a91b5d33561cb8ef6989b192422f43c5878a3132669c03b0609332606f838a88270be4194814d082524fe534893e998317ac12e441388be104c295492f9b1e06246f64011862a0044189490f925e01d403b890e925f24bc039899e8af715ec7364cb389420472284c50920cd1636052858d0445328e2fd841a9927128420d4c818a32149431946b78a4a106a320cbdf1fe118fe27e90c0815f02bc5fa418f8ef2137433c8169217a25848918fdb031e18fc32086b698eb08e40ab8f7093d327a46aa4c6d98da110c21b8e9698db3a7421e8e9098a71bbc0b584d117e930f660e814718c1027610f809d18e90fae29d83ea8f971f2c6ee83a91b6530b61b390d2982322dc013485190a2009a5f8c16117df07548684835875e0eb46d847cb87560ec478b471187560ec478946db8b020e32361c3d1190a0f620b8c3a902e115ee0f48de11dae09d470940b1806a07b48a280b08adb0ec41d48daa87d700d411783ea8a9b36ec6e883991e6514267c38f62862f36547578e6b045236c2028c0510a9a0c5a0b8c3ab074e375206cc0d91c663c2c2178f4281b32fc421d84251e0502d60a28fe88157291c26e8b828107020c62980ab13662fba055c0b5192602ac0418c5301b200b42bd809102e23f0400785190a12125c65940b581063ff462940ab8106314c7fe8c1101de06ec03781c901fe070c0418c530e8e069c06c802d0af615b4048817109fa324c17786c30a021e343cb8727016a419c1b68835124602ac38246c387561b0c6084171866e020c629836302e2324a2d2c1e5011a1c120b8c0511f6d020e041809102e2082401c85a517dd1b0e27d839107263f3465946c18036406a05ac0b52312023c636872b196515ee27e8057187914261c983db09263e9c3eb4363869e0242041cbdf0d8231b4115822919a6304463684fb0db632cc2bd809319aa13f48338ca307b6142401f80f900c2020c19b862919260f2c1b14629872618a43a1450989f61b6c65983db0a7e07a45f783450c0e324c1c986290a110d8e66a86d10dbe03e41b1836719460244664867107b619744bb8b768d833354361853f0e5632cc360856d04f61f2c608822f011e334c2c18711192611143d28c810f191c462c1827b007215b43958cb305e61b0c0f184fd190220148339047194630b43b687130122015c62d8bef0e223322640c767208e30b615a82bb04ba32023e5cf710a3e08e48518bef0f87082404846c1812230b40068c110132067c10487a717dd15b608381050d8105c6048820917de2f7c66a86c30b4a035c13d900b0ada19740b88cc90e22324a2d2cc2d001a169460846c38bd617a4360cc8113523302352c6ed0d4912760838431081b17a4206445d8c921172228c6c30d820ffc228849d0f961f0a55bcab702bd175617385d50dcd414e0e9908a82fb13a4871417982fa05e281fc361207d40ce819836897971fd45e5504f86da123281fc549062540ce819879882f305e4013503d870613a42d783ce87d70fac7ce503b82fe42b2345c6870d1614aa81cc23911a940ce02283708f3b1ec43ce502f8bbe1b9a3d1c7af0f4540ae38085e2a04b1c0432486709ebf018c7af501b802a01fa80cc09b0199405622a8414a0230f042de4f5f86c60212668c2f7061633421c0c573070130ae61590f507d22d0a754c2e50c961b9a087c0a5021d37fe0369014840f3d7c1034de19bc209ec13b8dfe975b3aa4756834b1a452bc68088af1175940562b08330a0233474688833d1a25403e16190ee9bc3378413c8e54a01714fc89945fb8bfe17ec37350038c9a1b9c2ff8462a0031ec43c84ff18bea17cc373469d8cee132c34e4fef81ba4212575c4fd09f62bac57683ff15d106360c686810f020ba27f6c6470c8a14aa7f4c0730e732d8c39c8fde9657)) (q (ReplayFast.packedGroup 6 0x14a428e862b072205a408c82f705f60bf41db903b09de3ccc264860d07263c420c5c39102d20bec17e818b076e40ec16684f0876f0f8c454418b85ee0bec80b8409072205a41f188a903160e4c1db8dac83170f8c0b488a9081202bc012801903160b3409a44c985ee0bec17e8ef51e5e10b479d4409815e05a425f84c909c20fe43ad88af059a21c21fcc39109ca137c2048876876f0b345f242dd85f20bf44568c45112902be43f811902da1bd416e88ff05fa0bec0b488ab207623dc05782cd10d902be0b584cf015d0b7616e86930b8d0b760b488ab10da089e16482b282d30b7408c86eb02d21bdc26c822708fa05b4891905720c1089e2cf887e842704d482041698d0213b474e82dd08fa084c0b488f7098a0eda0b4c11905ba14a428e81690c560bdc17d82fd0c1a1354820819f07a1084e74e82dd0a5214740b4862b056a0464011852711ae23641fc860d0c763fc411388831d9a084c43e44ed897e13b237bc11905ba05b431dc67903ba20a2204c4bf1d3a38ca16ec1690dee21dc16e8e9d09d63cca16ec16912121bdc43b8409023218ec47f82dd0de6130433e87d90fc61fa439e87891fbe3fc239ec73d111519f67b981d710bd102617d82fd0ce619f420489088e7b172c47846f783061a060b482b505ad171e0c188c289cb171c27284e111fd171e47084e311ad13b623e83b79f8605b20b4c16d02d21d6c25f873c83170bdc17d82fd1dea3cbc2178e1e82d304640c583b70de611f417b82fb09da23642da88e907d220f41e98fdb079e02a443884bf02d2414a276c3e311d10ede1db816d0e7a0fe626084c311ad0ede0c585b5023211f417b82fb076e0fe443688c1098e1f6c34083d301522c2a1fcc5b505ee0bec1fc43b78b6a0bdc17d83b707f313b41e743b789820464379867d05ba11f41db886f10d63f0c7f888610b961fa43ec8f7303ae21121dbc47d076d062e08c86f703160fe447d89050982171c39e8ff11112172c476473d88fa3f0a2e3c2f905fa1ee44808c45113e18f433e84c105ba11f43f587e910e61f647b981db114620fa1fcc18b07f20f9c47445c587fe05221fcc47d07f217142e388e5110a13047e18ff087f31bdc1fc873d07ce0b7408c847d11ca1ee444c863d0fd6228c435473d87ce20e21dbd05b02d9062e0c583e307ce236a0c5c8ed07e2234a08cc11911ba0f8c47741198232242c1f388ee823311f417b82fb05fa062c81d88b51162243437683b709d621d40e9816902321cf42c88c10876f062c45a890d0dda0bf417d903b116211f417b8e9d10ea074c1db8118831723bc47e847d00460bdc17d89070982062c419890d0dda19dc36183cf0b222cac41187df209a0fa443a80c510812cae37686a2906720cc0c5c907178a13b40c5887490bb0f6c595418b91fa130423e818b20c205b20c5c16b03a623f426087db0d0221742da82f705f6062c608c0a907a52f1648388ef09e62f1448688fd098211f417b82fb17cf03141e9859102da1bb4830905721d92f161f4884096570bdc17c8e1b085a381a42ec12710b9258617c82fb05fa38741ed8e149207164485c48f58a66044c2ab904291a30f941fa88ec91831bcc24d4081810209f231dc2f905fa18ec46048cb98524442464c145093d11a6294851d0a4e148c17c82fd0c7618f42348c451091231617d82fd1f4d230e1c8851d0a4e0bdc17d85bf2001226617c82fd1132311447347ed85f20bf40a281430fd9230631e87ec90df0be417e863b0c7a21ba45dc5cb17cd21e623e887920ca09f401188ba917f0f9c46448bd85ee0be407c850a8ee30d64775447d917e22f42328f0308fa23043b8848111a1230617b82f906d2213a23ec47f08ca3c0c23e885c917b23d4294851d0a4e148c45e48bf88ce380c42a48bd88f211a23d2c5410f4922ee3d384a49173070c37348b79fe2221a3d0c33907b635543d0837891030ce41a78f1e90f321e419b827d003e0064042487b8dda315a43cc023004a007c00c8fb10ee30bdc17c83688bfb1bb439e427d85ee0be42fe90371a6e0be417e8c45119a09f4155816d109e23440ea8b2b119509f669b82f7111e21e413e887b1ccd09f669b888105fa21e4743827d085a232a13ec87905fa3a1c447816d116e09f43b887831fbd22de21788ca912f131408448819a6e223c43dc1eb10f521e628e801903ed219e17b82fb05fa3bcc2168f2c909b38d42178f448fdb2284622890282db3b5c3f688c51fe222041708025003e008c17b801905f622e463480dd182205b445b88a310ce074c460887907a622f4054889711763dc442648a3916a008c17b84ed018a1b0a43cc8b710f21f6445148b78fda231400f8019004a008c76b8c69182222d445f82f7097e131c36180c510cd228e4268471028a007c00c8025004631a4608816d0fda231445a88bf0a0e114445d4879803e0064012802318d230440b68ff1110222e406e82e110f21c5a0b6c7ed118a22d445f816b02da219c16688a2916b13a43ad4879828a2132419c5b512c1108623284208fdb22d42c882f705f621e441987ed07a631ba43cc3e911711fb645a87ed10ce031443c88b6916b31bc37687ed10ce230c17b82f905f622e41f283e9116a20cc06283d1097e22ec35188230fbe0da4426846503ae2d3a4b0c2f705f60f3a44bc2f905fa311444b81431099) (ReplayFast.packedGroup 6 0x161e3d783fa88fb11f41e9452d838222e2294c48706e1149e0e985fc8a4714e43d0451d849a1902278c52d185513b611e84e084cf05dc13344e5879a1ff2271c6451fa9039e00c80e689c3161c62044df866e30920d6c6f30359133e21e8f768997073c66c44c98d0e1d0223ec3d908d313ac1c742379fbe1d7c11b44098eca1f421ffc477169d0fe637f90ce876f038416842fd81f244d41e942fb8046192c156426784ce0b1a17cc019036603040b742f796ee0f9c57b42e180321c0482e42dd88e2232213ec2390491089e36e86cf0ce107de77e8f9f084221320b6c35b0682351a08cc4dd0d45007e25e84b70d0613e200cc1f7003e05b411381d7003211f47ef81f707ce1e0c08c8fe511cd089e00c83e710a507de00c83f5117d068629e8306803f01bc4524019803e0064291820480471c04338401980460064155816d05f20bf4622847d003e089c042827d0cda0b740ea81a11202233c0a280771609068600c801f010a0bdc17c81a10a16223a0d0c1a1048a418a0d0c16d03aa147400c81f708fa0bdc17c82e10f061cdc0d0816302c205144668af104f62502170c16d03aa0ba216ec019003e089c04282f705f2142c4274227804605b415582f905fa311423e822710aa2f0c7e1885f097e13043ad8858844f0bdc17c836d03aa11f403782e90f061cdc0b08163028a226c0958892834301dc039883682d3190c2e24137988a121208ccf17004502be6718c4881030d5c75840258dda141a011c2fd05f602bc81d80810046075c08c86f308fa009417b801905f204dc09a886d10de0b847b987dd0ee6203c32f8efd090e31148838862826f02bc1668136815f020401181d7023204dc057816908fa22ac4538865034222d445784c11ee61f7439b815f02560b3c446408182321bcc0118169010222ac5db81a1804605a40a1814505b9020617e82fb20760684040847d11ee131c7e141a185fa0bec81d81190de6008c23e8ff10102068447b889b110e315c06e88e481030464379802308fa0bdc17c907500de413c13e40238046089c040813702320bdc17c82fb076e0db42b4885b0b6a03e41e943b790aa0464379847d0102089c09b88a3108a41343ee880f08d2198a040c169109604dc1668137044e22d404082e111ee131c43642e18982135c4384081826e089c45a811901020b8423e86f31ee641340ed883085c3046423e88f7118221b2040c16910961f74407811908fa1bcc234865f10aa04643088847059604da011c0af004a007c011801910a20b8409b8081117e233c2da83b6810302041fc81370b6a23421fcc2f705f622f41e943b78046149c1db85d1091a088c43c43b79fa204da170c081026e228c113c0af004a007c011801910a1020623e801f003212340404213824e2ada0d0c2db05c222da09bc0af02d2046423e82f705f60bf409b88d7115623fc81d86eb11ee23940d0886d09e60f44054911483430bf417d903b11ee131423e82f707d22f9c41d418b85c222ea09bc3b7044e10bc10981a1031604dc294851d0c5605a4012801905f20bec17e84f3207622a41ed81351c35089e10981a1031604dc294851d0c5605a417c82fb05fa3c741ed84c88427062c08c860d076e11142168025003223c409a89608343062c1db85290a3a18ac01282f700320bf40d08227084e084a113c02500320bf47a38441026a38b20d0c02500320bf421f842d088a04d4713418b815e062c11381a11d3a04dc294851d0c56046417c82fd09aa3c9c7a383db07f20ffc474422785ee0bec47083d1018a210c1f488f0834305a408c860d044e22ca0c5c3b7023212fc0d0860d088a062a0d0c1370a521474315811908fa0be417e81a11e8a3c741ed8487088e0fe20d0c1a1076e04dc294851d0c5610bc26782f907b6068c70d41a1815e05a417d82fd03410ede057816905f60bf420484cb0342132c09b811905ee0be417e84df0c1a0edc2708ee4876f183425f83b689bf14a428e862b05ee0bf478282fb05f23bbc267c8e907fe04641fcc8f111320fe442944cb88123a7411384ca881304dc294851d0c56046417b82f90812133c26584df0c1a21dc62a84cd1dd213861ed88f089bf0bdc17e8f111e0a124443884e318a9132e294851d0c5605a408c82f7116622bc30684cb1e21133e294851d0c5605a408c82f705f20bec17e903b116622a43068eee881314a428e862b0232009417b801905fa1024782860d10ee04d442f81271c111026294851d0c5605a417b82f905f60bf42048eef099313cc81d88a8881304dc294851d0c56046401280190c1a10c4478813510b904de294851d0c56046417b82fb05fa04dc7788efb0c1a10a41dbc431031711f442f867d03ae1fb483b41378a52147431580af02d20bec17e818b076e3cc421384c9026e0686275903b114d04de294851d0c560bec1db818b05fa3cc421384c9085e388c0d082f91e3632ec23e8f3505ee13bc1e9859102320be417e8487188a04dc08c86eb0812212444e81d70d3a415c7b9440982321bac0b4863d07f2214c46283df104a1a721fcc63d0cf504de23e885f11421bcc0eb8136876f046423e82f905fa183421f886710be121c622867d1142280c3ee418b804a006417d82fd031610b422281351c39062e294851d0c56009400c82fb05fa3cc421781351c4502be057818b07f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13145114131807604c47ff8302843332343958c62826717a42f581331895070e27e84fb190e3b8c6624133935230ea020cbdf043212fc36c86d109fa13ec35f81c3190a0a4c0108417008204cc6638427193504ce214883e80831b4436c84bf04321afc13b85b5094e010436886d9097e086435f82770b6a131c099421980820adc10c877a856f130427d828389ae094626a8a64838701040e1825105060f6c15b84c109ae13ec1f28a3e85070a0c266835484a332f4214825086ab13ec26b8a54856f0adc214841f084e32b46678361193509466578f4d04a10ade15b8435087e09447a68cbf193e0d8464742b7998e17bc656428389f6130452a4251888615e20e1c0410432070c3bd4219808213ec0fac4dd1929070e13b85b50386131c25341c384ee16d4020813394b60f9c528404184ee12fc0dd81c30266069c0628283008207d442082190082094465e835504ee12fc0e181bb0266069c063827b0172311a128c277097e070c0dd8133034e010436886d9078a1afc128404184320d5425f81c3037604cc0d38f53008210ac2208caf0806323a020c4bf038606ec09981a706aa0a0c13b80c507660f5c02082b7092f25541f48b24808312fc0e181bb0266069c02082190506311c24b85190a4a18c427f866d189d0ece25f81c3037604cc0d3804104320a0c3498c81092e183c62342198c2208641418277097e070c0dd8133034e03141d9884310810ece308821906ea09dc25f81c3037604cc0d380c509f621141d98bc6908b0a0c25f81c3037604cc80381a6908713f427d841521e2211210cc355097e070c0dd8133034e10ac0fa8f530082312a0fac355043207d2308c843050609dc25f81c3037604cc0d380c50c2213ec260884703d6251a423c4c10506184427d83e903d62bb2421c277097e070c0dd8133034e03141eb860f06aa0a0c13b84bf038606ec09981a7018a184415b81eb15b50ade15b884195d20fa44a242b784ea3f7c3bf8779056e21041f48983059a2532420cb97059a2c32307c2830c2213ec26281eb15e50f5e27d8bc686ab04cc2bc4283859e09dc25f81c3037604cc0d38251818a183a10cc4bf038606ec09981a704ee13f427d8579088610ac2208cc7193626a420a85ef05060efc1e58219191217946568337197a33745fd81e705e2015c048857307b614bc0888602826718443a38f4d033e048425f86d90da213ec0068c0110860d5409982510a92151435f8c1921ba305a128c25109fe303a1aac277097e21041eb8355182d094627d8b91039206ec12848439e9a04840068c0d085220f65ef8c18892300540108138826704cc41e849104ee12fc0068841077a302a41fc43f191d20f60068c0c8c2320f427d84c1107e29ac421861114fd210e27e84fb156520fe16788308c2320f423386fb098209dc27d883f10862aec30888ca908713ec55086e307ce2ae42da902a907f20f426084d509f62af241ec277097e06ec0e18a9d107a069c06283e9126920f653d812109fa2aa47ef87830e6e0b744d2483b95621314555483189aa130455e460f8c1e13042628b9707d2260a307c4fb0c360fa4307461b92fa13544c644a789f6444c5c8428787d225b2099c28702661cac30d8c5d045a30da099c133045e0eca143cc17180230341158491050d0ece6238491189509de4188277059e20ea13bc4fb076620f441b8831097e210c13b883f187e21142538c4b1a0e1cac7e6842718ba30dc600822d1525211627e84fb1e9a26a478a8c3c907f06ec0e190070e8e069a13bc831076612fc36c86d109f63f9c14b883f188e1afc7a9907b189609dc60e4843908613040f58a96908707ac54948418376070c0d385c90242003241fc1bb0386181c80281a6907b2b942608ae290770ecc27d8836894f13ec6258c3f094e311a41ccfdd13ca11e45bd4837906e13542608b8a86a70d4c4f348339066293c2628a4a906f2e0c2628b7c9067131c26e8b8a84ef12442158b7c828f051c6198c1d04ee30820a3c147191209d46304831876613ec414c82909ae38aa414ca4b0982291a1dac5250a3616ea1d9c3b3072a0ed21d9cd0707650ed61da83a719190ed61da83af0c0e302a412c057001d0ee62f485eb191e26a463b43b5875a0e5465c43b389f63f347f383b319320ee460343b387660ed460b48099206178a0a4c64302911fb62f0902e8fd737741148ed28fd316b42d9852a8c4b13ec07086250dfa1a0c35f86e70b5f16bc2db8764825b11c41f3812c8c4f00fc86b461f8c4e187c29547e391aa1a523edcb550902274a205c107085e102a3ecc68313151f461168ea288e711cc5c4416589d605d40b247b9934e3e82035c4eb017e0e141e8406780d6019a3b7c16f034d05960ef9054825f05ac84081650edd0006000800b025d180e8b1832487df14f430b860310120fbc5e9446b825611ac0a289b705d11ece05e80fe8f43013c89c468b8ab23f1200cc0190d1505e600c817882df00640b7467f803219fa3b2c0191fd91d7e00c8cca8eb700646a24659803219623a0c01922351cf600c901c8def006486c46dd803241a234ec01920a11a0600c8fea8cfb00647e440d38032034a33dc0191ec9170600c85c0804f0064013452b803214aa322c3c11a0117f62fe876c8c7b14e438c45fd8f660fea2e3c1050bd6215a2e2c1450e71) (ReplayFast.packedGroup 6 0x1e23280071ace02b6020808300021a5c019803b012204f4249878f0e1614cc0888101028e15bc1f785d90bd6070a003c00106ea00cc01d8091027a124c3c987ff0f2e1cc43c687b70a660404003806f028e04a2000c0330076024409e84930f1e1c2c2998111020200040568cb90bb215bc32b8bdf022504a608385e91f1610343308d5d0816073c84b81450e75044e0948cbc815b02440078001022604cc37186d1015904ce019803b012204f4249878d0e0e044408081470bb215a462e800f17be035c1ed8cdd064a0fbc00485110c51044e00080330076024409e84930f1a3dfc38381110202051c08985d90ad204cc1ed8bdf01ae0c9466e800907de14441bf41338dc61b442f1803305fe001c36f8cab080e459c28b85031f8219c41e982f68227044c007809082271b8c3688001015b178c019813d05fe001c1ed8b750a8e0f4a000c007022638140008bbf006600ec048813d09261e4c3ff878d1efe1c1c29981110202051c0078bdf01ae0f6c630832502660024005805b00b2316c30c837d10f604c2000c0330076024409e84930f1e1ebc3cb87550e621e347bf87070222040417f8007028e0104386800f17be035c1ed8323064a0024005805b00b20004314837d026214440b585470b9202b41fd85db0ad20fbc2388bc91025044e10c8c470b222f7c089809101ae00cc01d813d09261e343b382ff000e051c1d181a90b9208a463385830aaa411c63d82b50f8106a62a38006827b00cc00383ab072604f42a38c0a827b00cc1d583a90082020c34b8123182d044e020808309f633743228cbc82030d8c0194043806610b429981130f2e1e4c39887ff0066111401d81470082020c27d8f8b027a1982019c0070082020c01980450fde010a076c977016f2ddc1f4896a808703b40198041010602dc1e483bb0202010c7fe8c4e820304040d4842301da2f7c36886df012219c432e8284835304040198041010602dc1dd8007216a2f7c37186d109fa32b466e8cbd08920f6c04885e30bb22e62080c0330082020c05b83bb000e42d45ef8101195a32f466383db1e9a072461980d7012104060768bdf0da21b7c0808f4d012215e4338865d087a0a12080c0330082020c05b83bb0792051c6628caf181a0fac22640ed80660c6c00340b781da00cc3688bdf0dbe02dc33886e30bc6024408085d919ba1974654410181da00cc3688bdf0dbe02dc33886e30bc613f44f940ed806602dc003809102221b8c36885e3216a2f7c27d8101199e328465f8ccd05e217a42ec834719621cac201838718d6303c2b8822d056d02de61680068067010404181bb03520f3460380ed072202dc0a3809104e200cc12a8c3f03e603ac125822904fa318a125d153141507ce0208083037606a41e68c0704aa30fc13880b7063e32345ef8c9b049608cc0f9823918c509560dd82199c0a001a0d4c1bb008233f404140b7837601040418cfd000e08646488407191606ec04883431c0a30fc1aa8c07073e0c7c646839901da0f6c5e0814709f616d40d48a0b15422a9c3a687530dda1c1c39287d7016e016c02c8c56835306ec2da8355000e086464884071916381461f8c07063e32342c883db04aa08a402084fb1f862ca459686ed0cee1a8c411881b0fbe1de428381a91f9e075c15c82c913810d560dd804101060f3400382ef807e03e480680cc8377001c10c8c91080e322c18f8c8d07b60bbc5ef8c9b0772326429b83550dc61b4404885e3068606ea1aac3970ae60f6c37186d1066e02442f181110bb223ac3a486030e2a00241bf431f800e0864648840705de2f7c64d83b90082020c39586970246318c64c8c07045a15d40488111056f095c3fa84f685033e7401a915284ab024412a8bdf193614c40888007043232442038c8b05de0ee4020808307b6323439586970246318c64c8c07045a0ec42ec8257179509560a3809115d22bac6478f4d01ae308a10ccbdf08ca0eca0e4c4fd171906ee2ec8b5281db023c04682188087051c6668cb107d6303a003c41f0082020c37181c90da206ec00380ed04aa2f5460082b7187e0c7c20c80911886311c1408c5d01fe178c02142b781da107c12a8c0117aa001c0a382b70cae19b4048800d18c20d5c099844514710ade814800684ab1f0c07681470082020c5e6825517c210645f4828107d62fda140c0410502020a12ac35501da2f340a381c90376095415b87970eaa1c341148bd9047203fc123435581da0d5215bc04101061e943ac8be90d2e2fda12ac445085e2fec7a98bea81db048c20f80ed17d21f0c62341238082020c27d812281db010404191650122107c12a8bd501da30fa12ac1110a6a09541c9834f007a0c143c682090e0e3dfc1cd83db064a3e2402a8c7517b1095620f8be1041230fa076c34f02220e4c20f8501104a1e34383820904aa03b2003c007083e313c3e18bec800f0adc36886df0122001c33844cd88ce11e44eb44a796b211c44ea42938a7a0a4a21ac28b05b1107e0248e5d0dc6072436881bb0bc603fc12743d79f862b6a177c2ef05e2322a1e2c08b0445051e0a38273213a051c13986e303921b440dd85e3049e401c4d980fe828f09cc020808320f22f7c0a382731f050ece36884fd0dbe19c44ff43098c5a0c221aac00d17990c0e48c846f12390ade27e89fe852709e4837427789ba)) (q (ReplayFast.packedGroup 6 0x33d41cc8d5283471c0433886e10345087e6c7822d1c9d068e3808671204a068a0f8c08512360174160821e83df07c40f78519002a0e2a2c5c48d0949068e36a81a28443088417282c305821cea110c2e5044202742c587308f8734641178cee867b2bc419e822f0d5d15fe355857f0b7d1f0638086ab0b6215043b447b182a6048a3d5c1a509951d6665289991386320c4ef429593be270c4c88c5313b10a160ef82c9013904ee09d829481ef00fc80680f68143028440140f781ee0a12300c58f0a55132e16c875905ad104e0ef82d68233132c3799057023107660ec84130c011bc60ef8193018204cc26f46638de2198a308c2c70d1218423d2c4371c75172626b85c88f3b0b1c1db4793813227b489f478b85c6010c322c0ad0c891dee1a28d628ef31a2416347478daa1d1a0dfc1bf01390a4687b82912176037c02047698eca19c2255c2c5095637823acc27f058d0e4e1c98dbc8e930f4c27c4163994a058c39b87dd1fee28ca161c58b05851d1e2c7859c8e8b1a3c4ba469184aa1a42396c72d16c239d21c1c3d307b20e0c279415583360552035c02106ce19b4241806b082e1962142c03f104e0a123a0c1bb01a1098e05e80c5004e0b5c0bb82628af3006c2bc473b80821cc6154804285870b0c110472b82ca1a42392c06503fd1c860ef81a687431ab43418fa90741176e35685da896b12d420a47158b561bfc386c5b10d561bde2ce80428dd70b4c1348720876f0edc16b46af8d5e346c1ab8d488dc71b8c1b6461f844e187c15646e78c3e19c2371c373090632da36fc6fd02790b9e2e882e70e021d9402146d988ca325a368c10d04091abe6d38daf0696339a350c2a700851a5e0f0868d85621a2e15280408d03110417f467785fe1114820426384c60b1a327c57f0c8b1a24295463f8c7e194429543399bd20ce45dd8e96801f003c4e38471165d18d61f9863187d22c7a007c479001d0abe51e8a0716be0abc5ad461b8c36130426289828c53075c4884627843a009a308c68d0a55183e00c8c1e8bf7128435045f589d20f622f9c1a90bdf045c81045db8d6a010a2eac4f9126e0f4a2e4cbb509ba297221dc44508863c1a21bc43b087a10dc78845a584e20cc22cec6530c9e14aa181c98706051666697822b1a3916260bc84ba82ab2f3c06681550375161e020863f02a915f6333866b008515e6010815485230b040508290837f0b0402040e7837e07140738f971fb1155635586b300851506334866f00850cfe0708c08867b294c3fd8d41067a352a040cbad067e0204692433f867a0cfc697453d86da11641b9450f8b523b12286c0970191141e22285eb11e9068622290450341140e14d815889fb157c7db44fb81360e2c068851f1f9613da0cac097032913de12680410cf6051a26fc20502de19ec02044b98a720ea4352881089670f944a9400787f61eb43838f7f000e1f92258c3db09131224256c79d07f5124e3528500889b055402044498f1e0f6c2c3442f8f621da2213c6af0c81108e1a18e76883f06ec066441982de0102206c0fb01e60102205c40b1b2214bc6c7440b8a6a14ec6ec440783be05cc0d3440380320dfa1f5c3eb17350fbe0bc84b887d7137c1f48a88877314ec29f8e40876702f40134281845e0a021d1c4dd07ca285a1cfc5730b8d0e6e259837e865b0cb41cd8db704523aca1cdc22b045e365a0c5c6ed03150dfe2c4838e86fb12c4296437789660e3a1b1c815129d0d7e1fb897886ab25941f48b5686931d04013841d017a0d1e0bc8385014d0ce66f4827b04ea3b72196cd851cee08b4723431f9c9a36341168e9a852713742628a3e84bb05ec0bb8026839f028c1c641918e8203fa0c2c1df024501a611c858c80cb01a4032804080b30ce41d5853d006e17ac1788105088a3e44149827903221e343c981cf201206143b387ff02b2097430c81430cf21bac3518635100e169402c8744863709e40ac4191888a1e2c7ff81a0812302440c8804085ff0bfc18d8e2d087e382218dc4270852384a17fcb151c750ae60048fc2856f0adc5468a870b322a3a15bc59d168e167c5b5428987160e242c484b880cf150c5f18c810be617d413785b88003000403342858002189a138c0010d1509be00087ec81cb00040724255800215f2121c001095908660008ca2840f000486d409d800202720f9c0010ba9072e0008e008393000480141c3800209ba0ddc00118fd06a600085fa8347000419641478002081a09ec0011d5104ce000850c825300041a441238002440a08bc001022d044e00086f680bb000402e41118002090a086c0012045040600087aa81af000434040ad80023efa048c0011f09020e000810c8087000437340418002072a019c4771f85003e23389c8801b000403383308013442c419400180020034000803305fe00240d48bfd1e9a0d7c41e4009835200045fe80090e8e3002004c001008200241388c16801300cc01e85410082020c0008bfd1e9a303417f814709f616441d4881907461e4c11587ff18060ddc0d1872b18320f4c7da8660800f1444287837f00120c92000c00102460104041869706ea00cc01d8091027a124c3c887f90a662f7c0038cdd18323e9414440078122035c00780010246010404186970e5600cc01d813d09261e443fc8533000e010c05685690cba33346358f9b181d) (ReplayFast.packedGroup 6 0x31405e83c30ff634b41c782930ae216820abc3970f460f6c2448e4e813b020c5e8408f83260af416b40598c2a147c07d80f3104206fa01ec3370a16012c7fe802b06321852015c02b007a08ac396403d9a4a0d74758402b805608ac111402b868a3e4a004c7010dfe1b4c36582450bae03ac0ab80091ffa016469c81b3005600f473e832d015e08246c88e5104ba3a0c26581df026603fc06f8237053e023c101403d807a3ca473b82091a9500f62c680eb007a3a7c6c88d1f1d06155c02b839907b612b4192403d807a37641048cf4807b163407582b1053e0a6c1598273013a082479e8ee107320f6c146828f07f638f401e8f58813b09cc6a987311a6a0a3414783db1a120e046b6403d885e0562015c059036634e40048ffd048a1b2c36986ff0e02055c2eb802b065a02bc26582f103be04cc07f803d013a102c6bf8d8f03ca15d42ab823705360a7c1638d8105a609cc146828f1ade364c0ac85eb17b50276075803d01be132c11683b106f20ac41018e49053e023e28f838f058e3324169828d02c900f6115822f107900ae69c86d30b1a00f415d8d851cea344c737852f00560bcc2b9808f013a395c0f382b105360acc7c08273051a0a1473c8de305ae17ac0ac8105056a1db442b87130aa2015410142bb845e20fa01ec58d1a721b4c0ab80eb05620aec01e8d8719c2363c1cfc397096100f614d82f10b1a1b4c075839f007a027402b802b0a5e155c1598f8104e60a3414282d7056a0ec41bc8e591bca3a140f38159020a171c3b68571078a1c4a01ec03d1d010e7e01e8d1485770a6c69c86d3045e07ac04e853b0b1a03ac1598f81051a0a1416b82b5057608246df8ddb1af236941cb83db070317f40ac42bb85e233cc6758cf719be33942ab839e84bb0e643d142378e020ac204ec2bb082602720f8c2b1054a06fa02cc2450da61c0400480fd01ea01147fe8079037e23cc1b38059056102ce12e82d680f30a94158405980f2129201ec3b106f1002612286d30dfe1c040ab85d7001200f402c836d016601341c083d31d8a2d245898b4b03ba3fd43c387df07fe2d12059c36d01d639ac74f8d911cee347c1d5849307b63a0c15886d90b1a162a02cc1571366002407589731cd6364462c8e77006e35541d587970f1e1c9c3d783fb07b63a0c2c68e51011a02cc0c182d9051a0a3c13f8def1d46397c0c48058807b091436986ff02ae00f40f88237009a0e0614580b91c3210d416980150a32101c234838a846f091438086d302ae00f40f8858d06da0ac4246863c83e30db41e98ec515962c4c5a180dd0b9608da01ec5d7048a1b4c37f870102ae0024075803d136625cc3e6832d1b0a39842c680371aaa0f4c737878d0f2e1e442b9808f1efe1c9c3fc83810166168424784c5030613d4739403d8bae091436986ff0e02055c004803d136607c4122858d0e02363c18b8d7f03ca15d4159828f1b260bc4146827f1ade141c6c041f193660914116858d12e639146aa878d0ece1c04158829b05660a3c146827f04e6394c6ef81591c8500f6762803d136603ac2118d831b0e112c0f8442381d6108c1bc8e62884700dc7f985230f1a1d9c159828f051a09fc15882731d0a37942818e58807b26cc6c78e810a4639a2004c0eb03d200f40048449065a3ca42c68422889333fc0f48449084616341048c488847082427d4009807a2a7c67f81e901d603f407a8423065a36dc776858d1aaa0eac1e98f190f2e023c39380b303060b5c3a48f25212a0022211c42301d62a7c1e98ec50e2236c43f68dc08e2303ac114881b06d201ec03e84650e22209c75b4711811e0f6c1fd8b79163e1ed44c28c14889339f46ec8f130e2216346aa84491e7900f6117803d06da20cc41fcdb5041233a2419c22f045607a4419858d015e20f61048d9e90670f4c762881a807b03f407a803d0847428c03081ff054a147c02080a307160e3c25483d8807b03f407a822f045607a407583d31d8a00f441983170846366201ec22f01d6369c01e87430d4a1e343b382b11f020acc0f5829b1b720a3413f8d7302b2368a419c81b00f601f4413d0a303fe3ee4345481b96862b2c58983e107be08da211c03d03e30f6c352415782ae07c440d8ffd08463a7a40dc1f1067a26cc44841f183e2142c7fe82230e5b39d41ae8d1284470d0c1a28d1c83e307c47fe8223065a0d0c10f43198a323db20f8c9b30e59055e0f48157065a0d0c73e822b045e07c20abc3190446055a18cc319067b0cf4794835d1a950cf61a183451ad10c66117831919e60d0c674431986ba0d146da4223866e246c11185190631055e0f4833d01fa206c530822902ae29b240dc1e9067a08ac117815703e30cb41a18d9e82af0cdc48d81f10446004c0ab44fb903613ea352c3a90d4a3fca412cd2707b6349240dcd431a811e8e1ed83fb0f463e2227dcd4b1a821fb46a9425f877e13ea002c00504bd206604d83c309520e2240bc67b056120562e38e5490271fec27948038722205a3fbc7f707f51fee16c82d704fe1d123f7c539087e1a6c7b047ed87b61a943a147d781f234c23e9c7d3071e0ddc7d78bdc8ef7348c1158d108e77344c1158d248e3b1c74790835b1a951c761a0877a8c7b129446a86d880f31a544ff40038c7a398c73083db07f61eb43da8f7f0e3a000c03c437987b60de43d183fa8e63))) (q (q (ReplayFast.packedGroup 6 0xa343904157808a3d7a050c0030b6616b42da80150036008408290bb01420b0c14880430b3a161c2bc86510fd1053e1728093004e19ec020810b82de05dc16b4105814e05bc0bd82d681270b942f085df0b561c32048c75f004e045c32c407997062c844c28a4680b313cc3614057851e19c2006c0010dc6003202ac293193a290a01ec6d30dca178a017c24511a900ae14582b280131b344174007861e2e02001c24511aa000a002c2d705b209841634003807a03e40018059007a012401e80f900060cf400485e3048a301407d85cd0dca175c0758007009601e4002802f0056082474187a3072a0e4474d819500ca30d2015cf3d0f460e541c8802b1ea900be6a987a3072a0e446b2802b834a31c461a4007807a03e4001833d0012178c12280fb01e6173c2e685d701d60db44b9800700ae00ac10485571cd6200c28087190f1a1e3c383870b227a15bc22384710cae122c74a402b980a001437280eb0ab630d40a7801300360194378881f076e0e440bf87a30ac63cf2003c33d01d6347c27d809b1f1e158c06280c3076e05fc27b40059ca21f5c1048ece800700f402480090bc6091401e8c0501f603cc07c85cf0dca175c075802b00061cec591852f0ab630d414d814f0026015400d806502ce082472381e50aea1bc440f83b7056a0af40bf8e570ac639bc1798093000e0f24739802f020a1d9c0028090820b0e443fa85a109aa07d2048c2bd1cae0ad407d80f30ece1c1412c810504e602446f1402f8bca17ac34e85491cf1001e737809305e60e442ba81e50a5e39841e780310972140425f878d0f223dec7bf87050ff2086c8ae810b0b423fbc2049080800700f407c80090bc60914602802b01f603cc05485cf0b9a1b942eb80eb0ab630d40a78013003600740328167005e14bc2ab80070412000c03c86f1103e0edc7be839107920af40bf839f1c9239fc72c81570fea168427f84d50a4e32520abc55705e21c1c12b913d0bca17c4223841d1cf5000e07585d7007a03e400485e3048a3014015802f0b9e03cc2e68c350ab6053c00d86e501f601942978557000e015400980031f1e158c062815880070e7c10485570a5e0bc46d98e631efa000c7248501103e1e343c78791079e1c1c12b870b0ff212fc89e856f0b4211bc0eb86750c12439a003c6e501d61bc41db817f0ac6088c0f18006805f175c12280090bc6173401e80f90dca03ec61a80650036004c2ad814f180a00ac07985cf01d616640ab822b0a7600bc378881f00f20edc1c883c91d6a05fc12e8ec90ae60f6c3fb81eb051e09da0abc6e501d6055c378856302b305fc1db402f8dca03ac115802f1d5a1a9437883db076e3ad40bf8562800f08ac003415782ae3a0203cc3bf1f1d00f612280090bc600f403c408f872e36fa03cc1b31a721b9436b80790ab630d414f81330f3901e663c801b186900f600485e3048a2b1a016c22b045e367a004c2450bae1ba436586d30dfe1c0400480f9005a00f402cc059009239da02ccd4b04123ca201ec33d007a016403c808f01d63ff41048e5100960a1474187a3046e0e4440f840c811f012c0758ecf050a3cf43d18391072a207c3d58f5480f30cf41b6804905e225cc0ac85570412394403c840d0152182c0c9808f046237bc16c82d71cbe1d74139828f056a1e1475185c71eb6085456141599e2600c430582371c7a10340c9808f05b20b5c7708273051e0ad40828f590342330202cc03d067a03ac698805900960a146a987a307220e5440f87ab1ac901666b48557007a0bc419e8d410a6601640248d1e80b303ac27d809b0c1608dc684840d0326023c3fd82d905ae34d41c78273051e0ad42b885c71ad900f607d80f303e100b600480f90e021bfc36986cb048a056402480590e7600f402581e71c8e079430582851bc639bc01682f3012601e42068193011e207c16c82d71cae098c139828f056a041402a8e790e1e1dac660403d8e7600f44b981e71cc20ea4408878d0ece182c11b8de3081a064c04782d905ae395c139828f056a04146608e7883cf08ac1048eb082b3175c12286cb0da61bfc380800901f2016401e80fb01e603ac17881e71ffa182c142825f02b23df40ab8e811bca14bc2ab8237081a064c04782d905ae3964139828f056a171c74241598456082475a8df9072e0f6c1fd81eb02b21eb212fcffd0b32097c111cd0d04463452142c04b077e207c11b840c84bf155c297804b03c608ac12f800785e2349c4128573072e001a12ec22b0a763ad47688ec90ae60f6c34d87f683cf002402481e684470e5c3d141e781d6175c12286d30dfe1c0400480f9007a1b2c02c836d03ce25cc111815705e203ec054860b046e06ec2068193011e1fec16c82d704e60a3c15a825d0aae0a143e98fcd0ae20e4414a82af0a0239b440a8f6a855f155c3c6878f0f221c1c38587f9227a15bc2d08447159e0aba142cf7d1d0a39642e38de484bb393c7348e811d4215d41d488190fde3a6211bc1bd099602ec0608816844708ac52482091d5a07ac7f9860b0f1a37e40acc76705660ac47c0827f05363b440ac8ea683cf01241b682f101d61dec4b983a903ce343468e85750f46155c68a860b19f200ec7f9878d0f1e1e4412b870b0ff215bc2d086091a420a3c31682d9018a3e3a0f3c3a901d608ac52487430d4a1e4440d88250ff2) (ReplayFast.packedGroup 6 0x1514380828f0ed216b4819402f81220acc04882d905a605cc17181df02721c042f185cf005e00341b6402f82721c042f1800301220ab41698d3b05b205cc17181df048a01bc4d980f901ea01f401780410cf60da409f82a108ca237c391806b0b1a3b14110409181220852085c9a1152a0514110409182720a2c147827f01fa03d403d807d01220ac417280f902160f4c152825d0081044e051802682170ac417280f501f203f412290a3054a147c02081bf0216044c08280268443268439c8a76829f09947e183e314f1024638082ab1bda00f42f1854f012219642bc882b039504e6122826305060b4c16c817303be17842ef824501f203d403d807d02460ab40a582a1029e08843a281051a020f0409c87208507091413185e10bbe091407e80f901ea01ec03e828305620b940a78221020a028c3454283848a09a6155912682d312fc7e18a7d14de29ec0b48a6684cb3f0c53b40a1a02e36b2001c0a11cba000a128c26504d20ab2118c24d01f610343ad8724842705e425b420383e231941018cd683e3130414141ad837a029c33d415f8a8607c20a3c3691b2a0954373411382f2073a06ec6ed20fd028605081ad02261c0412280dd028e19a423280030bbe16cc2da848502be0b6416982ad1f7a1e2c09e82230a4219cc46a846320620aec25f83c70a163f0c56c8b1713861eec58e415f814206b40898701048a03740a384850cd2000c2ef85ad0b6a0aac0af82d705c63ef414f854103ff0b140ff87250026006c07d8c851f75080e2638985175d057e14680c503be0b2415d81b91a7206cc07f83c70a8204cc06f80530462159c01341478406000a06ec0a1035a044c3808245000616cc2d685b50b22177c3b280dd05b20b4c8a08fbd0f160a142908ded0ed2105446a846506da0f1c15d8121028e084c12881d70522057c0a28b3b0c262b72148c7330e6e071c3ee8b4f165a3fbc5644251939627244e88fb31369084e59789c7166e225c5984147828e084c0ea82e90f061e1c39b87df02be051487f86991771084e0ee82e90f0e1f7c7e18b4f098228320a3c1470317075417487830efe1cdc0e3903505e5051e14a8fc281bb000c0d680a10bbe1c0412285b30b5a0a3c3b480dd21760b0c2a040dd81420a3c6f682ab051a000c2ef81130e0206b412285b30b5a16d43b2876908ca0abc15d82d70ff6329417185410ce609440c58291028e0b7c180814302d22c9c59c8a2f01ba084a0b4d1190eee1dd43e3876102d23fbc5944301939627244e8879b131d062e6528af9145a2cbc59289c7166e2b1459881430c8605ac0c5425185d21e1c3ef8fc313321bec1808699209a0942180c77f038e1e0c3b982f322322bf47f78ac085e72b4c7f78b8e857703140d98720855f0a341e383cd053e0db40dc8d3903660b5c2a0813302ca3fec19a427785b20b4c0b9901317c5044e07c81ad000616cc13b913502250a464de8afb141e289a0a3cac91442283c4d84113849a02840d680030b6a09dc07e80f50522177c2a08701048a19a42d681130a8219a4242814705b20b4c3d882ac828f0f4422782ab053e0b5c11881970a42051a14fc2c91f7a13ca14ac9fb098a2802149c1430e710a4607a80fd04ee06b4050807b00fa093412280030bbe150416185b505220b6415682070ede05bc0a783c1014d0a4612282ab03fd0a16147806684ef000c05081ad040716cc2d685b504060a3c609806684071c043b441ad800606b461c820304ee03ec1268245043509de0508277035a077c16c82ab000630e4122820084ef000c10181ad187209140dc821a84c723541b6425f875e0e541d38da884bb028c12bc10b004d080e0018245035a30e485141f580ba11320d6c0030b62028435585ab0eca05de126826e82b3136c41441198026079c00040a181420ac40fa82b3051a000c2d985ad0b6a0b942c8811907960ef41e385df03661c8412285e1194a0b5c84a859d02b2010c339856102ee06b410182570de609745188c6484bb1a8c41187df1f45095e59a89cf141e28d2101c59105d242e43778781100e1a7c26282030c1a261452c42038b92298a0d6cca5040628dc59b8b41035a2742101c2e90efe071c7e18203173a3fbc56b42038982131c52f417788ca0dc436c411981420ac40fa80030b5a16d4172859105660a3410185210ca615841b6850b0db209bc339823105921a3c652817704ae2c6c58e81191451095e17487870fbe095c14990b884af2db45b388c1148508c639582d68407028415881f5000616cc2d685b505ca1674111852b0406031416b868904dd080e00185df036609142f082030f1604cc16b42238eb634e210dc2030026079c03241f585620b94001821b0a8a15fc05081f504de195412288d50a51086e05081f5042b00bc1b641f585620b940508003048a024c61c802f0db20a9c152820304de004c16181e702661fec15c8b8683e3190431541e7903e06ca0f2c1e511023b9c1a18f0883cb0d341a08770814303d407e80030bc2177c12280612252235485181ff0a2e147c2af810d012615fc05083bd022601f41b4814f01463da402041a18a6615dc1804113923631cc1bf8377022605947de82d68143091489480fd01ea000c2f090a3021a01840ff85df01f2145c2bf80a1029e01141e884ab0d1905de3ac89d882b316743c582b305ae)) (q (ReplayFast.packedGroup 6 0x12044b542378c62254211ac93107d22a42118c3910a1d08862b68f0b075637420ffc43303fd086e5b783e912d108562ea84f90c0a0e0c2954201840210dc6d542039bea111476342019e0e3c342218e0a83ff10e43d240a184be02820fec42b0d023c120f3c3650a11070e2328d5e83831bbc4ca82ea837f170422f41b98d3a18020d5d0410cee3bfc17f40aba20a02aa0d1c117043102ae05584d509ae293a050c0a1202e0e4a0c2c46508ea274c5a683dd147505ee31f804282e7144c19d857a82d71d943b486a7008505a60518388829f0afc13f81c2823b05d408e413985b20614169413383be03d403d807d0831048e1a18d4c823b070429681730d2104360ef80c501fd042602583c9032902ce0468280815b09542a186a70b7d024e50c8ab0807b05bc0594023840209340864003807a119405680230dfe000c17a810905a20ab4159868501261afc25f8123090604747e18ade8247008c37f803d05ea000c08482ad012602b416886850d7e12fc23281230fb23f0c53e899d14f6285453f8145176e05ac228412380461bfc01e82f502120ab404980ad05a21a1435f84bf08ca000c0a7410980461bfc070812302120ac2091c02301c21bfc2f1824d0233177c2d586b90f8100f601186ff007a0acc15880e10213024c2f1403d807a0ab407086ff174e138c2f186470db902b601182cf056602b401182cf055a000c049866d08ca1bfc69d85e31fc60e7408c40ad80460b3c156803d8c960dec27186a90c461a7436f402f83261032011c023005e123401782b1007a008c12287e30272000c0d1810907ca0e8c553402f807a0b6412282ab0ab600f4001802f015a0914011870105b20aac16b8465024613cc171854103fe178a091c2d70ff605fc347858d097612fc7e1899d18be2a145078a14823b3f0c53a40ad8e020b64147817b0ce216b42d98764807b00bc01e8023000602b4159879f00ae0a340d540ad8006008c017803d0346077c06280ff01be06e469c81b302660914380816908ca0bd4334848502460aac16980ad0476047415d804d037e1b0c1c7804f1f7506fe2d3868f1f7a196c34e826f0f42153a08ec2d30e0213ac08e87231a7623541e3850a823b0afc08e85a51889048e156828d0576059425f812303ce2b7a0d1ca8f133e29d487f8a8a82d31c0401e802f018a06e469c81b30266008c0b48fc70a96178c14281a282d300f401780c5037234e40d981330006008c3dc832f194e2a3c53a8bc31515048e7e18077133901764d08a9b14ee43fc549403d80461c2401e8023091a091407c802f00ba0f6401e82b10046000c3f1846d010b12fc035405d807a008c246803d05620b9401785ad000616cc2ce826f0046246c12290f70bc2177c1598f8118e61f8c236805d0ff6080c084405d851a0b240b282191ff607dc8af81e5151500f60178023123603e407e82450e02048c022808502d2178c01e8c7900ba07f43fd81bf09e60f520fec175032e06fc1ea416980462c24091c701005e008c48d80f9048a048c1e983d90b1a06fc27587fa82470914091826905b1048e2c8816908ca00bc01180f501fa01bc001848503fa048c1648153055907f6169828d055605940f3899d150a29cc53d81d70cf220c406e41e79f8626bc418829314e105a6380802f0046246c07c816907a60f640bd84eb037f158c2f1417b8e020b6414788c682d31c0412290f70b5a16cc3b4828f04ed046625f814e80d73f0c02b402f8046000c5b94023823201ac0118003048a0acc146827f005e05a42328d3b00ae06ac16b8fc3097e05ec118817f143505ee0d9817b07a906ae3b182ba805f008c15882e505660a34035802f000609140b484650356077c10d80570a2e07f43cc82f90ec63d9a0d5c02f02d2046469d802305620b94159827f00d609140d580fb00961e4c11b874083570b5c69d8245000606cc163858d08ca13e425d82b9046905a6035816882f716341634169848a23541b84119805e04641e3806b079606e42d685450046000c15982b1135a015c146859d057609bc16b868f04063f0a08cc02f0a8a10042bf8c390bc2177c035802305620b9402186550a52046419a4139800606aa035c023005e000c07e80f901ea01ec03e82b102ae0d9c15982e50d2a0a340d5805700d60b5c345817b04ad01ae0b787630e41015e541899d150a2b3c53d4023805e000c380806b0272178c0048d3b004611940b482d9055a077c02b8223061613b437582e0831707542354169805e01ac38081390bc6002469d80230cda120c23280030b9a0914146827f0556015c185865902d20b5c08484bf031618542c683d483171d14135841682133f0c084899d14f6049c50a416982ca05a415d4057829e2e7c56640238b9a1c04122802300ae152431985f905b21c8c0ef86151a72138209cc06b0e0200bc00182450bbe15140df914105b20b4c1428ded02720dc423286690a823ef42bf83c70576048408489af1062062c53d41099f8629f44ce8109150906fe01785450bbe16440358701048a000c146828f1bda04e41b884650cd2181c0dc85410ce60b0c2bf82af05761fec65282031f86037454241398a8a1c041b080230ed21b5437085830b5a365408cc0130232079c0ef84ca80d71c04017824500f6055c1b3806b012330d42f1406b80d6450414282fa80d7) (ReplayFast.packedGroup 6 0x3d4056807d01fa03e414681a30562022c16482cf044e04cc0d68211021604cc09f807d00f603e407e876f000602141b383d30495021625f800300de153417084eb05f20212085c0f501fa0ac411389fe8117068c158827f01ea001c056807d00f603f407c8003066e0d94070810b08ca0d9c4b983d31d8a153c13e808a81a70bdc020408b849201bc3a381fb01a6163c2958605194a25fc4f483431df2045c1748739065a0c5c01387830282040c178803b19a6022c3ab878d0416078c382410b81c2068c1588007015a01f403d80030d2a09f400182b101fa03d407c806f035a010427e83fb07aa392c252854d0215089e03d80030caa054c17f870300822ffc1d541a381ea01f403d80fd01f2000c0d1816f044e19f413e80a686330f8c5c942f99f860be459e8b07139a429c39a8b6285f30f9c59689c5161e166c0eb80dc844f01f40d1828d00f603e407e8003026604fc16782ab01ea02b402f811704fa089a125c06f12fe27a4170824b0e71089e3b7806f044e0b84762836705d633ea170c97f13d220e439c4227897e0f4c1b38227094a0b847e187ce8347068c001827c84970fc418c4227940a0be473841a381ea01f407c81a3037a029c2e081a3037a0aac14680f5015a01ec07e80f903ea045c113824b08023b141b382eb1fc6132a200c07d000626ec0d587990a2e409a125c4f90d6a0384356833a844f0f4c1ea83670616089c175858f097a1da437e84f2834703f407a8041051a02b403e807b01f2000c12584fd17fe05e41fd803d0dfa0dec7f181a306ce0e840d589ba87330e6479c424b87a60f541b3822709fa0fea058c281006a02c4125853f1eb10e7e250838707130eec1b442658a3e409a056c00304fa02b4001813300fa01ec07e80f501f2099415882b3035a0a3416790110edd0996056807b00fa000c0b7813301fa03d407c8265055a081c0d6876f1fc24042132c0ad00060b3c155823b9f5a409a056c003000e09f403e807b01fa03d407c80ad06ce099415882b304760d9601e868a84cb000c241866906ca0a4413285bc86cb0b645ff855484cb0aac148803d0ff601042bc8058815b01f403d80fd01ea03e41b282b1056602b41b48545077a09940d6838886cb0bac27e837b007a132a06bc0030b7902b61b485452065018e0fd80d6800f018c00384010cd602b4142c247211e093a031c00708020d9403180f501fa01f414282ad20ce054c7c38041022e05e41cf440780060922200c0ad000e0d9460d824f050a0ab420082a5026510061b2800705d6089c14282ad0dbe0b621fcc2a102650af615082bd00810a1600382ab1ec5051e0a18fe8815b001c05680f51ec60aac1528fd703ce04e2056c00706ca093c08c8701015a16cc2d682850ed102b6031824f0bbe001c380811906ca055c61c80ad028e0ab201fc21d0cf5001e003803f0492093c03e80fd01ea03e4158815700c6090427e82a500820fe41ec83fb8bb600f21fcc2a5071301040f3803c85ef04fc4bf873913d1001e1c4803f0492093c03e80fd01ea03e4158836502ae018c1528239008205e40b489e91d8a3be417b84a508f6001a1c4c03f049e0acc15885bd047703840f3c2a70aa90176001824705ae17441c485e2807f0174001806300fe00fc36082b102ae079c11d43898ba217842d985ad0b3a07ec3c5423b8006091c1b2815703f6309a101cba9098a2e8a0f3c003048e17441fc8153047e08e40f381971025079e1ec81e70d8506761f48a7880bb0acc147819d0006091c2e8806300fe00fc36082b106ca055c11f869709fa08e41fd9067000607847c383ab0d961bfc2f0800500ba0e24050419d8006091c031904905660ac411f84fd054a08e4167906700c6000c03f803f06ca055c7c3820300ba08843e5897680bb017411d84a4832f06740cb80408407000c12385d105261b0403785e1105a0c441378219023a128c02080a1039a08dc02e82e90f061d5c105823b1f86086c1008203087e11041148d7c87f713f42ed84f887bb0f9455143c58336064c02043c387c62a8a17fcf8706ca31120fec3e10e2d06ae0d582ff088607f21e0c64b0ce105ce0b98338875f1c6c2928c9287570df40d1434193aa2d642388340874f27141f389cc87471adc1c7439f8bee31321cec411189904f61bf856302790e567c68b8507ca27d21c9c4a1082d0e361f68dc287072b841f38ae68703193c302437987c62bba1bbcb4507ea2dfa095c9e902560d0e4bf89e90df62fc21a0cb1716b217144ea41f395d20f9c57a411183e62084088433f8dbe0ab219ec6a905d50cee09e86d082d7138c39e816a865f04f4156425585ca192c12a432587620e5c6de431987c61882187c2e50ded0c064cb8a1113990be623c846707ce27c2179c3f515590bae36a86cb0ce10b8e2ea83d885c33f0c54042b995022afc4d582b915690b7e1e985fb07b105ae37e816a8587146c2dc42bb949a0f9c52241638e72058c59f42b98dea11ca157c1fb0a550a4e00b902c852303842aa40ad8e020b94325813d055602b417d4283926a09de1f48a9c84d7018403f4269887a10ea132c003067d037e06f87b283a7074c7fb426389420eec28c838d0042146c20d425f84f6207212bc003048d00165ee800483cf158483381e7081e1fa2122cfc3092d08ee11d83e916ee12044f0423b9226)))) (q (q (q (ReplayFast.packedGroup 6 0x66336866b0032199c34a81e522fa101406c80590c3a188c39e806280b3320415b847d05b100662a1825502d6019a007c28f0017001c00582ad010e000c07c891b001e006402c805b0b0a01fa02dc6df07420e3202cc6fd0fb204f41e94019800e002c156808701ea022a007c00b055a192c00380870006092407e80f5001e006472d855480331bf4325837b090a054c622804104820eaa007c00718e6002c86682ad010e03f407a80f9000601bc7d685bd05b204e40b28153054217b40e5848522be12fc0fb80188017003c003808701c2000c07c8c7312361bf414682ab00c213f408085db0d060dfc10c800a801f003c03d80a505ae0a340038087000603f407a80f9123633c472d8059201e0b042a08041027e116c0fb805b080a01741ac834d1b5e39a41178f12801f01ec05282d70556001c0438003049203f407a80f918e6246c02c8231201e0b0411e854103ea003c1c640598ff6016427980ad071902961558007010e03e4001891b04ca11f41c5807f9d8a0e3203dc2ab00f61bf4355810080f70aac0038087000608ea02ec06f07ea045202dc2f3151500fe29282c280330d040b983d708fe26e2007c64908ba199402282e2801706ac1e880a106ed001e00580070032000c0078f80805307ec3f4401980163e04124800b0cda199c335800706d21524127807b17fe147400c82ad00c618ca00cc28f0015003e33680a506d1002e007800b0566006401f870105090066003800b05660ab4095864b001e1b0401f82fb04de11941b38019048e07ec18885b30805006615982ad0a8e1414325826f0bbe1c0414986c100de04640a7900f048e0b4c0fd878b0e8a16cc20b84ef014206ac0a0400b801e001c19b801901a60ac434a82ff06ce017412785470d82002c1c88ec517ae02b2005c2b10d2a0a14374897308ca111c14986c100de002c1d184a107b208d42d4838b046e0cb418b857105b6077417680b705e21e0c3c48757101e083c105856503c61d0c3c687070fca0c8c31b83df0d92179c32f400b85621a5414286ff0dd2091c69d89730a9e119414d844704e601bc1e98235046e077417687830eae1d8c13f8061047207ec03f832d062e06e401480b7060a1794207820f0f1a1594383876706460c9c1ed800b00b6096c4ee83531db502b60b880ac80bb151c00c80d30562195401f826f05fe003c14985e1000e1a542ef82190d063ef412184a3209619cc1be859106ce017405082d7034e073410d8237016e03dc1438b7881ef18340e040d38032003c6f6824e81670fcc1f1895281630fcc18140ad906a3c3c1d88dac8033003c00c80a5808a09aa02fc8690ba501762f085df05621b042d9805f0b5a095c1878061047e0a940fd807f00ba100c0cb804507a1006600c8007090e0da200cc00f007e1c0400c81190509006601f870100320aac00782851872409a042ca691279006600780190dfa0a1402fc5b5049d006613f8273001e017c146824f0e020294003800f049e1c042eb83910cae0a4c360833706d2091c07b828508ca19a42e886c307a2164413785b30486123c042867300320e6c0d58183034e15440e6806f048a125c17487830eae083c1058535034215bc3f987f10faa1ffc27381c10c2e44c42f48ed4814b0d9c1858c1b0b5a1da203ec1431601017e00782930556017c3608007007e1c0403e83690cd202940cb823f048d02963d384f3010a34ec2f1854f0b9e0852042c26f201e1fea03ec367078e306a01fc24f001f001c07a80fd00f601f401f80a505660ab4095800f010a1a2a007c07b014a0acc156864b015a03e4007836707b202c45ff85da8163029407a82ad01170a9409c400f800603d407e807b00fa00fc05282b3055a09f4325808b06f603e407a80fd00fa081c03d82d5001e0fe4099876f0672052c25f83bb07ae0e4c0fb408b857a02c2007c0f901ea03f403e820706ea01ec00182d502661dbc275814b097e0eec5028393001e10846a887870efa0f9c04540b185d60b1c1338112814b00fc03e807b01fa03d405282b10162054c17f8041022e044a058c0a5007e01f403d80fd01ea000c03789ff0162021406940b1814a121c1c880ad007e029400189ff05620a34139807d00f603f407a80f901d601bc0b182cb01c2407c25284fd054a0ae42ed8041021605e405881cb0ad202cc5574163856203f407a836482832dec4f185c5164104560b1830081633b0c7498dcf1c6202340c480b0814b0a3401f80ad00fa01ec07e80f9000e0aac08a84830c9211747e38665037a029413281a302820e7c3b741a38c92038437e867f0085050617584ca822b0aac146807d00f603f407a80f903460454099876f09d615e40a041a3810a09940208579071504560018249055601f403d80fd01ea03e40d183670cde19a41ec811501c2176a08ac25d05ae0a7c0fa823d0229068e155807d00f603f407a81a30dfa0cf408041a38556097416b804103ea15e408b8389223a0506132838e821737347a783b1021502ce0858c6d016610a42158e3481673aec6e280b31e85042e6e68e911d8202cc7a7408b961a42945c8408582f205a201fc0ad00fa03d407c8003010a0acc1568249007e022c085412b89061a52085c64b01f2000c037837b06ce237c17e8ec5137604ac1c1408b8c9611941bd403f82720b4c01f81ac810b) (ReplayFast.packedGroup 6 0x376c3d48017008a2fe46e78425007209cc13a83a51b4900e66798039020e14ec0f48591011e07b2083c1070ea61cbc129815b17f2373a049c12b1af200e41d68dd30a7607a40188591072209ec0498431091e043c016874f0ea61d4439787ff1f161d2c330412b875a113c6e940f581ea000c0f3408f80d200b2018c397011e0eb479b81a5011e0eb479b8031072213e2049c27b0a6e17a4218849d0f7e1edc3aa880502561d3a018c397075a3cdc66a8109043e0e440188cb501f6024c2ed4031a2b23cfc02580e12296069474080891c4209ec0688099006208ac3f3899a843f0e5c1d68f3707221ff2047c3b1011d067e292819e81271b84049416f89a605ba012c4d50049086600c810c81bf006406f4105802a0412006c559001904f6172813c842f006c1a341d7806a034a012c1d708f2009210ac3f1063108461f883e314ad04ee09d8211006e10ac6e542118852110c6ba420f8852340a105ce6503ff07fc6f8842b1d1d07fe21484431bcd07de1fa83dc82ab05541f283f5174107d654e859b172d0406267816a806f0404709820b1c8214e40fb83a91c7e17640fa803703fd07d60fa80491be104060808e3f1ffa1ef2105c0191a1638fc1048e5d1be107fe03d8dfc83ef0d3c71f41f59c7e0824080c0191a1500de2ba8d7d006e08b408041f1925e3a620f3c23507e60f8c49941e58a8a0dca0e7c1170691013600183a6806300c400c8d2680633ad40f28e49006201346f9403183ce3aac1ab85330062079472482171d721114183878d0ece386414582ad039e0a6c18d8ea483cf07947fe8e4883cb3ad400c82091a4d076e2a18f99181215f4184403b89ca0f3435e80d6806f00ec01b8d7c81630c4c18a8517016107660d7804083a30acc1e082ac839f146c28b826c82273b6450e80030225072e7e18b1880b3403c02c41839ae235ec1158d6e8127019427e406b8796384202bc06b00ae060c04941c19f5a15146178610824707041ae812283833cac1a28d6a837b121c661848c810f000c04341af88ae17ba081c53b0205060e26b84d5143d05ee036802682c3359474d82091ea9057e59283e7166504fe12086a08263000c0b1408195e2020411486ae823f00b4057834b0659040e0818e9f0a6e3a82081c5350a6214bc75140ff87060fc41bc40fd81fe038c007402d9cfa087c0168e7c81eb3be41f883c281cb077407240f184563682073c13f079d03960ed86288193009c08f80c881430a2425b40538032014c1b9848320ce0db2029c24f0bbe178412680530a8602842d585b50d4e03d40bd848720650286029824d0bc2057a029c5df049a014c38a82b080a700640294079925624b449d863b1271014e159828d00a601e415882e504e60dcc1b68487065214f422a80a10b661fa47e988d5047e08e41e2837306da121c22a82b10caa0ca40998391035614f40c18465066e0f440738e5d01ca125c12281cd052a186c03982e90f0e1ca43c187370356203413b873902c206bc08180f10262343a050c1ab043606ac0dc4079851a0b5c13f805305620b941b9836d054a0a9c2b0846503c2121c22a81ab223a01e42d983810fd101e6067807901fa0282073c60f0d85014e72e828d04fe139402981bd05620b941b9836d090e0ca429e88d501ce065a0dec37306da13e415885b30b5a167424384f30ac2183c3f441b987c60fcc4b7416f898613645d7411f82de047a097c4d1025d002e232800a82c70fb40b141ad875a0c920d0c14d0739063e376818e820b006c082400d8dca00320cfc51b03b106361788602831307440c6418189d218920bcc2790b8d05ce0f88cd682e32dc43f040a7837a0714053413b9aee375c2188dc680b30164021405f8276017c104891e827b106c11f811681fb04f407e86da82d738bc7a884311e81059615182bf0085058e1c683f11779053e22a906680ff053c03f415596d60f9c5ab414f86b60d341ac8d3e814f029c2e0414b93aa01cc4ae414182ea12da09fc11b145504f62c081ce820304042d1413b94123c04714842d1c1d04d61f48a3a82671e542d3852a8257167c30c41198e02000c1424115832e13e2066c0cf019a006c0aa411392420fa450b410b8aea034a080cf95060903f604f804081eb109c35382710db9036634282d081a714ec2b581ec816f06a420a40b3816608da058c013066502b64ae83e91699029626684a680cf0074033408b88a60c741b84087934626aa041c0c3076501fe03f8d61069e34f203fc35d06a23c2203dc239001d01be05889ea80cf006c0c0806480c7364c3e88e52808f067c1268047027604d407980fb0105018604c80d080bb0c34061805280b7003c071810c80b308f463c40199366001e1268006801f101c123400b83fe0802003c0070e12002c7c0800b05660ac4003808701fa03d407c800f091a1e7c00c828d00b237fc34a4059800633c411081e5080a07dc0e585f5071900660038087056603840f382b0801f002c1588007010e000c07e80f5001e157472d801919e2054c22f80410e060eaa00cc00700161232007c007010e000c00582b3056203f407a80f918e612343cf869503ca1014007828d0442000c0fb902103960e342ff816505be0012007c087000631cc01f9021125207da005c007010e000c12480f918e6246c005800f055a433400c81fb0f91)) (q (ReplayFast.packedGroup 6 0x56404e816f0416083c09382091c6d0186030804b011a005a01bc0371e96110c714408da2aa145c41040618c0e00bc00f804b00c20224067800302b203d407f89e902ba04940d54051a2aa146c06f841b08ae032c08d8236805f452400fc02f034a033c025802f032a00bc02586bb01f603cc7b781d900ca009c04d801e805f00bc8aa86070a3601440d0909b1a76093a028c17501e603ec05d81d9014100be02580cf01a231c438f80f301f6025c2c482130bfe076200bc02f0336095a008c36121420d84046801700223d2402890d31ab5014602882091d1900461b08010811b0d8422a80b0806308ac085401786c2014481f90b306260c540088fab185a3d7428b851b00260ccc22a8031002e362468b8e8b076203bc2ec8b4700062562018c361062a004c18985170666115428d80511f5630b48598f5d002240fc0e98017802e00c410485d919da340c12f822f076240e40858d28806300c46e48e291ab23d2c077827b0502023481c8ebc83a7345c1ae8e8a837f0cfc15941b5861e0b9c15841b1906220ea0d5cdf71bd608ac71c41a18096079a0c7c0670409054633381510c3a188c39e412d83ee04b20c6c56100da08e20c4c15d148a000c1f4892482730acc156864b054a092c09c4187a0ce01b40fe415f85a607b43914037885210ac01b415d84220aea09ac1351245023e047800e82b71aa430e8623001e1cf411e41518d621aa4021414d80ca0812047c13f0561002e0058201011e063471741458372086a096c3eb00061252095c1ab00b904860ef80fc81bf0c8420a40db846601760af805d0242099c06d8d510f02201c3c387df04d2096c07183f10df2006400183e7137607d45cb89ef03a643f426e912308ca366c0968b91161a068432480df06560dcc1868027017a087410b412180ba096c071800307e20f9c4dd821914a1036e0a2812101b6057c02e81dd00060f9c095814d03e62e3c528815d13dd053637c818121221e1c3ef8b8f14a227bc5c884710935051606d8269090619241bd826504b9050e0ef8019025f031407e412183be017400c812082570fc44dd412181fa03141f880031375036e00181210256120406d412b82be099c02e869303ba3f7c3c1880f0f0a200409085690eae1be428a86630d8e18dc31c85dd0b2e164c09583e711c504ae09587e5100a18640f5820c8257078c106412180ba0f9c5ca408b816a106a02ec00315aa038c0af826901162ecc02e8a051f8636ec26c821916fd01760af800304d22b5404580e3042a2dfc10c82631b76120c32480df0656017415582d880bb09a4241800317662b54071821914b613740af8fdf0f0e1cfc156828b0242062482c836f02ce2c445d5828d0d1e068402e86270995048613480190906057c156828b000627f4581814315aa038c10c8a5b09ba099c7ef8781100e1e1c39f877f03aa23e4090815b00ba04ac05e812f0d8a1b1c85c818f19c60874588412f9fbe0a743c1405d80320172095c649004e06fc0d083fd025e2eaa06fc01908c20dac0da8151029a0c3406f80268117000c071808b1606051410a8b7f043204ac4ad81a3055904ae00189fd02863f7c3c187730df604ac50981a3220e2ec20a2c00313fa050c7ef87830f8a1e1c37d80e303aa0b6c5028ba51f8604ac8558b93042a0f845bf81b10432061c52d408b800627f47ef87830f8a00640a2864b0caa2ec45d2848701150516001814508ca256c132837a828b000c7ef87870fbe1bec0718fc3172608545bf821914b6126c5d58241097e1a0c871800301c6086452d80191fbe1e0c3e287370efe27f436f8bb1028a2e940fc81fd061a030c81e83d9036616dc26482ae83fb009c20883ee828b075416d814505ba114c0c381fc84d3000c1348b5d07ca2e4a134c00307ea1012133c0031449099630e86230e7a0cf411e426392b636ea12ec00315aa096e1f38ad082bf000c0af419d924e0fa4528416b833a24b206cc0d90d7d024e0b580931eea00da116c183045a08bc6ef420f9aae00dc1078d04849b082c09d8229045e09320b5c09302d600dc2148e24849b37ec765842b1d7d073e12681ce80b3093402c409d849a02720d7c24d035d04fe126813e82cb09340b240cd849a033208ac24d022902de12680b684af093420f4067849a019a0cbc24d032d068e12681a284ab09341e24253849a0cea125c24d0aa909261268290805f09340174247849a176a121c24d0d2d08f6126857c847709342a04065849a019211cc24d09bd08de126840c830309340c04001849a0002103c24d04e107261268206837709340e441a9849a06ea094c24d0351045e1268128816b093408b4043849a010a020c24d008102964ae8b1713aa2d6405280b4846309342f9422780520ac20ecc24d03b1088611084b306c508861fb836282e705cc26384d709ba2eba0c6c4410319087e126918301d2081a0f6c6d50c89058e0b1800309e107a63e18d6282bb051437d847102b9076e12681da83cf0efc80c418d887e00da0b7c215137504ae5f7849e821f120c1b841078e02423a080c2b5203d01f60a2807c81270404267844308563d12047c20104d2002c2208f50808b0f6c2b9818c807305bc41b403187620e4401882971b1d00c60188391075a374c01c8dc904c61e6400a8017075d00e60958d79075a374c01883910126) (ReplayFast.packedGroup 6 0x1641548236804b000c1ca896703aa1be484887870fbe0f9c0b18003028628ec01287db209a1012012c163000600940aa814312ce0e540448b510d322d32044ca3b09d206045a68089030a416a012c003072a009420240d98032047a066ce37041237aa062c01b1a75018e03180f10fd5014e37f80a0805302fc0f081a8803f007c00d8b191fbe07743c387df00a629040668b6908ee0ffc7b98b6b0982058c1668b65151a1e5401482250aa6004c062858a819b2c647ef87870fbe006c00f89db004a1a645b5816316ca1bf40ad87d880a7007c26b805313b502e60018087024e2892026c01901b6058a009c28b009202e47fe8e19002600aa00acfc30099004e8658013002a145c00c80fd03be0ab4325801b03660b6416886fd01b20dec3428059048e0b1c371833102c60f4c659813681971bf404780d8812f01b42b08096815b1b3c05040a78e020282004c01b0011029600d902a8143000c00d82848137091c0cb84f2808b17ac022408f8d5a04fa03ec21d00b1014e23c81ca809f0b2c0df4043824e051201fc01b020d00ee02882b080531a0c0be401f8136093a00ec66f0e05006e007801b003a028400f401d803a16d400f8053078e013c1de83cb0bc200642e8801b1ffa00a416b82d900f608fc84a828f020a05cc01d9067016e0dc4232803f1f8605aa01dc5ad00a60f2c1de830d014e00ec0854029803a16d400f8053078e013c2d683cb0bc217442a285ed00861b54014803b08be04a4668403b8ba2014c1b084830376089a014c01b003e007400c85e10ba200ec24b906706e2119404783fd019a04a40e6802905d21e0c3e280a500fa25ec0a48948814b27e40a489be811f00742da801b003e014c1de803b003217442f0830d07960f1c2d6804f0a8a010c833837108ca125c14186d51ffa050403d808f007a04740fc851d007e186c14a807d80e601f2047c465092e3ff40d381cd05ea0ba401f87830c360a5439b8073213e080a03ec07d0e7100ee00f80190076020683383708077007c0298545003a17842d68043010200a434486870075020600f805308ca164400d8545003a17841de83c70b6a16b40218673010200ec0a080e507fa023c05289571312252c1748c31029102961f48b2d15fe051c4fb408f89aa037201dc01b003a16d423285e10ba202dc01d816b011706c47e1408185920ab201dc01f00a600742da83c7009e0f2c00c801b1ffa0b4c147820f027603bc30d807b0075010e2e881b4807f091401dc20b041e04ec11482091d91007e00e85df0bc2058c2d985ad0b6a006c2c8801f06aa37fc03d803b001e0884072803f054a04fc15580290ce6258c0dd80f7014900fe1aa822101ca0ac4173867310121354056403b801e0b4c156816503f6057a00fc01b02c600742da835f04420f941fb891521fe25ba00ec24f0037000c00d801f003600ec07f849900f6000c00e803f0ff60b64147828d01f6003c0798233011604aa00ec01b011e006435986ab01f6010c00e80808037023c07f8019000606cc07e81b703be04e413f801b0a8a032c35986ab008645dc04040cb83820b5a00dc0ff003203f40db808f000601ec09c828f03be073469c81b30b22006c25f86bd09961b543398dff0222119417581c28037000c00d400b8016017200fc0c5018216f4079801f059e0ab2047c241001d006e0298e5d12ce0e540ea800f01c600640b1810d05d21e04403807b03660f4400d86b30d5616dc02183b701961cf2021c043011d0206129808e8037014c4b3812d0b223eb40aa87fb09961bbc64286730d46006c02a83310101036e06d8370828b003c119805d028901d60a5807700ea245a092c0190a15014e07f805281e3018c11780f082233f0c06e8b2d07ce2cfa085c30d01ae334207fc10b0d561acc047800302b20ed408581250492038408889930d7a1aac00c80ff047619240f285bb0b0212d4049809a82b3042c092824901c21aac15380430561049608586ab0d660ab409f800e8223042c00c80ff0006050c16786b30d560acc15681d10476037c74486e28217000c2de8143000600fc00c80ff0216043c02781110c0e0db446a80fb1ec608cc09e812a8223043c0858003003201ec0d9800f04660444001804f007e03fc00c854503ca0db480a812a82233e64265410f89e6042e03d87fa81ff1ae4001828f03b503e64d58171150203fc07c81431532134c55640ff82262a04556847920b503e67e18aad08f226aa06fc1f9001d036e00b836c813b0c7c04e822b045e367206bc64d033d001e145800681a326b402b40cd8bc2177c11f8230819709443bc40b193d2000c48983e913c1028602980a10a8a15fc0bb8799002613f2050c54517e631442de879900260814153824a813b37541148eca80871bf42d780428137036c00740978662120c19a402f835a00bc6ea401d802600746388190811b00641b8404f811a014c027828d011212440cc81c9047e087a046c0d702860a62042c22d030637bc1148dfa80c324fc042402f835a0e6200fc0bb0cf6095200bc02f0096064c0cd8017003e018405d800f0cf6205c15686690cde0b3c16491551ff20442030d0b3009600bc00b81c503360a5c008915500c2146c0d782ef00a2033408782b080a331142ca402f852e033c07c801f01f603cc001804b005e05744f487a900a2))) (q (q (ReplayFast.packedGroup 6 0x1294048807900e1004e7eb80168023001c00c846506e200447c0803f11a90046232800700123ff400d800301763de403d80bd010a018c016843d0182023a004c019000a001c004801b00060f64275837306da419c46a8fd708b208fc04d4007814e0ac4010800705160044053848d0f3e0114001801b00d21292008c00700ea029c002800300360f5425f80b30066021a003c02100320a2c0538007091a002e14d8273000a0e44001801b0bae07a40178cef1a32358c00580350062098480f8d2a801700141c880030036175c0f4802f19de34646b18d331f3a00d406980310e9a1444695876702020962003c0a70f3d0016003801900160084145800508ca000c00d837101ea0174035832b006e01ec317809880171e7c002400782c6008415580070e02001423280c506e202e410380b6800b0014001801b00163b1400982b31f023de47fe800b000a000c00d854d0022005437f803b00de121c22b807b001e03d411f808500c604542218028802b006c0444013801600ac0b18483018a029401f806f0b860184011805100fa0354174877f038e3fbc009801503160072015c0050016006c001854c8017006c00581190565002e0158189059e0314002800b1f8612fc055402b814e016401580b10006006c03d8f7900860212017c0030036175c6b18cef1a9e34642b981d68053000c00d802e804f027c051804e800b001407a401785661c0419782b2800b001414581ee800b16a400780a1007e1bfc11f80050ff618bc00d8003001e00fc02e802d0182018c243814501863de40a98085032e110c04e40058036000c007823f01421bfc062838702d2147c2658821032e00e404e40038032029c1588003002e01fc1b9807b054a031402980a9001e08fc12a87fb0142132c02a86e902ce021c5fa80b4800700a403d8049018a005c02980a9004e0db47b1806d11aa053c7e98097054a028411f80470566000c3748077018e013c0b3828f000a017c0b9805b17ea0232013c0c5001e174408b40238e020aac0114021814e0aca00bc04b009a00840418027002d020e0148083009a008402580bf02f60dc2041c04d0042012c8598027817e009c06f80c28043029c010804b102e095411f800e809b012c041804d012a0284380804e8187029c158405788ca015a055c0ab213600e2060c0630cba129205ec9ad1bda1ee2005c635001502ee00d8c1a8173006c2f140998132129205bc5cd0c3d02460778d8b0412373a01bc6ff211e0242014c037007a003c01f82b1047e0a9412a4003800600a205ac003026902ce00189628127000c0b5408f80062602046c00303390226001828480eb000c03a408780060882041c00318f901f600180e480f3000c03c407780060322038c003050501be00181b880d7000c03740678006186a030c00300c1017600180ec80b7000c24b4059800608d2028c0030165013e0018242809b000c28640458006243a01ec003049d00de00180ce804b000c074401f8006078200ec00312e1005600189148027000c4a1400b92a2000e00181df003204bc098800b0032016c001400b8016006409080028017000c0ef80f30176030400c818d01b5000e00a82b10026000c005803d001d002e0098003002a0acc1588019001e08cc1118237001604240fc808302360174147828d012612341b080508017004c00a82b30562000c00c8223046e003c11982cb051e0a3400586b5011d002e00d80e70255000e00a82b10026007c0018015056603840078233051e0a341588013103e012c15382470256002c0a7804c800700541588013000613d400e804b103e007e152823680070b5c00180150e060ac402c8012803b0054159828f051a00640078233025606f400540158036003c00a82ad05b2054406540158556003c119801301e603ec024801904fe0a341478f63009a00941e4871f003a1bf403582cb03020cf4033818f0106154405a8015041e017200ac4650036007c19b805d006e0054105808d00e2078c10481031dbe3d5c79180451e6d00de01b820903fd007e001801f00ee0e5200ec01305563d8c012804d079202f4061800f048201ec147828d04fe08cc07980fb0092006416b87fb056a007411d82c50d1208dc032814d0b82073c2a8805d041e082c1048173003602340818edf1d923d5c7918e370aea0bc40bc401d8026009402683c9003600640018371003e055438e8123194e1a6c0b6401380260a3c02740138032013c145808705560a3400981b30036000c00782d70466034400e866900fa132c3fd86d71ec60224241817300ba13cc05b809d041e044c05c80cc81a3006400981b3010e0bac03d84ca810f013c03d8086811b0a2c00d801902c1021e145801300361fec068817309e60272027c2d9002701ec007804f05a20a3c1468233076e004c349808d05620a9c1238086813300b432e8062810f017400d8087013a02142218062810f00647ae801b000603ac07c83f1154a021c0898569024e07c46fc8e3d1af20ee4405408d8032003c02783b705a20a3c14682330026006c37e82ab1ec602240d1808d0cd208ec123868300ba02dc105820f049a021c0898209024e00dc06640898036000c00f80d90259013e342800f0482013a012c019024a0db400fc003004a007a01ec0190186088c11b81f9007901663fd817f0132) (ReplayFast.packedGroup 3 0x64254800d06d9002e004810f014e002c243800700320204005c2b1000e002c1b381570d29002e158800700160dc40038f87000a000c00d83d5061a0314004801f0fc6009c0c380d70279002e0038005061a0ac41b08009003e31147fe800300360f54062802700f6003c0b9800a801f12bc03281fc8017027402b400980120a3c0038019018a257c00983708013031400480ad002d002605382b1000a006c00380030016121c0a982cf003200247fe830b051a003c11f807b03f6065c0998011015e0214031809d0886019c039829480230044045809280170b3c008801900123ff400d800301760ac4164800b00f6)) (q (ReplayFast.packedGroup 1 0x7c002801b0006001c00583d907a613cc254801906da00041b98385090e14f4020823f00490036002801b0006001c00583d907a6002405284f3003e) (ReplayFast.packedGroup 0 0xf4029800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28339 : (runProg 6 (evenMask 217) (s28339,get4 s28339 0) p28339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h76 h83 h84 h86 h88 h92 h94 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u94 (R u92 (R u88 Z1643 88) 92) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u83 (R Z965 u81 81) 83) u84 84),(R (R Z5041 u76 76) u106 106),(R (R u83 (R Z965 u81 81) 83) u84 84),(R (R u83 (R Z965 u81 81) 83) u84 84)⟩,⟨Z2090,Z6036,Z2090,Z2090⟩,⟨(R u113 Z2956 113),Z7098,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4328 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u92 Z1316 92),(R (R Z5370 u86 86) u96 96),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u48 Z2261 48),Z6436,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3152 127),(R Z7269 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,Z4684,Z406,Z406⟩,⟨Z1733,(R Z5632 u106 106),Z1733,Z1733⟩,⟨(R u48 Z2466 48),Z6740,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u127 Z3295 127),(R Z7756 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z669,(R Z4887 u106 106),Z669,Z669⟩,⟨Z1896,(R Z5800 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2732 113),Z6904,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5091 u96 96),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2138,Z6120,Z2138,Z2138⟩,⟨Z2998,(R Z7149 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z237 65),Z4468,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1370 92),(R (R Z5392 u86 86) u103 103),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2326,Z6584,Z2326,Z2326⟩,⟨(R Z3200 u30 30),(R Z7291 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z459,(R Z4752 u86 86),Z459,Z459⟩,⟨Z1783,(R (R Z5718 u96 96) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2531 113),Z6763,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,Z7789,Z3373,Z3373⟩⟩,⟨⟨Z715,(R (R Z4943 u76 76) u86 86),Z715,Z715⟩,⟨Z1932,(R Z5836 u103 103),Z1932,Z1932⟩,⟨Z2774,Z6945,Z2774,Z2774⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u83 Z1162 83) 88),Z5154,(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨Z2154,Z6198,Z2154,Z2154⟩,⟨(R u63 Z3036 63),Z7172,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z284,(R Z4544 u96 96),Z284,Z284⟩,⟨(R u94 Z1481 94),(R Z5436 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u48 Z2349 48),Z6660,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3232 63),Z7479,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4816,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u40 Z1823 40),(R Z5752 u96 96),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2551 49),Z6846,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,Z7833,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4994 u76 76) u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1958,Z5914,Z1958,Z1958⟩,⟨(R Z2805 u86 86),Z7014,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3716⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4132,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1262,Z5178,Z1262,Z1262⟩,⟨Z2240,Z6232,Z2240,Z2240⟩,⟨(R Z3095 u28 28),Z7248,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z331 79),Z4620,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5551 u103 103),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2366,Z6714,Z2366,Z2366⟩,⟨(R u127 Z3259 127),(R Z7630 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z589 u28 28),Z4865,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1846,Z5776,Z1846,Z1846⟩,⟨(R u113 (R u83 Z2636 83) 113),(R Z6875 u116 116),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3540⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5021 u76 76) u103 103),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u40 Z1984 40),Z5992,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u88 Z2900 88),Z7043,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z986 20),(R Z5046 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2105,Z6068,Z2105,Z2105⟩,⟨Z2966,Z7131,Z2966,Z2966⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4360,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1324,(R (R Z5374 u86 86) u103 103),Z1324,Z1324⟩,⟨(R (R Z2292 u76 76) u106 106),Z6448,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),Z7279,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4708,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1737,(R Z5661 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2509 49),Z6746,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z7760 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z689,Z4893,Z689,Z689⟩,⟨(R Z1919 u103 103),Z5808,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u113 Z2743 113),Z6911,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1082,(R Z5138 u96 96),Z1082,Z1082⟩,⟨Z2142,Z6148,Z2142,Z2142⟩,⟨Z3009,(R Z7160 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z247,(R Z4484 u103 103),Z247,Z247⟩,⟨(R u92 Z1377 92),(R (R Z5397 u86 86) u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2330,Z6594,Z2330,Z2330⟩,⟨(R u94 Z3210 94),Z7444,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z474,Z4763,Z474,Z474⟩,⟨Z1799,(R (R Z5727 u96 96) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2537 113),Z6787,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z7794 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4947 u76 76) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1936 40),(R Z5842 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2779,Z6993,Z2779,Z2779⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4072 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5159,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2191,Z6210,Z2191,Z2191⟩,⟨(R u127 Z3050 127),Z7194,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4560 u103 103),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1532 94),(R Z5463 u96 96),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2353,Z6676,Z2353,Z2353⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7483 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4831 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1827,Z5759,Z1827,Z1827⟩,⟨(R u113 Z2575 113),(R Z6853 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,(R Z7840 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5006 u76 76) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1968,Z5950,Z1968,Z1968⟩,⟨(R u63 Z2820 63),(R Z7024 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4152,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1274,(R (R Z5333 u86 86) u106 106),Z1274,Z1274⟩,⟨Z2245,Z6328,Z2245,Z2245⟩,⟨(R u92 Z3107 92),(R Z7254 u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4632 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z5559 u103 103) u106 106),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2382,Z6722,Z2382,Z2382⟩,⟨Z3264,Z7737,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R Z4869 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5786,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u20 Z2665 20),(R Z6881 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3557⟩,⟨⟨Z864,(R Z5026 u76 76),Z864,Z864⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6000,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2920 49),Z7048,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5055 u76 76),Z1023,Z1023⟩,⟨Z2122,Z6088,Z2122,Z2122⟩,⟨Z2981,Z7135,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z207 1),(R Z4396 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u92 Z1328 92),(R (R Z5382 u86 86) u103 103),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2300,Z6552,Z2300,Z2300⟩,⟨Z3175,Z7283,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4740 u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1757,(R Z5690 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2518 49),Z6754,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z7765,Z3324,Z3324⟩⟩,⟨⟨Z702,(R Z4911 u76 76),Z702,Z702⟩,⟨Z1924,(R (R Z5818 u103 103) u106 106),Z1924,Z1924⟩,⟨Z2753,Z6915,Z2753,Z2753⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5143 u96 96),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2146,Z6164,Z2146,Z2146⟩,⟨(R Z3015 u106 106),(R Z7164 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z268,Z4508,Z268,Z268⟩,⟨(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96),(R (R Z5402 u86 86) u106 106),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96)⟩,⟨Z2340,Z6612,Z2340,Z2340⟩,⟨(R u94 Z3216 94),(R Z7458 u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z484,(R Z4790 u86 86),Z484,Z484⟩,⟨(R Z1814 u103 103),(R (R Z5733 u96 96) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2543 49),Z6791,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z7807,Z3420,Z3420⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4955 u76 76) u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1940 40),(R Z5850 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2790,Z6999,Z2790,Z2790⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4088 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1239,(R (R Z5165 u103 103) u106 106),Z1239,Z1239⟩,⟨(R Z2212 u47 47),Z6218,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3061 127),Z7200,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4584,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R Z5481 u103 103) u106 106),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨Z2358,(R Z6692 u116 116),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7487 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4850 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 Z1831 40),(R Z5763 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2594,(R Z6860 u116 116),Z2594,Z2594⟩,⟨Z3493,Z7845,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5011 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1972 u104 104),Z5960,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2841 127),Z7029,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4172,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R Z1287 u81 81),(R (R Z5345 u86 86) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u48 Z2249 48),(R Z6340 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3118 u116 116),Z7260,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4648 u103 103),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6727,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),Z7742,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4877 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5790 u103 103),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2700,Z6886,Z2700,Z2700⟩,Z3566⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R (R Z5030 u76 76) u103 103),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6018 u116 116),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u49 Z2932 49),Z7052,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,(R (R Z5081 u86 86) u106 106),Z1048,Z1048⟩,⟨(R Z2133 u106 106),Z6100,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2990,(R Z7142 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z226 65),(R Z4440 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1334,(R Z5387 u86 86),Z1334,Z1334⟩,⟨Z2304,Z6564,Z2304,Z2304⟩,⟨Z3189,(R Z7287 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z449 65),(R Z4745 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1762 u106 106),(R Z5714 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2526 113),Z6759,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z7774,Z3352,Z3352⟩⟩,⟨⟨(R u94 Z709 94),(R Z4920 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u40 Z1928 40),(R Z5825 u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2767,Z6938,Z2767,Z2767⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u83 Z1156 83) 88),Z5148,(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨Z2150,Z6182,Z2150,Z2150⟩,⟨(R u63 Z3023 63),Z7168,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z273,(R (R Z4524 u96 96) u103 103),Z273,Z273⟩,⟨(R Z1471 u30 30),(R Z5409 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2344,Z6624,Z2344,Z2344⟩,⟨(R u94 Z3221 94),Z7467,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4797 u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u40 Z1819 40),(R Z5738 u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2547 49),Z6839,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,Z7813,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4972 u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1944,Z5856,Z1944,Z1944⟩,⟨(R Z2801 u86 86),Z7008,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4104 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1257,(R Z5173 u106 106),Z1257,Z1257⟩,⟨Z2224,Z6225,Z2224,Z2224⟩,⟨Z3073,Z7219,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z315 15),Z4604,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5532 u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u48 Z2362 48),(R Z6704 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3255 127),Z7604,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z569,Z4859,Z569,Z569⟩,⟨(R u40 Z1835 40),(R Z5768 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2632 113),(R Z6871 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7852 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),(R Z5016 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1976 u104 104),Z5972,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u40 Z2871 40),(R Z7034 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3758⟩⟩,⟨⟨⟨Z163,(R (R Z4272 u86 86) u96 96),Z163,Z163⟩,⟨Z1298,(R (R (R Z5365 u86 86) u96 96) u103 103),Z1298,Z1298⟩,⟨(R u48 Z2255 48),Z6416,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3128 63),Z7264,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4663 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5601 u96 96) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6731,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),Z7746,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4882 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1880,(R Z5795 u103 103),Z1880,Z1880⟩,⟨(R u49 Z2717 49),(R Z6898 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3589⟩,⟨⟨(R u83 Z960 83),(R (R Z5036 u76 76) u106 106),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6026,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2947 113),(R Z7079 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u83 (R Z966 u81 81) 83) u84 84),(R Z5042 u76 76),(R (R u83 (R Z966 u81 81) 83) u84 84),(R (R u83 (R Z966 u81 81) 83) u84 84)⟩,⟨Z2095,Z6044,Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z7102,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4336,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 Z1317 92),(R (R Z5371 u86 86) u96 96),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2276,(R Z6438 u116 116),Z2276,Z2276⟩,⟨(R u127 Z3153 127),Z7270,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4692,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1734,(R Z5635 u106 106),Z1734,Z1734⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6742,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7757,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z671,(R Z4888 u106 106),Z671,Z671⟩,⟨Z1905,(R Z5801 u106 106),Z1905,Z1905⟩,⟨(R u113 Z2733 113),Z6907,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5110,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2139,Z6132,Z2139,Z2139⟩,⟨Z3002,Z7151,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),(R Z4472 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 Z1371 92),(R (R Z5394 u86 86) u103 103),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2327,Z6588,Z2327,Z2327⟩,⟨(R Z3201 u30 30),Z7292,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z463,Z4758,Z463,Z463⟩,⟨Z1786,(R Z5722 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2532 113),Z6783,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R Z7791 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4944 u76 76) u86 86) u103 103),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1933,(R Z5838 u106 106),Z1933,Z1933⟩,⟨Z2776,Z6962,Z2776,Z2776⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u83 Z1174 83),Z5156,(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2155,Z6200,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z7189,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z286,(R Z4548 u96 96),Z286,Z286⟩,⟨(R u94 Z1482 94),(R Z5454 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u48 Z2350 48),(R Z6664 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3233 63),(R Z7480 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4818 u103 103),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u40 Z1824 40),(R Z5753 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2572 113),Z6847,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,Z7835,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5002 u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1959,Z5922,Z1959,Z1959⟩,⟨Z2806,Z7015,Z2806,Z2806⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1267,Z5185,Z1267,Z1267⟩,⟨Z2241,Z6312,Z2241,Z2241⟩,⟨(R Z3096 u28 28),Z7249,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4623 u103 103) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5552 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2367,Z6716,Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R Z7631 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4866,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1848,Z5777,Z1848,Z1848⟩,⟨(R u20 Z2654 20),Z6876,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5022 u76 76) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5994,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7044,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28),(R Z5048 u76 76),(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28),(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28)⟩,⟨Z2107,Z6072,Z2107,Z2107⟩,⟨Z2968,Z7132,Z2968,Z2968⟩⟩,⟨⟨Z194,Z4368,Z194,Z194⟩,⟨(R u94 (R u92 Z1325 92) 94),(R (R Z5375 u86 86) u106 106),(R u94 (R u92 Z1325 92) 94),(R u94 (R u92 Z1325 92) 94)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6536,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3164 127),(R Z7280 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4724,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1750,(R Z5664 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2510 49),Z6747,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7761,Z3320,Z3320⟩⟩,⟨⟨Z693,Z4895,Z693,Z693⟩,⟨(R Z1920 u103 103),Z5810,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2744 113),Z6912,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,(R (R Z5140 u96 96) u103 103),Z1083,Z1083⟩,⟨Z2143,Z6152,Z2143,Z2143⟩,⟨(R Z3012 u106 106),Z7161,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z255,(R Z4488 u106 106),Z255,Z255⟩,⟨(R u92 Z1424 92),(R (R Z5398 u86 86) u106 106),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2331,Z6596,Z2331,Z2331⟩,⟨(R u94 Z3212 94),Z7445,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z475,(R Z4787 u86 86),Z475,Z475⟩,⟨Z1800,(R (R Z5729 u96 96) u103 103),Z1800,Z1800⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6788,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3412,(R Z7795 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4949 u76 76) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1937 40),(R Z5844 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2781,Z6996,Z2781,Z2781⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5160,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2203,Z6212,Z2203,Z2203⟩,⟨(R u127 Z3051 127),Z7197,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z295,(R Z4564 u106 106),Z295,Z295⟩,⟨(R u94 Z1533 94),Z5464,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2354,(R Z6680 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3248 127),Z7484,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4837,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1828,Z5760,Z1828,Z1828⟩,⟨(R u113 Z2576 113),Z6854,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3467,(R Z7841 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5007 u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1969,Z5954,Z1969,Z1969⟩,⟨(R u63 Z2826 63),Z7026,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4160 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,(R Z5335 u86 86),Z1280,Z1280⟩,⟨Z2246,Z6332,Z2246,Z2246⟩,⟨(R u92 Z3110 92),Z7255,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z353,(R Z4637 u103 103),Z353,Z353⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5560 u103 103),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2383,Z6723,Z2383,Z2383⟩,⟨(R u63 Z3265 63),(R Z7738 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4874,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1866 u104 104),Z5787,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2666 20),(R Z6882 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3559⟩,⟨⟨(R u20 Z875 20),(R Z5027 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u40 Z2040 40),Z6008,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2921 49),Z7049,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R Z5074 u86 86),Z1025,Z1025⟩,⟨Z2125,(R Z6090 u116 116),Z2125,Z2125⟩,⟨Z2984,Z7136,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z213 1),Z4400,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1329 92),(R (R Z5383 u86 86) u106 106),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2301,Z6556,Z2301,Z2301⟩,⟨Z3177,(R Z7284 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4742 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1759 u106 106),(R Z5708 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2520 49),Z6755,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3325,(R Z7766 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4914 u76 76) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u40 Z1925 40),(R (R Z5820 u103 103) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2757,Z6916,Z2757,Z2757⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4008 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z5145 u96 96),Z1129,Z1129⟩,⟨Z2147,Z6168,Z2147,Z2147⟩,⟨(R Z3016 u106 106),Z7165,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z269,Z4512,Z269,Z269⟩,⟨(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96),(R Z5403 u86 86),(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96)⟩,⟨Z2341,Z6616,Z2341,Z2341⟩,⟨(R u94 Z3218 94),Z7459,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4791 u86 86) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1815,(R (R Z5735 u96 96) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2544 49),Z6813,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,Z7810,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R Z4967 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1941,(R Z5851 u106 106),Z1941,Z1941⟩,⟨Z2791,Z7000,Z2791,Z2791⟩,Z3694⟩⟩,⟨⟨⟨Z87,(R (R Z4092 u76 76) u103 103),Z87,Z87⟩,⟨Z1242,(R Z5166 u103 103),Z1242,Z1242⟩,⟨(R Z2214 u47 47),Z6220,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3062 127),Z7201,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4592 u103 103),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5488 u106 106),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u48 Z2359 48),Z6696,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3252 127),Z7488,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4851 u96 96) u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1832,(R Z5765 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2595 49),Z6861,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z7846 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5013 u76 76) u103 103),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1973 u104 104),Z5962,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2847 127),(R Z7031 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4180,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1288,(R (R Z5352 u86 86) u96 96),Z1288,Z1288⟩,⟨Z2252,Z6344,Z2252,Z2252⟩,⟨Z3124,Z7261,Z3124,Z3124⟩⟩,⟨⟨(R u88 Z382 88),(R Z4649 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6728 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7743,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4878 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5791 u103 103),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2706 49),Z6892,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3575⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R Z5031 u76 76) u103 103),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6020 u116 116),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2940 113),Z7074,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R Z5083 u86 86),Z1049,Z1049⟩,⟨(R Z2134 u106 106),Z6102,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2991,Z7144,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z227 65),(R Z4444 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R Z5389 u86 86),Z1341,Z1341⟩,⟨Z2313,Z6568,Z2313,Z2313⟩,⟨Z3194,Z7288,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),(R Z4746 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1763 u106 106),(R Z5715 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2527 113),Z6760,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z7775,Z3357,Z3357⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4938 u76 76) u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1929,(R Z5829 u103 103),Z1929,Z1929⟩,⟨Z2768,Z6941,Z2768,Z2768⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4024 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1158 88),(R Z5149 u103 103),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨(R u63 Z3024 63),Z7169,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z275,(R (R Z4528 u96 96) u106 106),Z275,Z275⟩,⟨(R u94 Z1478 94),(R Z5410 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2345,Z6625,Z2345,Z2345⟩,⟨(R u94 Z3222 94),Z7474,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4798 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1820,(R Z5742 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2548 49),Z6842,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3439,Z7814,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z746 79),(R Z4974 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1955,Z5860,Z1955,Z1955⟩,⟨(R Z2802 u86 86),Z7011,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4112 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1259,(R Z5175 u106 106),Z1259,Z1259⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨Z3082,Z7222,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z318 15),Z4612,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5535 u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2363 48),(R Z6708 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3256 127),Z7608,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z580,(R Z4860 u103 103),Z580,Z580⟩,⟨(R u40 Z1836 40),(R Z5769 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 (R u83 Z2633 83) 113),Z6872,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,Z3525⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5018 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1978 40),Z5978,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2876 40),(R Z7035 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3759⟩⟩,⟨⟨⟨Z174,(R Z4276 u86 86),Z174,Z174⟩,⟨Z1308,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1308,Z1308⟩,⟨Z2258,Z6420,Z2258,Z2258⟩,⟨(R u63 Z3138 63),Z7266,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4664 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5607 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6733,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7747,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4883 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,(R Z5796 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6899,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3591⟩,⟨⟨(R u83 Z961 83),(R (R Z5037 u76 76) u106 106),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R u40 Z2053 40),Z6028,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2952 113),Z7080,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u83 (R Z967 u81 81) 83) u84 84),(R Z5044 u76 76),(R (R u83 (R Z967 u81 81) 83) u84 84),(R (R u83 (R Z967 u81 81) 83) u84 84)⟩,⟨Z2096,Z6052,Z2096,Z2096⟩,⟨Z2961,(R Z7104 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4340 u103 103),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u94 Z1319 94),(R (R Z5372 u86 86) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6440 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3154 127),Z7271,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4700,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1735,(R (R Z5656 u96 96) u106 106),Z1735,Z1735⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6744,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3317,Z7758,Z3317,Z3317⟩⟩,⟨⟨Z676,Z4891,Z676,Z676⟩,⟨Z1906,Z5804,Z1906,Z1906⟩,⟨(R u113 Z2738 113),Z6908,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5112,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2140,Z6136,Z2140,Z2140⟩,⟨Z3004,Z7158,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z239 65),Z4476,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u83 Z1375 83) 92),(R (R Z5395 u86 86) u103 103),(R u92 (R u83 Z1375 83) 92),(R u92 (R u83 Z1375 83) 92)⟩,⟨Z2328,(R Z6590 u116 116),Z2328,Z2328⟩,⟨(R Z3203 u30 30),Z7415,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z471,Z4759,Z471,Z471⟩,⟨Z1788,(R (R (R Z5725 u96 96) u103 103) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2534 113),Z6784,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7792,Z3378,Z3378⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1934,(R Z5840 u106 106),Z1934,Z1934⟩,⟨Z2777,(R Z6968 u116 116),Z2777,Z2777⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1218 88),(R Z5157 u103 103),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2156,Z6202,Z2156,Z2156⟩,⟨(R u127 Z3045 127),Z7192,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z288,(R Z4552 u96 96),Z288,Z288⟩,⟨(R u94 Z1483 94),(R (R Z5457 u96 96) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 Z2351 48),Z6668,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3237 63),Z7481,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4819 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u40 Z1825 40),(R Z5754 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2573 113),Z6851,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,Z7836,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5004 u76 76) u96 96) u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1960,Z5930,Z1960,Z1960⟩,⟨(R u63 Z2814 63),Z7022,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4144,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1268,Z5186,Z1268,Z1268⟩,⟨Z2242,Z6316,Z2242,Z2242⟩,⟨(R Z3097 u28 28),Z7251,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4624 u103 103) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5554,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2368,Z6718,Z2368,Z2368⟩,⟨(R u127 Z3261 127),Z7735,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z591 u28 28),Z4867,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1853,Z5780,Z1853,Z1853⟩,⟨(R u20 Z2656 20),Z6879,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5023 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5996,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2912,Z7045,Z2912,Z2912⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u20 (R Z992 u19 19) 20) u24 24) u28 28),(R Z5050 u76 76),(R (R (R u20 (R Z992 u19 19) 20) u24 24) u28 28),(R (R (R u20 (R Z992 u19 19) 20) u24 24) u28 28)⟩,⟨Z2108,Z6080,Z2108,Z2108⟩,⟨Z2977,Z7133,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z200 1),Z4376,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u92 Z1326 92) 94),(R Z5379 u86 86),(R u94 (R u92 Z1326 92) 94),(R u94 (R u92 Z1326 92) 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6540,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z7281,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4732,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1751,(R (R Z5680 u103 103) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2514 49),Z6749,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z7762,Z3321,Z3321⟩⟩,⟨⟨(R Z694 u30 30),Z4897,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1922,Z5814,Z1922,Z1922⟩,⟨(R u113 Z2745 113),Z6913,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R (R Z5141 u96 96) u106 106),Z1086,Z1086⟩,⟨Z2144,Z6156,Z2144,Z2144⟩,⟨Z3013,Z7162,Z3013,Z3013⟩⟩,⟨⟨Z261,Z4492,Z261,Z261⟩,⟨(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),(R (R Z5400 u86 86) u106 106),(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96)⟩,⟨Z2338,Z6600,Z2338,Z2338⟩,⟨(R u94 Z3213 94),(R Z7450 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z480,(R (R Z4788 u86 86) u96 96),Z480,Z480⟩,⟨(R Z1812 u103 103),(R (R Z5731 u96 96) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2541,Z6789,Z2541,Z2541⟩,⟨Z3417,Z7803,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4950 u76 76) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1938 40),(R Z5845 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2782,Z6997,Z2782,Z2782⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4080 u76 76) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5162,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2204,Z6214,Z2204,Z2204⟩,⟨(R u127 Z3056 127),Z7198,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4568,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 Z1536 94),(R Z5465 u103 103),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2355,Z6684,Z2355,Z2355⟩,⟨(R u127 Z3249 127),Z7485,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4842 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u40 Z1829 40),(R (R Z5761 u103 103) u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2577 113),Z6855,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3488,(R Z7843 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z758,(R (R Z5009 u76 76) u96 96),Z758,Z758⟩,⟨Z1970,Z5956,Z1970,Z1970⟩,⟨(R u127 Z2834 127),Z7027,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4164 u106 106),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R Z1285 u81 81),(R Z5337 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u48 Z2247 48),Z6336,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u92 Z3113 92),Z7256,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z354,(R Z4640 u103 103),Z354,Z354⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5561 u103 103),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2394,Z6725,Z2394,Z2394⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7739,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4875,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5788,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u20 Z2667 20),Z6883,(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3560⟩,⟨⟨Z889,(R Z5028 u76 76),Z889,Z889⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6012,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u49 Z2926 49),(R Z7050 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,(R (R Z5077 u86 86) u96 96),Z1027,Z1027⟩,⟨(R Z2130 u106 106),(R Z6092 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,Z7139,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z221 65),Z4424,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1330 92),(R Z5384 u86 86),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2302,(R Z6558 u116 116),Z2302,Z2302⟩,⟨Z3183,Z7285,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4743 u76 76) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1760 u106 106),(R (R Z5709 u96 96) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2524 49),Z6756,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7767 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z706,(R Z4916 u76 76),Z706,Z706⟩,⟨(R u40 Z1926 40),(R (R Z5821 u103 103) u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2762,Z6936,Z2762,Z2762⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4009,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1153 u24 24),(R Z5146 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2148,Z6174,Z2148,Z2148⟩,⟨(R Z3017 u106 106),Z7166,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z270,(R Z4516 u96 96),Z270,Z270⟩,⟨Z1447,(R Z5405 u86 86),Z1447,Z1447⟩,⟨Z2342,(R Z6618 u116 116),Z2342,Z2342⟩,⟨(R u94 Z3219 94),(R Z7465 u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4792 u86 86) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1817 u103 103),(R (R Z5736 u96 96) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2545 49),Z6816,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3433,Z7811,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4968 u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1942,(R Z5852 u106 106),Z1942,Z1942⟩,⟨Z2793,(R Z7006 u116 116),Z2793,Z2793⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R (R Z4096 u76 76) u106 106),Z88,Z88⟩,⟨Z1251,(R Z5167 u103 103),Z1251,Z1251⟩,⟨Z2217,(R Z6222 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3063 127),Z7217,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4593 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5491 u106 106),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u48 Z2360 48),Z6700,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3253 127),Z7591,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4852 u96 96) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1833,(R Z5766 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2596 49),Z6862,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z7849 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5014 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1974 u104 104),Z5964,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2850 127),Z7032,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3747⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4184,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1296,(R (R Z5363 u86 86) u96 96),Z1296,Z1296⟩,⟨(R u48 Z2253 48),Z6348,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3125 63),(R Z7262 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4652 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5569 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u112 112),Z6729,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3271 63),Z7744,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4880 u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R Z5793 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6895,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3577⟩,⟨⟨(R (R Z914 u81 81) u84 84),(R (R Z5033 u76 76) u103 103),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6022,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2943 113),Z7077,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,(R Z5085 u86 86),Z1063,Z1063⟩,⟨Z2135,Z6104,Z2135,Z2135⟩,⟨Z2992,Z7146,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),Z4452,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1366 u19 19) u28 28),(R (R (R Z5390 u86 86) u103 103) u106 106),(R (R Z1366 u19 19) u28 28),(R (R Z1366 u19 19) u28 28)⟩,⟨(R Z2318 u47 47),Z6572,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3198,Z7289,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),(R Z4749 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R Z5716 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R Z6761 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z7786,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z713 94),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1930,(R Z5831 u103 103),Z1930,Z1930⟩,⟨Z2769,Z6942,Z2769,Z2769⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1159 88),(R Z5150 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2152,Z6194,Z2152,Z2152⟩,⟨(R u63 Z3025 63),(R Z7170 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z277,(R Z4532 u96 96),Z277,Z277⟩,⟨(R u94 Z1479 94),(R Z5411 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2347,Z6628,Z2347,Z2347⟩,⟨(R u94 Z3223 94),(R Z7476 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4804,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1821,(R Z5744 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2549 49),Z6843,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z7815 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4980 u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1956,Z5882,Z1956,Z1956⟩,⟨(R Z2803 u86 86),Z7012,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4116 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1260,(R Z5176 u106 106),Z1260,Z1260⟩,⟨Z2236,Z6228,Z2236,Z2236⟩,⟨Z3085,(R Z7224 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z320 15),Z4616,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5536 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2364 48),Z6712,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3257 127),Z7626,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z587,(R Z4861 u106 106),Z587,Z587⟩,⟨(R u40 Z1837 40),(R Z5771 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2634 113),Z6873,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3531⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5019 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1980 40),Z5980,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2881 u24 24),Z7036,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3760⟩⟩,⟨⟨⟨Z180,(R Z4280 u86 86),Z180,Z180⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5367 u86 86) u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u48 Z2259 48),Z6428,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3140 63),Z7267,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4668 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5625 u103 103) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6735,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z7754,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4884 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,(R Z5797 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2727 113),Z6900,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3613⟩,⟨⟨(R u83 Z963 83),(R (R Z5039 u76 76) u106 106),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z7081,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3847,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u83 (R Z969 u81 81) 83),(R Z5045 u76 76),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2104,Z6064,Z2104,Z2104⟩,⟨Z2965,Z7128,Z2965,Z2965⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4344 u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1322,(R Z5373 u86 86),Z1322,Z1322⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6444,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3162 127),Z7278,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4704,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1736,(R Z5660 u96 96),Z1736,Z1736⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6745 u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3318,Z7759,Z3318,Z3318⟩⟩,⟨⟨Z678,Z4892,Z678,Z678⟩,⟨(R Z1918 u103 103),Z5805,(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u113 Z2739 113),Z6909,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3618⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3881,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1075 u81 81),(R Z5116 u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2141,Z6140,Z2141,Z2141⟩,⟨Z3006,Z7159,Z3006,Z3006⟩⟩,⟨⟨Z244,Z4480,Z244,Z244⟩,⟨(R u92 (R u83 Z1376 83) 92),(R (R Z5396 u86 86) u103 103),(R u92 (R u83 Z1376 83) 92),(R u92 (R u83 Z1376 83) 92)⟩,⟨Z2329,(R Z6592 u116 116),Z2329,Z2329⟩,⟨Z3208,(R Z7420 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z472,(R Z4761 u106 106),Z472,Z472⟩,⟨Z1789,(R (R Z5726 u96 96) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2535 113),Z6785,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7793,Z3380,Z3380⟩⟩,⟨⟨Z719,(R (R Z4946 u76 76) u86 86),Z719,Z719⟩,⟨(R u40 Z1935 40),(R Z5841 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2778,Z6992,Z2778,Z2778⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5158 u106 106),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z7193,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z291,Z4553,Z291,Z291⟩,⟨Z1499,(R Z5462 u96 96),Z1499,Z1499⟩,⟨(R u48 Z2352 48),Z6672,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3241 63),Z7482,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4821,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1826,Z5758,Z1826,Z1826⟩,⟨(R u113 Z2574 113),Z6852,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3463,Z7839,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1967,(R Z5942 u116 116),Z1967,Z1967⟩,⟨(R u63 Z2815 63),Z7023,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4148 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,(R (R Z5316 u86 86) u96 96),Z1273,Z1273⟩,⟨(R u48 Z2243 48),Z6320,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u92 Z3101 92),Z7252,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4628 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5556,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2373,Z6721,Z2373,Z2373⟩,⟨(R u127 Z3263 127),Z7736,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,(R Z4868 u103 103),Z618,Z618⟩,⟨Z1859,Z5782,Z1859,Z1859⟩,⟨(R u20 Z2657 20),Z6880,(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5024 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5998,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2917 49),Z7047,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u20 (R Z995 u19 19) 20) u24 24) u28 28),(R Z5054 u76 76),(R (R (R u20 (R Z995 u19 19) 20) u24 24) u28 28),(R (R (R u20 (R Z995 u19 19) 20) u24 24) u28 28)⟩,⟨Z2121,Z6084,Z2121,Z2121⟩,⟨Z2978,(R Z7134 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z201 1),Z4384,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u92 Z1327 92) 94),(R Z5381 u86 86),(R u94 (R u92 Z1327 92) 94),(R u94 (R u92 Z1327 92) 94)⟩,⟨Z2295,Z6548,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z7282,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4735 u76 76) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1754,(R Z5682 u103 103),Z1754,Z1754⟩,⟨(R u49 Z2515 49),Z6751,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,Z7764,Z3323,Z3323⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4910 u76 76) u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1923 u103 103),(R (R Z5817 u103 103) u106 106),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2750,(R Z6914 u116 116),Z2750,Z2750⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z5142 u96 96),Z1095,Z1095⟩,⟨Z2145,(R Z6160 u116 116),Z2145,Z2145⟩,⟨(R Z3014 u106 106),Z7163,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z267,Z4496,Z267,Z267⟩,⟨(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R Z5401 u86 86) u106 106),(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96)⟩,⟨Z2339,Z6608,Z2339,Z2339⟩,⟨Z3214,Z7451,Z3214,Z3214⟩⟩,⟨⟨Z483,(R Z4789 u86 86),Z483,Z483⟩,⟨(R Z1813 u103 103),(R (R Z5732 u96 96) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2542 49),(R Z6790 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,Z7804,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4951 u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1939 40),(R Z5846 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2787,(R Z6998 u116 116),Z2787,Z2787⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4084 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5164,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2210 u47 47),Z6216,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3057 127),(R Z7199 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4580,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 Z1545 94),(R Z5473 u103 103),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2357,Z6688,Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R Z7486 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4849 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u40 Z1830 40),(R Z5762 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2593 u116 116),Z6858,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3491,Z7844,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5010 u76 76) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1971 u104 104),Z5958,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2837 127),(R Z7028 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4168,Z141,Z141⟩,⟨(R Z1286 u81 81),(R (R Z5341 u86 86) u96 96),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u48 Z2248 48),(R Z6338 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u92 Z3116 92),Z7257,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4644 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5563 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6726,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),Z7740,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4876 u103 103) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1868 u116 116),(R (R Z5789 u103 103) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2668,Z6884,Z2668,Z2668⟩,Z3561⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z5029 u76 76) u103 103) u106 106),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨(R u40 Z2042 40),Z6016,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u49 Z2930 49),Z7051,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z5080 u86 86) u103 103),Z1046,Z1046⟩,⟨(R Z2131 u106 106),Z6096,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2989,Z7141,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z225 65),(R Z4428 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1332 94),(R Z5385 u86 86),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2303,(R Z6560 u116 116),Z2303,Z2303⟩,⟨Z3188,Z7286,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4744 u76 76) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1761,(R (R Z5710 u96 96) u106 106),Z1761,Z1761⟩,⟨(R u113 Z2525 113),Z6758,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z7768,Z3327,Z3327⟩⟩,⟨⟨(R u94 Z707 94),(R Z4918 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u40 Z1927 40),(R (R Z5822 u103 103) u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2766,Z6937,Z2766,Z2766⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4012,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1154 u19 19) u24 24),(R Z5147 u96 96),(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨Z2149,Z6176,Z2149,Z2149⟩,⟨(R u63 Z3019 63),(R Z7167 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z272,(R Z4520 u96 96),Z272,Z272⟩,⟨(R Z1470 u30 30),(R Z5406 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2343,(R Z6620 u116 116),Z2343,Z2343⟩,⟨Z3220,Z7466,Z3220,Z3220⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4796 u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1818,(R (R Z5737 u96 96) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2546 49),Z6817,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R Z7812 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),(R Z4970 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨Z2796,Z7007,Z2796,Z2796⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4100 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,(R Z5169 u103 103),Z1254,Z1254⟩,⟨Z2219,(R Z6224 u116 116),Z2219,Z2219⟩,⟨Z3071,Z7218,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),(R Z4596 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5502,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u48 Z2361 48),(R Z6702 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3254 127),Z7596,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,(R Z4858 u96 96),Z567,Z567⟩,⟨Z1834,(R Z5767 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2597 49),Z6870,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,(R Z7850 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5015 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨Z2859,Z7033,Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4188,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1297,(R (R Z5364 u86 86) u96 96),Z1297,Z1297⟩,⟨(R u48 Z2254 48),Z6412,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3127 63),Z7263,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z390,(R Z4656 u106 106),Z390,Z390⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5589,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2399 u106 106),Z6730,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7745 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4881 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1873,(R Z5794 u103 103),Z1873,Z1873⟩,⟨(R u49 Z2712 49),Z6897,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3578⟩,⟨⟨(R (R Z915 u81 81) u86 86),(R (R Z5035 u76 76) u103 103),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6024,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2946 113),Z7078,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5087 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2137,Z6112,Z2137,Z2137⟩,⟨Z2995,Z7148,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z233 65),Z4460,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 (R u83 Z1369 83) 92),(R (R Z5391 u86 86) u103 103),(R u92 (R u83 Z1369 83) 92),(R u92 (R u83 Z1369 83) 92)⟩,⟨(R Z2319 u47 47),Z6580,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3199 u30 30),(R Z7290 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z455,(R Z4750 u76 76),Z455,Z455⟩,⟨Z1774,(R (R Z5717 u96 96) u103 103),Z1774,Z1774⟩,⟨(R u113 Z2530 113),Z6762,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R Z7788 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4942 u76 76) u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1931,(R Z5835 u103 103),Z1931,Z1931⟩,⟨Z2773,(R Z6943 u116 116),Z2773,Z2773⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u83 Z1161 83) 88),Z5152,(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z2153,Z6196,Z2153,Z2153⟩,⟨(R u63 Z3031 63),(R Z7171 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z282,(R Z4536 u96 96),Z282,Z282⟩,⟨(R u94 Z1480 94),(R Z5415 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2348,Z6656,Z2348,Z2348⟩,⟨Z3224,Z7477,Z3224,Z3224⟩⟩,⟨⟨Z512,(R Z4805 u103 103),Z512,Z512⟩,⟨Z1822,(R Z5751 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2550 49),(R Z6845 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R Z7816 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4984 u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1957,Z5886,Z1957,Z1957⟩,⟨(R Z2804 u86 86),(R Z7013 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4120 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1261,(R Z5177 u106 106),Z1261,Z1261⟩,⟨Z2238,Z6230,Z2238,Z2238⟩,⟨(R Z3094 u28 28),Z7225,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z328 79),Z4617,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5543 u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2365,Z6713,Z2365,Z2365⟩,⟨(R u127 Z3258 127),(R Z7627 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4863,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1838,(R Z5772 u106 106),Z1838,Z1838⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6874,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3536⟩,⟨⟨(R u79 Z786 79),(R Z5020 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1983 40),Z5990,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u88 Z2889 88),Z7038,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4288 u86 86) u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 (R u92 Z1315 92) 94),(R (R Z5368 u86 86) u96 96),(R u94 (R u92 Z1315 92) 94),(R u94 (R u92 Z1315 92) 94)⟩,⟨(R u48 Z2260 48),Z6432,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3151 127),Z7268,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4672 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1712,(R Z5631 u103 103),Z1712,Z1712⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6738,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3292 127),Z7755,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4886 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,(R Z5799 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2731 113),Z6902,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3614⟩,⟨⟨(R (R u83 (R Z964 u81 81) 83) u84 84),(R (R Z5040 u76 76) u106 106),(R (R u83 (R Z964 u81 81) 83) u84 84),(R (R u83 (R Z964 u81 81) 83) u84 84)⟩,⟨Z2084,Z6034,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z7097,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28339 ok28339)
