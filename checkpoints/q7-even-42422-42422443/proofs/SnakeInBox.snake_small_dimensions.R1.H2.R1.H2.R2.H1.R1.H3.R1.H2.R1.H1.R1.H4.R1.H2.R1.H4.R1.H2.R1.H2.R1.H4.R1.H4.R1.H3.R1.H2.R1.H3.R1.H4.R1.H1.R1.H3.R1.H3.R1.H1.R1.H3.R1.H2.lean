import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 990873288056274964) (lf 57349)) (node (lf 33537050976269) (lf 1135009371618508858) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 900815588623450158) (lf 1630403) (lf 1630403)) (node (lf 958565) (lf 860290894329774122) (lf 958565) (lf 958565))) (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 107756703383588) (lf 79791760533807327459983364)) (node (lf 270353) (lf 1135043456478969976) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 9150666026733141884986) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389484621) (lf 1044957722384859206) (lf 8389484621) (lf 8389484621))) (node (node (lf 9731956871) (lf 3539313) (lf 8560136020396645777450) (lf 9731956871)) (node (lf 11745419407) (lf 8043483061248158040088) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 1117024657037197396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 765686707202113544) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657349) (lf 1135014318682636312) (lf 9002956971651933814852) (lf 86321931657349)) (node (lf 94902964506261946789871642) (lf 783712102706954268) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855771) (lf 1098983321835044876) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067049149) (lf 6567806579146423091212) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1204363) (lf 3391773) (lf 118757188370452) (lf 1204363)) (node (lf 88521223348365) (lf 109956263641123) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 9298239972726016966702) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1004410480989077554) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490069641) (lf 3293515) (lf 990899676335603748) (lf 13490069641)) (node (lf 1466531) (lf 702640712344371216) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 927847081992372288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1098993770618060882) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784712) (lf 3416479) (lf 1044938474622779448) (lf 1224996691971784712)) (node (lf 11289668611578869858322) (lf 7600878297068635340824) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12544308438262509879316) (lf 122604673597448) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 7748479262460251439112) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 1116999920441557020) (lf 1098997069891141706) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 7379562406379015110684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 1004418175557320724) (lf 6241820749) (lf 6241820749)) (node (lf 14093889000144529899582) (lf 9002812825677532119052) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 8117459186528457113620) (lf 4630814725)) (node (lf 270363) (lf 119859854393420) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 900819986669961270) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 14497079352) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624270987) (lf 3424599) (lf 134154915053604) (lf 13624270987)) (node (lf 1908873) (lf 9297978747454954586128) (lf 1908873) (lf 1908873)) (node (lf 1504262753983479822) (lf 1080973869248512072) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7852679251) (lf 6272523563778688778248) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812111379) (lf 878304191582781456) (lf 1044950569250865208) (lf 1812111379)) (node (lf 16376103090) (lf 9298023787849274884120) (lf 16376103090) (lf 16376103090)) (node (lf 135804116066455) (lf 118760074706952) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283609) (lf 6124985642184786214924) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119307280507017) (lf 981891932828155950) (lf 119307280507017) (lf 119307280507017)) (node (lf 139101174472891) (lf 1080949679992700956) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827031) (lf 105015977410596) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 7305793435686459179020) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 765703198936973348) (lf 9597689991)) (node (lf 1826971) (lf 119859854393428) (lf 1826971) (lf 1826971)) (node (lf 15638012103) (lf 864793388137316410) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 945863686705791044) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3195235) (lf 972888581327110182) (lf 702640716170477700)) (node (lf 499755) (lf 79170474967056) (lf 499755) (lf 499755)) (node (lf 131955221397648) (lf 136347495596108) (lf 131955221397648) (lf 131955221397648)) (node (lf 2007157) (lf 972858892499451912) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 878287699444989976) (lf 8560199080687033729084) (lf 14161436819)) (node (lf 135801968320663) (lf 1080947480969510936) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 122604942196748) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 891789696731217932) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 963877534855512118) (lf 6107127827) (lf 6107127827)) (node (lf 1564855) (lf 9150404811357684154414) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 134153237332004) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 9002956940865608237068) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3457297) (lf 972868788909555732) (lf 155659)) (node (lf 85835946946058649289785356) (lf 105564055633984) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 46734412161093) (lf 927837185985052718) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1004411579963850794) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205143287027277828) (lf 3293509) (lf 120952453529636) (lf 9740205143287027277828)) (node (lf 12953329821) (lf 7084234350616960499728) (lf 12953329821) (lf 12953329821)) (node (lf 50032947060747) (lf 900825484228100160) (lf 50032947060747) (lf 50032947060747)) (node (lf 925773) (lf 122610043666506) (lf 925773) (lf 925773))) (node (node (lf 13892706443) (lf 3309941) (lf 8560181056392919564330) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 6715398552731947221016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 9298276037806919712880) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 972870987127537672) (lf 8121147495) (lf 8121147495))) (node (node (lf 702645114753925252) (lf 878304192388087836) (lf 8560280149878373056580) (lf 702645114753925252)) (node (lf 103916399648939) (lf 6863008536317934354460) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 860280997248581652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 7305676342096147333132) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3359007) (lf 7231970434992514236436) (lf 1597587)) (node (lf 121506840682637) (lf 963880284506996808) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 837769591886659638) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 945860937054306354) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3440975) (lf 1044943972181000228) (lf 2885787659)) (node (lf 10847144912193109418018) (lf 6862972500923845558288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5167996997) (lf 981890277923520576) (lf 5167996997) (lf 5167996997)) (node (lf 16040714415) (lf 127558315868264) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 3539327) (lf 945863679390810168) (lf 9731956877)) (node (lf 12550856883) (lf 7084387477402337886232) (lf 12550856883) (lf 12550856883)) (node (lf 1540295949585891398) (lf 1004400582565707784) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 878301994572759086) (lf 1044953874899468370) (lf 14429905047)) (node (lf 4362575931) (lf 8043645193033766928412) (lf 4362575931) (lf 4362575931)) (node (lf 6241755165) (lf 1004423673115541524) (lf 6241755165) (lf 6241755165)) (node (lf 2105567) (lf 909804095509299212) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 8117477200926966628372) (lf 10000375941)) (node (lf 221199) (lf 138549404860492) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 100061195894838) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 134153237332024) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 6567806593440074252326) (lf 7453250302387237781643)) (node (lf 32438747488267) (lf 9297996761853464100880) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893197967) (lf 981894675970031688) (lf 13893197967) (lf 13893197967)) (node (lf 8255332403) (lf 7231754255613330292744) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570224147) (lf 89619861962768) (lf 134154915053624) (lf 5570224147)) (node (lf 16376103060) (lf 9150485864056349065240) (lf 16376103060) (lf 16376103060)) (node (lf 9076798002144061472918) (lf 1044957718224109576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 7231790286609372577804) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307817394313) (lf 1116999921649516590) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953559197) (lf 981870486714220572) (lf 12953559197) (lf 12953559197)) (node (lf 193522637176864) (lf 108864469516324) (lf 193522637176864) (lf 193522637176864)) (node (lf 1056889) (lf 8560172032700990390284) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 93462246801444) (lf 11208351879)) (node (lf 1564815) (lf 138549404860500) (lf 1564815) (lf 1564815)) (node (lf 14564270277) (lf 9298023806540972556346) (lf 14564270277) (lf 14564270277)) (node (lf 7449960523) (lf 1044942878508122180) (lf 7449960523) (lf 7449960523))) (node (node (lf 85771571798148) (lf 3342691) (lf 1044953871946678310) (lf 85771571798148)) (node (lf 303117) (lf 1080943082922999824) (lf 303117) (lf 303117)) (node (lf 63227757764691) (lf 1135026961187029068) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187077582389332) (lf 74770549080072) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46730922074131) (lf 878304192119652376) (lf 8560280145480326545468) (lf 46730922074131)) (node (lf 1107989974220062870) (lf 8855401009271242670104) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398212635) (lf 891817738975625228) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 990868890009763852) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 1135014320695902262) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 8043618181331607306286) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 8560280119092047478796) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 972870987932844052) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 105564055699520) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 927837186387722286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 122610043404330) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370119) (lf 3260743) (lf 118759872757796) (lf 110511187370119)) (node (lf 864779649611399312) (lf 8855121781696298680336) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 99740291233317385855918146) (lf 9298059838636526469184) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 9003001993354556440618) (lf 7600842263877932630150)) (node (lf 16174669969) (lf 783709903146827800) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 122609103093823) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 882780298319167496) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691192343) (lf 89620667269148) (lf 8117513257211776352326) (lf 3691192343)) (node (lf 138001394393259) (lf 819740899725983772) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869909) (lf 122605479067668) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606779068) (lf 9002776796880513089548) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 9002857866071852417044) (lf 1409359877)) (node (lf 121508719730837) (lf 1080973869248479299) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821732469624815622) (lf 864791189114060854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 1044940128856637490) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885902347) (lf 3162451) (lf 990902974870536228) (lf 2885902347)) (node (lf 15503581351) (lf 783705505637187600) (lf 15503581351) (lf 15503581351)) (node (lf 5167996941) (lf 9298122889031309770816) (lf 5167996941) (lf 5167996941)) (node (lf 8657969257) (lf 1044957723861254236) (lf 8657969257) (lf 8657969257))) (node (node (lf 9731940489) (lf 878285499884830736) (lf 1098986069003108408) (lf 9731940489)) (node (lf 16308986035) (lf 8855274908481676066840) (lf 16308986035) (lf 16308986035)) (node (lf 135804250415315) (lf 882810539452432392) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621024313) (lf 8117450172732132589576) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31338296188949) (lf 878307492130979886) (lf 9003056058540317540434) (lf 31338296188949)) (node (lf 8389107771) (lf 900805692481929244) (lf 8389107771) (lf 8389107771)) (node (lf 68725718491165) (lf 105014500835364) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 1044912086343680012) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3277107) (lf 8560235087493820203028) (lf 1105927)) (node (lf 1319067) (lf 963883583041880142) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 9150512902146787754038) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1004411581171810364) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1946296333) (lf 3375457) (lf 882796790993584166) (lf 1946296333)) (node (lf 837765199679471754) (lf 864770298930003984) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 9150666034429723279432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 8117197971152999383048) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 7453367414664683094076) (lf 10134659219)) (node (lf 31339772698647) (lf 981868287690899480) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 1004384090159480844) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 8117234002149041668108) (lf 2056315) (lf 2056315))) (node (node (lf 972861642219094152) (lf 1135014320159031342) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1135012671898730652) (lf 9150566931048665137180) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 115461539381284) (lf 942181) (lf 942181)) (node (lf 1056833) (lf 7748542315054057996300) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 945849385739436068) (lf 13356032135)) (node (lf 2214830105) (lf 1135024766928781398) (lf 2214830105) (lf 2214830105)) (node (lf 119310502109321) (lf 9150485882748046737466) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 909835989198389318) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3309929) (lf 7305712387385840779306) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 9298239956233342550032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026183699) (lf 963883575726997582) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936101522781798484) (lf 909801896485879816) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182728842672787832836) (lf 107212584878104) (lf 7748542345840383574084) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 9298239960631389061144) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191309338) (lf 945860934504169484) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072701) (lf 747674507715854348) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 900827140340645946) (lf 12550627475) (lf 12550627475)) (node (lf 17248559293) (lf 7379562416274619760686) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 765693303332306964) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 846758097833099284) (lf 1138823)) (node (lf 121506572230805) (lf 1080971125838446656) (lf 121506572230805) (lf 121506572230805)) (node (lf 109964384813188) (lf 1080959575597416494) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274535) (lf 1044957720505810986) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778629) (lf 3457353) (lf 891820483057057828) (lf 10268778629)) (node (lf 352291) (lf 7084252365015470014480) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 981890277923455040) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 1004423677276291154) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 972886383109128242) (lf 10035172900632860393480)) (node (lf 16174817425) (lf 9297942723055982067736) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045589) (lf 1004379691844468744) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 1098953083654176776) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893331) (lf 107212853379100) (lf 9003002008747719229510) (lf 10268893331)) (node (lf 138001260109979) (lf 837755297698627612) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294605) (lf 891817739512496148) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 7305712370893166362636) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 8117450179329202356244) (lf 2483134469)) (node (lf 8117414157133615939732) (lf 113262784528460) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023060679) (lf 8855301946572114755638) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 108864469516344) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3342675) (lf 990907372917112868) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 7084369458605781860368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241755149) (lf 9298239982621621616704) (lf 6241755149) (lf 6241755149)) (node (lf 17248952553) (lf 1099005867393450088) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 878297594512916496) (lf 1098987168514752568) (lf 10805715081)) (node (lf 16443220147) (lf 7600923333064909127704) (lf 16443220147) (lf 16443220147)) (node (lf 135804250415255) (lf 909832137216704520) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554793) (lf 990910674404868104) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598996) (lf 927848737299611694) (lf 9003056064037875679324) (lf 10330428900450345598996)) (node (lf 68723839311901) (lf 9150485866255372320796) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944732) (lf 105015306240036) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 7748479264659274694668) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 1098997066267262996) (lf 2617368583)) (node (lf 1826977) (lf 1135020368882270286) (lf 1826977) (lf 1826977)) (node (lf 119310502125765) (lf 8855401025763917086774) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712081641) (lf 1044957721713770556) (lf 16712081641) (lf 16712081641))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 8560136018197622521894) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 900799095412162576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174882961) (lf 1117005965339246668) (lf 16174882961) (lf 16174882961)) (node (lf 16846315731) (lf 666607515399782408) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 1134986279256350736) (lf 8560172059089269456956) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 7896134288639582126104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136354006220952) (lf 1004393985764278284) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389615675) (lf 765688905285795852) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 900827140072210486) (lf 1946378251) (lf 1946378251)) (node (lf 516151) (lf 7084369475098456277038) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 120959097602084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 9002920912068589207564) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 40133852209159) (lf 3473729) (lf 1098971775351734308) (lf 40133852209159)) (node (lf 2214797329) (lf 1135026965952036954) (lf 2214797329) (lf 2214797329)) (node (lf 15638012041) (lf 1135009369000869946) (lf 15638012041) (lf 15638012041)) (node (lf 1126030764498567338) (lf 118760544919622) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154239495) (lf 3375473) (lf 7231970447087142141994) (lf 3154239495)) (node (lf 91277957943849737030778894) (lf 7084252369413516525592) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020455122562727954) (lf 1080981565829988436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 1098953083654012936) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046451145187332) (lf 1080947480969109528) (lf 9002920942854914785348) (lf 10182981046451145187332)) (node (lf 1405189058262908952) (lf 7084333436405832597532) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138003542139083) (lf 990896930777956364) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389369917) (lf 7748380185467472363532) (lf 8389369917) (lf 8389369917))) (node (node (lf 14698373275) (lf 963877535123947578) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 8855301942174068244526) (lf 581699) (lf 581699)) (node (lf 860261) (lf 1004423674323501094) (lf 860261) (lf 860261)) (node (lf 3260681) (lf 891794094777729044) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3375377) (lf 1044916484390027284) (lf 90117)) (node (lf 51129237020685) (lf 1135014320964337722) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 8855337970971087274030) (lf 1663171) (lf 1663171)) (node (lf 827461) (lf 882810541734133802) (lf 827461) (lf 827461))) (node (node (lf 9740205138888510980100) (lf 3195205) (lf 108856349229092) (lf 9740205138888510980100)) (node (lf 532513) (lf 1135043458626453624) (lf 532513) (lf 532513)) (node (lf 58829174317131) (lf 9298239979323086733370) (lf 58829174317131) (lf 58829174317131)) (node (lf 876621) (lf 1098987173548294214) (lf 876621) (lf 876621))) (node (node (lf 11745239183) (lf 3178869) (lf 7305793452179133595690) (lf 11745239183)) (node (lf 16040452263) (lf 8855139800492854706200) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1135039055815114836) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 6936741458422261956616) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537345173) (lf 783715955829489692) (lf 990910678431400004) (lf 10537345173)) (node (lf 94905178124558541550665770) (lf 8855220867485170778140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 105013292859412) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719069) (lf 765688906225369100) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3473693) (lf 990873288056438804) (lf 1335435)) (node (lf 103914654638229) (lf 109964249628744) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834058006599) (lf 9298276001523035996206) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 891817741525762098) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490135177) (lf 3342667) (lf 1044942872669356068) (lf 13490135177)) (node (lf 1315106069256880132) (lf 8855139796094808195088) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1053955576127045770) (lf 8855365002464456196160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 1099000918718709842) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971768328) (lf 3359103) (lf 1098981670956531768) (lf 1224996691971768328)) (node (lf 11289920815357227327522) (lf 819738700702728216) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12544308438262509764628) (lf 1004393985495842824) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 972880882732335112) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 8560280153176907939914) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 864776895462899740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369941) (lf 118760074805268) (lf 8389369941) (lf 8389369941)) (node (lf 2105595) (lf 846753699786588172) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9002902902068126203924) (lf 9463472261)) (node (lf 270359) (lf 131952334995532) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 8855337975369133785142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 14967046200) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11476885643) (lf 3490135) (lf 1044956066809085988) (lf 11476885643)) (node (lf 15570616456) (lf 7084387473004291375120) (lf 15570616456) (lf 15570616456)) (node (lf 1504262753983447054) (lf 1117002666804346952) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7852679219) (lf 6567671468958578475016) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 1098993765584617528) (lf 3422724115)) (node (lf 134153036513428) (lf 900803493458673688) (lf 134153036513428) (lf 134153036513428)) (node (lf 9076798002144061571270) (lf 122610043125768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 6272559594774731063308) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88520954912905) (lf 1080959579020197934) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107357) (lf 1116978477548535836) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 122608163455012) (lf 1827023) (lf 1827023)) (node (lf 1056893) (lf 7453367388276404027404) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 91263223513124) (lf 10134560903)) (node (lf 1237135) (lf 131952334995540) (lf 1237135) (lf 1237135)) (node (lf 13490512009) (lf 7600923351756606799930) (lf 13490512009) (lf 13490512009)) (node (lf 1007723) (lf 1004418178778546244) (lf 1007723) (lf 1007723))) (node (node (lf 79174300680324) (lf 3228003) (lf 972892979373686822) (lf 79174300680324)) (node (lf 352269) (lf 1116971880478769168) (lf 352269) (lf 352269)) (node (lf 16107765904) (lf 138546787287116) (lf 16107765904) (lf 16107765904)) (node (lf 68727597867123) (lf 8117233999950018412552) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 783715955561054232) (lf 8560235109484052758588) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 1116976278525345816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398278219) (lf 860290892316508172) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 909804095509135372) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 981891933365026870) (lf 3959644171) (lf 3959644171)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 134155384815652) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 990910674673303564) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 3490065) (lf 9002758786880050085908) (lf 286739)) (node (lf 85837127537679366701088780) (lf 105558217089088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115943860034904130) (lf 95663149383726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 909832139498405930) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432583) (lf 3342661) (lf 127550328602660) (lf 84122371432583)) (node (lf 10805780625) (lf 7379382255796850196496) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 8043681241621995257920) (lf 58829979639883) (lf 58829979639883)) (node (lf 1024077) (lf 1004423676739420234) (lf 1024077) (lf 1024077))) (node (node (lf 11745222791) (lf 3342709) (lf 8117513241818613563434) (lf 11745222791)) (node (lf 1581231) (lf 6862972505321892069400) (lf 1581231) (lf 1581231)) (node (lf 64327672045651) (lf 122605479125012) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 8560054936911655288840) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 864780749122306076) (lf 9003002007648207601732) (lf 1237015)) (node (lf 103916399648923) (lf 7084369465202851627036) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 1004396185324437524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 972870987395973132) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 7453331363877431509012) (lf 7158066364012550996100)) (node (lf 121508719763613) (lf 981894683016511560) (lf 121508719763613) (lf 121508719763613)) (node (lf 47834057990151) (lf 9150422830154240180278) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 1004418177570586674) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3457359) (lf 1098987168514752548) (lf 5033271307)) (node (lf 10847144907794593103878) (lf 7084333429808762830864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 1080969471202066496) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 134154915668084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187983) (lf 89619861889040) (lf 118760409694264) (lf 1187983)) (node (lf 12282388627) (lf 837753098675372056) (lf 12282388627) (lf 12282388627)) (node (lf 1540295949585891350) (lf 105012487716872) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 66528440393833) (lf 7453367386077380771848) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7896026202252887867526) (lf 837765199141748782) (lf 1098997070428012626) (lf 7896026202252887867526)) (node (lf 35738222026781) (lf 8855301932278463594524) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369885) (lf 1044957719029415956) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 945832893065134092) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 9002920916466635718676) (lf 13221601413)) (node (lf 188431) (lf 138551552344140) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 963870381587398710) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016103) (lf 134155384815672) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 3490139) (lf 765703199876530214) (lf 1155085)) (node (lf 102816082649227) (lf 7379562399781945344016) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714439) (lf 1117002666804412488) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 7305541231908302716936) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 107212048007184) (lf 1098999263142838328) (lf 3422773267)) (node (lf 1499191) (lf 9298059816646293913624) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1098983321566609416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933528) (lf 7453151215494289850380) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 720660063086346376) (lf 1135002771930857507) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980123837) (lf 1080949679992766492) (lf 16980123837) (lf 16980123837)) (node (lf 193522637176864) (lf 122608834625572) (lf 193522637176864) (lf 193522637176864)) (node (lf 8658034753) (lf 9002893890470824935436) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 846770192460890148) (lf 13355835527)) (node (lf 1826959) (lf 138551552344148) (lf 1826959) (lf 1826959)) (node (lf 15638012101) (lf 900822185156345914) (lf 15638012101) (lf 15638012101)) (node (lf 8255266891) (lf 1044957722250641476) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 3178857) (lf 1098997067475222566) (lf 1171471)) (node (lf 499725) (lf 1116971880478834704) (lf 499725) (lf 499725)) (node (lf 50033483997203) (lf 1117024657037197388) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936103172250681444) (lf 846751500763168776) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46731190509587) (lf 878307490654584856) (lf 9003056046445689634876) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 8855419023669752184856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694859) (lf 1004411577950584844) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1044912086343516172) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 8855274920576303972398) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 122606687027238) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 9003001976861882023948) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 8560054943508725055508) (lf 1204357)) (node (lf 85837127663781805736230924) (lf 107215269298240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115943859833552900) (lf 9298086850338686091310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134155989721284) (lf 990896932791222314) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 13490004103) (lf 3293511) (lf 990895278289027108) (lf 13490004103)) (node (lf 1335331) (lf 9150269686876188377104) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 927847081589702720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 118761350226002) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3449251) (lf 118759201636402) (lf 1187857)) (node (lf 1581201) (lf 783709903683698712) (lf 1581201) (lf 1581201)) (node (lf 64327135158293) (lf 122609640030271) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 945830694041878536) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 107212853313564) (lf 990910678565617734) (lf 5838675991)) (node (lf 138001394393243) (lf 9150404801462079504412) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869901) (lf 860290892853379092) (lf 6241869901) (lf 6241869901)) (node (lf 1139548161054572732) (lf 801717703244398604) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 7453367392674450538516) (lf 2483101701)) (node (lf 121508719730829) (lf 1080973874818842696) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821735768159698950) (lf 7600923349557583544374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 1044957721042681906) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3227987) (lf 1044946171204288548) (lf 5033385995)) (node (lf 12282290311) (lf 8855220860888101011472) (lf 12282290311) (lf 12282290311)) (node (lf 6241755205) (lf 8855419045659984740416) (lf 6241755205) (lf 6241755205)) (node (lf 1657395039200723048) (lf 1098999268176199772) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715085) (lf 734172510832263184) (lf 945864778902454328) (lf 10805715085)) (node (lf 133603213598867) (lf 9150422813661565763608) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748119) (lf 1004410478170505224) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259515496) (lf 972886380290555912) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759285257) (lf 900827139535339566) (lf 1044956074325377116) (lf 31337759285257)) (node (lf 68723570860061) (lf 900805693018800156) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 122606686879780) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 1098955282677432332) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 9002956945263654748180) (lf 1006706695)) (node (lf 1319063) (lf 981897981551394894) (lf 1319063) (lf 1319063)) (node (lf 1477237857281687560) (lf 1080963973643927606) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16712016101) (lf 945860937725395004) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143965709) (lf 3408225) (lf 118758396330022) (lf 42333143965709)) (node (lf 1053944579064422562) (lf 8043645186436697161744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16174932169) (lf 9298239987019668127816) (lf 16174932169) (lf 16174932169)) (node (lf 16443662515) (lf 8559919828922833928200) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 981891930814890000) (lf 7748515319844572790844) (lf 10403094675)) (node (lf 30239992635415) (lf 1080947480969445400) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903761928345) (lf 105012755988492) (lf 136903761928345) (lf 136903761928345)) (node (lf 8389615731) (lf 8559955859918876213260) (lf 8389615731) (lf 8389615731))) (node (node (lf 972865490711134344) (lf 878304194132918326) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564735) (lf 9298140883638609985564) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 122609640030244) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 972888579582279692) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 118758664650788) (lf 7305658333200028598407)) (node (lf 2214830097) (lf 1080983770423492698) (lf 2214830097) (lf 2214830097)) (node (lf 128106595131529) (lf 9298059835337991585850) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 1004413780866187334) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3342697) (lf 846770192461004842) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 9298275985030361579536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020456222141603906) (lf 981897974504915022) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250566740) (lf 118756382900232) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 83418980732527781374738436) (lf 927848735823216664) (lf 972888583340376132) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 9298275989428408090648) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439179) (lf 1004418175020449804) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615733) (lf 6936723446222775697420) (lf 8389615733) (lf 8389615733))) (node (node (lf 14698111123) (lf 107214866579514) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151776) (lf 864786791067549742) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990819) (lf 1004413778718703654) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 81367618846740) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 882786895388934164) (lf 1204359)) (node (lf 103914386186381) (lf 1116999922857476160) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 1116988373153251374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1098983323848310826) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004101) (lf 3162443) (lf 909834881834975268) (lf 13490004101)) (node (lf 417827) (lf 7379400270195359711248) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 1080969471202000960) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 1044950575089516626) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3219847) (lf 9003001997752602951730) (lf 10035172900632860393480)) (node (lf 131954281660560) (lf 6863008534118911098904) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135043605) (lf 860268901815189512) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 7231970428395444469768) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 8117513259410799607882) (lf 10268893319)) (node (lf 138001260044443) (lf 8855274910680699322396) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398294557) (lf 1004411578487455764) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 7748434228663000907788) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 8560172037099036901396) (lf 4630618117)) (node (lf 8117414157133615939724) (lf 5637767203) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 9150449851752004452406) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 122608834625592) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3424597) (lf 1098993765584617508) (lf 11476770955)) (node (lf 1368201) (lf 7379517363785671557136) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 9298276011418640646208) (lf 1695823) (lf 1695823)) (node (lf 1974505) (lf 5460866824533992112136) (lf 1974505) (lf 1974505))) (node (node (lf 1187977) (lf 819744752043212816) (lf 118760812396600) (lf 1187977)) (node (lf 16443138197) (lf 864774696976515096) (lf 16443138197) (lf 16443138197)) (node (lf 135804116164807) (lf 1004413776705437704) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 1044953869933412360) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10330428900450345598984) (lf 95668451049518) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107741) (lf 9298059818845317169180) (lf 8389107741) (lf 8389107741)) (node (lf 138553297944732) (lf 122607492284452) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 972880883000770572) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 8560280123490093989908) (lf 4764852231)) (node (lf 1269911) (lf 117660831105108) (lf 1269911) (lf 1269911)) (node (lf 128106595147973) (lf 9150666024534118629430) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 891820491177246788) (lf 16175145161) (lf 16175145161))) (node (node (lf 86321394720907) (lf 3514795) (lf 7305793449980110340134) (lf 86321394720907)) (node (lf 4093992997) (lf 8855337954478412857360) (lf 4093992997) (lf 4093992997)) (node (lf 16107815112) (lf 117653516222540) (lf 16107815112) (lf 16107815112)) (node (lf 16846315699) (lf 6936642379230459625480) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 972886383780216892) (lf 14161207443)) (node (lf 100617327796375) (lf 9150512885654113337368) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117012018962432152) (lf 860280996711710732) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8255266907) (lf 76969572335628) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959660571) (lf 107214598144054) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 7379517380278345973806) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 122610311200804) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 972892977628856332) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 118759201587236) (lf 13745036271621)) (node (lf 4362346521) (lf 1117024662070427760) (lf 4362346521) (lf 4362346521)) (node (lf 128107668906121) (lf 9298086856935755857978) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389533803) (lf 122610043633734) (lf 8389533803) (lf 8389533803))) (node (node (lf 5301723143) (lf 3457393) (lf 7748479281151949111338) (lf 5301723143)) (node (lf 11745452199) (lf 7379400274593406222360) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 1135024762163740756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028069) (lf 6272640657369000624136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657363) (lf 1080947480969371672) (lf 972892981386952772) (lf 86321931657363)) (node (lf 1405189058732695576) (lf 7379481341585722294300) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 121510733373595) (lf 1004423672578670604) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 972868788372684812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 981891933633462330) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 9150449847353957941294) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 909808493555646484) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3408145) (lf 1098959680723779604) (lf 155653)) (node (lf 51131384569877) (lf 900827140743299136) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 9150485876150976970798) (lf 1728707) (lf 1728707)) (node (lf 827429) (lf 1004410480452206634) (lf 827429) (lf 827429))) (node (node (lf 9740205143286557491204) (lf 3227973) (lf 111055640920100) (lf 9740205143286557491204)) (node (lf 10805813401) (lf 5756068777307456864272) (lf 10805813401) (lf 10805813401)) (node (lf 43435877294091) (lf 900825483691229248) (lf 43435877294091) (lf 43435877294091)) (node (lf 8389533773) (lf 1099000917913403462) (lf 8389533773) (lf 8389533773))) (node (node (lf 13892722831) (lf 3195253) (lf 8117450191423830261802) (lf 13892722831)) (node (lf 96218744414351) (lf 9150287705672744402968) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 9298239994716249522262) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 7231889363602151653384) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 878297595318222876) (lf 1044953873959944260) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 9150368772665060474908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 122605478903828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 6936741460621285212172) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3490077) (lf 1044916484390191124) (lf 1597579)) (node (lf 121506840682645) (lf 109956800512035) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687899719) (lf 7084387493895012302902) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257831) (lf 1004411580500721714) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 1098986069003108388) (lf 7379382255801213173892)) (node (lf 1368103) (lf 9297861653864642740240) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 9150512907644345892928) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 122610312216668) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 3383707) (lf 891820483057057848) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 8855256894083166552088) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 860280996443275272) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 8117414143935113560072) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 9003002010946742485066) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 7600923335263932383260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 122610043224084) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 882782497342423052) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 7748542319452104507412) (lf 10000343173)) (node (lf 270351) (lf 131954482479180) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 9150485880549023481910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 127556167467064) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624369291) (lf 3359067) (lf 1098999263142838308) (lf 13624369291)) (node (lf 1400875) (lf 7379535378184181071888) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1135017065582264392) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 630578718380752904) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 878307490117713936) (lf 120960775323704) (lf 5570207763)) (node (lf 16376021140) (lf 900803493995544600) (lf 16376021140) (lf 16376021140)) (node (lf 8191327264458147414166) (lf 1004423672310235144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 666609714423037964) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119307817394325) (lf 1080971124630487086) (lf 119307817394325) (lf 119307817394325)) (node (lf 16980091067) (lf 1134992876326453276) (lf 16980091067) (lf 16980091067)) (node (lf 23623368796) (lf 107764957872164) (lf 23623368796) (lf 23623368796)) (node (lf 8658067521) (lf 972885281047347212) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208302727) (lf 3309881) (lf 118758396182564) (lf 11208302727)) (node (lf 1564823) (lf 131954482479188) (lf 1564823) (lf 1564823)) (node (lf 128107668906183) (lf 8855301948771138011194) (lf 128107668906183) (lf 128107668906183)) (node (lf 876619) (lf 122610043617348) (lf 876619) (lf 876619))) (node (node (lf 85771571798154) (lf 3260771) (lf 9002956955159259398182) (lf 85771571798154)) (node (lf 4093943821) (lf 1134986279256686608) (lf 4093943821) (lf 4093943821)) (node (lf 1728595) (lf 981902372551442508) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 9002677715489687502856) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 878297595049787416) (lf 990910677894529084) (lf 1220629)) (node (lf 1107989974220161190) (lf 1134990677303263256) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398278171) (lf 882810539720867852) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 945832893064970252) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127819) (lf 1080971125167358006) (lf 6107127819) (lf 6107127819)) (node (lf 1581121) (lf 7084387489496965791790) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 860280998456541222) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1044953870201847820) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 765693304271880212) (lf 77978150488493595035746308)) (node (lf 85837127663781805736280084) (lf 107215269232704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926090784102505085681668) (lf 1116988373153185838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 945860936517435434) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907719) (lf 3162439) (lf 882808885621522468) (lf 9731907719)) (node (lf 12953329817) (lf 684626313297985552) (lf 12953329817) (lf 12953329817)) (node (lf 50033081278475) (lf 8855337980866691924032) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594113032268) (lf 1044946177043005514) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 13892706439) (lf 3252619) (lf 990910676686569514) (lf 13892706439)) (node (lf 1433745) (lf 7084333434206809341976) (lf 1433745) (lf 1433745)) (node (lf 51132995624981) (lf 14965792804) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 801715504221143048) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 878307490923020316) (lf 9003056050843736145988) (lf 1677910035)) (node (lf 138001394393267) (lf 7379517370382741323804) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 1004400583371014164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 8117333081340843999244) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1089541) (lf 3473695) (lf 972880883537641492) (lf 1089541)) (node (lf 103914386137229) (lf 1080973869248479267) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687883271) (lf 9297996782744185028662) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 122610043469874) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3490127) (lf 945866977925742628) (lf 2885804043)) (node (lf 10847144912192639614982) (lf 7379481334988652527632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241755211) (lf 1116998268757901376) (lf 6241755211) (lf 6241755211)) (node (lf 1974385) (lf 134155385634932) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 107214597963811) (lf 990899676335603768) (lf 88520417976457)) (node (lf 16308953267) (lf 837753099212242968) (lf 16308953267) (lf 16308953267)) (node (lf 1540295949585793046) (lf 122604673761288) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 70926621122665) (lf 7748515291257270468616) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1253401) (lf 878304193596047406) (lf 8560280157574954451026) (lf 1253401)) (node (lf 68723839311931) (lf 9150449837458353291292) (lf 68723839311931) (lf 68723839311931)) (node (lf 51132995575837) (lf 1098983322371915796) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056439) (lf 118756651499532) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 972892978165727252) (lf 13221666949)) (node (lf 516119) (lf 113255335444515) (lf 516119) (lf 516119)) (node (lf 40136939708425) (lf 1116992771199696950) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 882810542942093372) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957195) (lf 3539291) (lf 7231889380094826070054) (lf 1140957195)) (node (lf 129205167055019) (lf 864770298393133072) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893165199) (lf 1135017065582329928) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 7453115184498247565320) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 927848735286345744) (lf 1099005860212703288) (lf 5570256915)) (node (lf 31339772796967) (lf 83568521478168) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 1099000913752653832) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315186392) (lf 7748299120674179547148) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 7969714099905612644488) (lf 1135002774548742190) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139101174472861) (lf 1116978477548601372) (lf 139101174472861) (lf 139101174472861)) (node (lf 23623368736) (lf 111063492804644) (lf 23623368736) (lf 23623368736)) (node (lf 1056881) (lf 972886380558991372) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 882798990016725028) (lf 11208417415)) (node (lf 8191210140627507527822) (lf 981902379597906006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490495625) (lf 900822185693216826) (lf 13490495625) (lf 13490495625)) (node (lf 7181262891) (lf 1098986074036666436) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3211625) (lf 801734195918815274) (lf 1140973579)) (node (lf 1433647) (lf 1134986279256752144) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 1135039055815114828) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681428) (lf 882780298319003656) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 7748524331441874059332) (lf 46731190542357)) (node (lf 35737953558553) (lf 9298140881439586730008) (lf 35737953558553) (lf 35737953558553)) (node (lf 50033349713947) (lf 909832137485139980) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 1098955282677268492) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 878307492936286266) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 9150422825756193669166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 1004406082137194534) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 9003056020057410568204) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 9002776801278559600660) (lf 1335429)) (node (lf 86322065875085) (lf 963877535526600768) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 963865983540953134) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1004423674591936554) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 3342663) (lf 1044938474622779428) (lf 84122371432581)) (node (lf 303139) (lf 9297843639466133225488) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 105558754033728) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960527) (lf 122610043732050) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 3506553) (lf 8560136024794692288562) (lf 9346855575561)) (node (lf 1974465) (lf 8855220865286147522584) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 127558314950719) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 118756383064072) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 927848736091652124) (lf 1044953874094161990) (lf 3691175955)) (node (lf 102816351084699) (lf 7084387479601361141788) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369947) (lf 882810540257738772) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609204125884) (lf 6936777489418304241676) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 7748515297854340235284) (lf 4630585349)) (node (lf 6936696433977169445004) (lf 1117002671837872200) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393167559) (lf 864791189650931766) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 107764957872184) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033517067) (lf 3277139) (lf 1098989367538040868) (lf 5033517067)) (node (lf 15503646887) (lf 9150368766067990708240) (lf 15503646887) (lf 15503646887)) (node (lf 51132458639373) (lf 9298140903429819285568) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 1099000919389798492) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 878287698908119056) (lf 118760543928376) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 7379562404179991855128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 891817738707189768) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259515448) (lf 972892977360420872) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31338296188937) (lf 95668450983982) (lf 1098999269853921372) (lf 31338296188937)) (node (lf 4362575901) (lf 8043681221830785957916) (lf 4362575901) (lf 4362575901)) (node (lf 16913244378) (lf 105014769303588) (lf 16913244378) (lf 16913244378)) (node (lf 2023663) (lf 7231970430594467725324) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 990910675210174484) (lf 2617319431)) (node (lf 1319055) (lf 1080977173353726030) (lf 1319055) (lf 1319055)) (node (lf 1477237857281671176) (lf 1116992771199762486) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15638241481) (lf 1004423675799896124) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167521805) (lf 3440993) (lf 972880884745601062) (lf 5167521805)) (node (lf 1053937981793255562) (lf 9150449830861283524624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893181585) (lf 9298276015816687157320) (lf 13893181585) (lf 13893181585)) (node (lf 16577880275) (lf 9002641686692668473352) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 972885284268572732) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1116976278525280280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 122604942032908) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615723) (lf 9002677717688710758412) (lf 8389615723) (lf 8389615723))) (node (node (lf 972865490711117960) (lf 864791194952532022) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 532543) (lf 9150666010240467468316) (lf 532543) (lf 532543)) (node (lf 942183) (lf 14497079332) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 8117477196528920117260) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3408193) (lf 990885382684229668) (lf 1122313)) (node (lf 4362346525) (lf 1117012567442522202) (lf 4362346525) (lf 4362346525)) (node (lf 15638143177) (lf 102260219150394) (lf 15638143177) (lf 15638143177)) (node (lf 16846250155) (lf 945864786217418822) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154239499) (lf 3244397) (lf 882798990016839722) (lf 3154239499)) (node (lf 11142328850567594852366) (lf 6420169582758764707864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102157552558725185994768402) (lf 1080977167783460942) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 990866690986508296) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981044251920580612) (lf 107212584943640) (lf 8117477227315245695044) (lf 10182981044251920580612)) (node (lf 1405158271937331224) (lf 6715398554930970476572) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138003542139091) (lf 118760074739724) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389566557) (lf 7231871351402665394188) (lf 8389566557) (lf 8389566557))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 7600923345159537033262) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1004418176765280294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 846758097832935444) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 891794094777892884) (lf 1335431)) (node (lf 121506572230797) (lf 1135012670153392192) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 1135002771931168814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 105015306289202) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268844169) (lf 3244363) (lf 945863679390810148) (lf 10268844169)) (node (lf 1368227) (lf 702640711807500304) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 1116998268757835840) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 1044957723190165586) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224988445433233416) (lf 3375485) (lf 882808885621522488) (lf 1224988445433233416)) (node (lf 1466419) (lf 7379517368183718068248) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 1004384089891045384) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880279) (lf 7305757404690416893960) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 981891931620196380) (lf 9002956974950468698186) (lf 12282175639)) (node (lf 7010609527555859234970) (lf 9150422815860589019164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398229021) (lf 1004413777510744084) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007727) (lf 972875385442549772) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 9002893894868871446548) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 13086916684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393151111) (lf 9298023804341949300790) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044900) (lf 115461539381304) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3359063) (lf 120960775323684) (lf 13624254603)) (node (lf 1908903) (lf 819734302656217104) (lf 1908903) (lf 1908903)) (node (lf 61028197556295) (lf 109956800544840) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105585) (lf 630578717038575624) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 878301992559493136) (lf 118761349333048) (lf 1319057)) (node (lf 16443220117) (lf 8043645190834743672856) (lf 16443220117) (lf 16443220117)) (node (lf 118211661586583) (lf 945860934235734024) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 1098997065461956616) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84122774184073) (lf 107214061338670) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559227) (lf 85767544733724) (lf 12953559227) (lf 12953559227)) (node (lf 16913244316) (lf 12818251812) (lf 16913244316) (lf 16913244316)) (node (lf 1958079) (lf 8560136003903971360780) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764917767) (lf 3522871) (lf 9003001981259928535060) (lf 4764917767)) (node (lf 1269903) (lf 119852807913507) (lf 1269903) (lf 1269903)) (node (lf 110514274869385) (lf 9298276005921082507318) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 1004411581708681284) (lf 16712016073) (lf 16712016073))) (node (node (lf 86321394720901) (lf 3539297) (lf 972885282792177702) (lf 86321394720901)) (node (lf 2885984269) (lf 9150485859658302554128) (lf 2885984269) (lf 2885984269)) (node (lf 13826064528) (lf 119852807913548) (lf 13826064528) (lf 13826064528)) (node (lf 16309182643) (lf 7231790284410349322248) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 1134986279256612880) (lf 8560181066288524214332) (lf 12013756563)) (node (lf 135801968418983) (lf 963853888913047576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117012018962432152) (lf 860285394758287372) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8255135803) (lf 846753699786424332) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 927848737836482614) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 819750795330633774) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 127556167467044) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 8117513225325939146764) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 1098976173398310948) (lf 40133852274697)) (node (lf 270361) (lf 1135039058432458864) (lf 270361) (lf 270361)) (node (lf 8560262138234951729288) (lf 1080966172667183162) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584178253) (lf 1004423676470984774) (lf 7584178253) (lf 7584178253))) (node (node (lf 5301985295) (lf 3482023) (lf 972880885014036522) (lf 5301985295)) (node (lf 11745452175) (lf 702645109854011416) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 1080983764853276756) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582645) (lf 7231871349203642138632) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876947) (lf 1080971123154092056) (lf 8117513256112264724548) (lf 10268876947)) (node (lf 1531963) (lf 783712102170083356) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 1044940126306500620) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 8560036924712169029644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 1080971125435793466) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 9298023799943902789678) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 860285396771553322) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 945837291111481364) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3440913) (lf 6936723450620822208532) (lf 155655)) (node (lf 51131384569869) (lf 105558217064483) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 9298059828740921819182) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 891817740988891178) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143287027277830) (lf 3260741) (lf 14495973412) (lf 9740205143287027277830)) (node (lf 10805813393) (lf 6715299469142098378768) (lf 10805813393) (lf 10805813393)) (node (lf 58829979623499) (lf 7600959383852160712768) (lf 58829979623499) (lf 58829979623499)) (node (lf 1024113) (lf 1004418179181199434) (lf 1024113) (lf 1024113))) (node (node (lf 11745222795) (lf 3277173) (lf 8560172049193664806954) (lf 11745222795)) (node (lf 131403384971431) (lf 9297861658262689251352) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 9150666044325327929434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 7305676339897124077576) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 1098997069488488516) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 9297942725255005323292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 1004393986301149204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 7231889365801174908940) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3522845) (lf 1098959680723943444) (lf 1335443)) (node (lf 103914654638221) (lf 109964249694280) (lf 103914654638221) (lf 103914654638221)) (node (lf 47833655336967) (lf 837769591349788726) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911047) (lf 1004413779524010034) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3408207) (lf 118760543928356) (lf 1138699)) (node (lf 10846928735012479320070) (lf 6715398548333900709904) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 9298086860234290741312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 127557845901416) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 3506559) (lf 909834881834975288) (lf 9731956877)) (node (lf 11289920815357025861650) (lf 9297978751853001097240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 47834326425623) (lf 860285394489851912) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 8560136001704948105224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 990910679370924114) (lf 14429642887)) (node (lf 1548349) (lf 864776895999770652) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 990896931314827284) (lf 8389369933) (lf 8389369933)) (node (lf 2105583) (lf 891789696731381772) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 972888580119150612) (lf 13221568645)) (node (lf 221207) (lf 136352529055820) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 9298059833138968330294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 127558314950712) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3391835) (lf 1099005860212703268) (lf 13624500363)) (node (lf 3959808043) (lf 8855274904083629555728) (lf 3959808043) (lf 3959808043)) (node (lf 16040714443) (lf 8043708267617806041160) (lf 16040714443) (lf 16040714443)) (node (lf 8255332435) (lf 6936606350433440595976) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422740499) (lf 900827137522073616) (lf 127557845188664) (lf 3422740499)) (node (lf 134153036513428) (lf 8855337958876459368472) (lf 134153036513428) (lf 134153036513428)) (node (lf 9076798002144061571222) (lf 1044940126038065160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284712) (lf 6936642381429482881036) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 119307280490633) (lf 1116988376039227438) (lf 119307280490633) (lf 119307280490633)) (node (lf 139100906021021) (lf 7896134290838605381660) (lf 139100906021021) (lf 139100906021021)) (node (lf 23623073824) (lf 122608700391460) (lf 23623073824) (lf 23623073824)) (node (lf 8658034801) (lf 8117450174931155845132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355786375) (lf 3326265) (lf 1098969576328445988) (lf 13355786375)) (node (lf 1826967) (lf 136352529055828) (lf 1826967) (lf 1826967)) (node (lf 119310502125705) (lf 9150449853951027707962) (lf 119310502125705) (lf 119310502125705)) (node (lf 876587) (lf 1004423676336767044) (lf 876587) (lf 876587))) (node (node (lf 85771370446980) (lf 3309923) (lf 990910676418134054) (lf 85771370446980)) (node (lf 499749) (lf 9298086833846011674640) (lf 499749) (lf 499749)) (node (lf 50033618231379) (lf 1117012562409111628) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 765686706262540296) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944596496403) (lf 878301993096364056) (lf 1044953873423073340) (lf 15944596496403)) (node (lf 1107989974220161174) (lf 8043744270026546003992) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 67626206978123) (lf 1004410478438940684) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 118756651335692) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 837765193840148526) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 1004396186532397094) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1098997065730392076) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 6936741465019331723284) (lf 1106053)) (node (lf 85837127663781805736280076) (lf 927848738507571264) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 1135002771931103278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 118760074985514) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778631) (lf 3211591) (lf 945859281344233508) (lf 10268778631)) (node (lf 12953329809) (lf 684626313834856464) (lf 12953329809) (lf 12953329809)) (node (lf 58829174300683) (lf 9150485886046581620800) (lf 58829174300683) (lf 58829174300683)) (node (lf 1957999) (lf 1044957722653294666) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3375481) (lf 8560280135584721895466) (lf 13892968591)) (node (lf 1974447) (lf 7379481339386699038744) (lf 1974447) (lf 1974447)) (node (lf 64327135158341) (lf 122608834625599) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896983) (lf 7231925392399170682888) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910023) (lf 900827138327379996) (lf 972892981521170502) (lf 1677910023)) (node (lf 103916399583387) (lf 819740899189112860) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 105013293023252) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 8560054939110678544396) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3490079) (lf 8560136008302017871892) (lf 872488965)) (node (lf 121506572181645) (lf 1080973872671359048) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1004423675128807474) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 3539279) (lf 118760812396580) (lf 5033287691)) (node (lf 12282355879) (lf 783705505100316688) (lf 12282355879) (lf 12282355879)) (node (lf 51132458688525) (lf 1135012667535818816) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211049) (lf 1044956072647655516) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731940489) (lf 107214866432035) (lf 1044942872669356088) (lf 9731940489)) (node (lf 12550824083) (lf 8043618169236979400728) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1004406080123928584) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 972885280778911752) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301641) (lf 864786796906020910) (lf 9003002015344788996178) (lf 31337759301641)) (node (lf 4094124061) (lf 9298023790048298139676) (lf 4094124061) (lf 4094124061)) (node (lf 68725718556701) (lf 1099000914557960212) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 990868890009927692) (lf 2056431) (lf 2056431)))) (node (node (node (lf 882786900221427845) (lf 3195187) (lf 8117513229723985657876) (lf 882786900221427845)) (node (lf 10551816850932691550222) (lf 113262784577614) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 57729259986953) (lf 1135007169977614390) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 1004410481660166204) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143932939) (lf 3318163) (lf 7305676356389798494246) (lf 42333143932939)) (node (lf 129204361715851) (lf 7600923328666862616592) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 8855401035659521736776) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 972854494452875272) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 107212048072720) (lf 7305793462074738245692) (lf 5570453523)) (node (lf 31339772796951) (lf 963853888912982040) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441666201) (lf 860268902083624972) (lf 119311441666201) (lf 119311441666201)) (node (lf 1153058410180968664) (lf 972858892767887372) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 972865490711134356) (lf 1135002771931029550) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16980091037) (lf 1134992876326518812) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 122609103093796) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 8560181039900245147660) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 891806189405683748) (lf 13355901063)) (node (lf 1318945) (lf 1080981571400237142) (lf 1318945) (lf 1318945)) (node (lf 128107668906181) (lf 8855337977568157040698) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 1099000917779185732) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3260777) (lf 7231925411090868355114) (lf 1140973575)) (node (lf 25841409253391) (lf 9150666003643397701648) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 1135043453861691468) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 891787497707962376) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46731190509573) (lf 89620398833688) (lf 972886384317087812) (lf 46731190509573)) (node (lf 66524816023607) (lf 9150666008041444212760) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696388745191374874) (lf 1004413776973873164) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846119099) (lf 6272640659568023879692) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 900822190994817082) (lf 14698127515) (lf 14698127515)) (node (lf 12953559201) (lf 9297996778346138517550) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 1004410480183771174) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 747678904554389524) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 7231925398996240449556) (lf 1597573)) (node (lf 103914386186389) (lf 981891934036115520) (lf 103914386186389) (lf 103914386186389)) (node (lf 125357748953282) (lf 981880382318870574) (lf 125357748953282) (lf 125357748953282)) (node (lf 7047274567) (lf 1044940128319766570) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 3424585) (lf 1098981670956531748) (lf 9731907717)) (node (lf 319523) (lf 6420169578360718196752) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 963875879145537600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 990907379560972370) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3539321) (lf 972885283597484082) (lf 18143082815497)) (node (lf 1974417) (lf 9150368770466037219352) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 860264503768612872) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 990866690986672136) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 89620667334684) (lf 1098997069622706246) (lf 5838921751)) (node (lf 138001260109995) (lf 7379535384781250838556) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 1004410478975811604) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 7231925394598193938444) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 972885281584218132) (lf 1409392645)) (node (lf 8117288054694580748428) (lf 1135017070347386952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007486189767) (lf 7896071254737473241142) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 122608700391480) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9597722763) (lf 3293523) (lf 118761349333028) (lf 9597722763)) (node (lf 127005875364007) (lf 9297942718657935556624) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167947789) (lf 9150666030031676768320) (lf 5167947789) (lf 5167947789)) (node (lf 1974511) (lf 1099005865245966440) (lf 1974511) (lf 1974511))) (node (node (lf 1187981) (lf 783715955024183312) (lf 1044943972181000248) (lf 1187981)) (node (lf 12685041813) (lf 864774696439644184) (lf 12685041813) (lf 12685041813)) (node (lf 119311441649815) (lf 1004411577682149384) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259417144) (lf 8117513223126915891208) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330320810210796666888) (lf 107214061273134) (lf 1099005866923688040) (lf 10330320810210796666888)) (node (lf 8389140541) (lf 8855337961075482624028) (lf 8389140541) (lf 8389140541)) (node (lf 14832844956) (lf 122606955348004) (lf 14832844956) (lf 14832844956)) (node (lf 2023647) (lf 7453331359479384997900) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 1044953870738718740) (lf 4764803079)) (node (lf 1564833) (lf 1117005970372755534) (lf 1564833) (lf 1564833)) (node (lf 13490512069) (lf 1135007169977679926) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 1044940129527726140) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5167620109) (lf 3473761) (lf 8117414160427787976742) (lf 5167620109)) (node (lf 1053944578863022218) (lf 9298023783451228373008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174932113) (lf 981897974504865868) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 666607514057605128) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 8117450201319434911804) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 1134990677303197720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311374549144) (lf 860278797688422412) (lf 119311374549144) (lf 119311374549144)) (node (lf 8389615707) (lf 747674506507878412) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 878307492667850806) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 9298239962830412316700) (lf 516155) (lf 516155)) (node (lf 942187) (lf 14967046180) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 8560199054298754662412) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13745036271623) (lf 3440961) (lf 1044928579017981988) (lf 13745036271623)) (node (lf 270365) (lf 1135026963804553306) (lf 270365) (lf 270365)) (node (lf 14564270217) (lf 1116994970222952506) (lf 14564270217) (lf 14564270217)) (node (lf 15772246187) (lf 1004418178912763974) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723147) (lf 3285391) (lf 118758664765482) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 6715317487938654404632) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438002440724053245970) (lf 981902372551442516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114419) (lf 1044909887320260616) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046450943836164) (lf 981891931351760920) (lf 8560199085085080240196) (lf 10182981046450943836164)) (node (lf 1405189058732695606) (lf 6862972507520915324956) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510733439131) (lf 122610043158540) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389566525) (lf 7305658327697637818380) (lf 8389566525) (lf 8389566525))) (node (node (lf 14698111115) (lf 107214866645050) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 864786791604420654) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 122610043371558) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 882786895388770324) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 945837291111645204) (lf 1597575)) (node (lf 121508719730843) (lf 1135014321366990912) (lf 121508719730843) (lf 121508719730843)) (node (lf 125357547602052) (lf 9150666020136072118318) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 882810542271004722) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 3260747) (lf 118760409694244) (lf 110511187435657)) (node (lf 1400995) (lf 7600761199080276983824) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 1135012667535753280) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 1098993765584617535) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971784716) (lf 3391869) (lf 118759872757816) (lf 1224996691971784716)) (node (lf 32439284424723) (lf 819738700165857304) (lf 32439284424723) (lf 32439284424723)) (node (lf 12544200348022960848916) (lf 105012487553032) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880247) (lf 7453331357280361742344) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 1080971123422527516) (lf 1044953874362597450) (lf 14429659287)) (node (lf 9224227824150620029098) (lf 9297996768450533867548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 945860935041040404) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 8560090967907697573900) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 972886381095862292) (lf 4630683653)) (node (lf 8117414157133615890572) (lf 117660831105100) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489772093634) (lf 900819986133090358) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 122609640030264) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476787339) (lf 3408215) (lf 127557845188644) (lf 11476787339)) (node (lf 15637733513) (lf 9150404794865009737744) (lf 15637733513) (lf 15637733513)) (node (lf 43435743043599) (lf 981894675969966152) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 6124949611188743929864) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 837759150552727568) (lf 990907372917112888) (lf 1204243)) (node (lf 12617924756) (lf 8855301930079440338968) (lf 12617924756) (lf 12617924756)) (node (lf 135804116164759) (lf 1004418174752014344) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956283625) (lf 666609713080860684) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 119307280507029) (lf 963877534318641198) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115557187741) (lf 981870486714155036) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827035) (lf 14965735460) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 9002857861673805905932) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3178809) (lf 9003056024455457079316) (lf 4765048839)) (node (lf 1564827) (lf 119857706909780) (lf 1564827) (lf 1564827)) (node (lf 14564270279) (lf 7379562422871689527354) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 1004413780731969604) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 702640716170477700) (lf 3162467) (lf 972886382303821862) (lf 702640716170477700)) (node (lf 352293) (lf 9298059812248247402512) (lf 352293) (lf 352293)) (node (lf 16107815056) (lf 131948912214092) (lf 16107815056) (lf 16107815056)) (node (lf 9224480056519836713138) (lf 7748299118475156291592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 1135014318145765392) (lf 8117477222917199183932) (lf 14161240211)) (node (lf 135801968418967) (lf 981868287690965016) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006106264) (lf 105012756152332) (lf 136354006106264) (lf 136354006106264)) (node (lf 16980599027) (lf 882782497342259212) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 107214598209590) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 8855256906177794457646) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 127558314950692) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 8560235083095773691916) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 103358120001572) (lf 9739988966106397196292)) (node (lf 4362346513) (lf 1135039060579942512) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1116994970223018042) (lf 1663051) (lf 1663051)) (node (lf 925803) (lf 1044943978019749958) (lf 925803) (lf 925803))) (node (node (lf 9731956875) (lf 3506545) (lf 8117414162626811232298) (lf 9731956875)) (node (lf 16040452267) (lf 702645110390882328) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114405) (lf 6567806576947399835656) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 1116999920173121560) (lf 8560235113882099269700) (lf 10537312403)) (node (lf 33539064487979) (lf 7600842270470639566876) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 1044957718492545036) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 9002758782482003574796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129505521677) (lf 1116999922454822970) (lf 51129505521677) (lf 51129505521677)) (node (lf 1614019) (lf 900815588086579246) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 105014769418282) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 118757188206612) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p35364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451c306914910721fb44449259223e204488986c310661f8c44d884d0c1e44ac1fb908700820a542fb85e30bc2177c2ee841324ba491428787e9227a44ec28286650ac2125400480b5064e43dc1be82d6902304e48a3860f2256492c7d69231092312a4259913b228a08cc248924b1f5a204478a925b8086494609880e0a46304e48a3860f225618341fb914924720cdc81048118272451c307912b07ee421c020860d229217842ee8811089a48c2908c139228e183c928912a827318cc09c9211058549360d68084a4234844843524783fa16ea91fc13701c548462f185dd05be48fc90890f6a4870a5441982a28e9f1d943df474b8e9e1e943a55231a26a131425148b58faa1e2a41ec29505451fa628d85150a1e40848a2913d02ae1fa2408c5f70bc2177420885150a1e493425247e98bc2177c2879242883317842ed8463088504e63f481390c66184c23684188fd304e48a485f70bc617842ee883d210e0a54408912b008e00ac9189021007a496c15d90d30c32491c41988370fc61fa446f88b507f619942ec48b5916a44ea92dc6c10d8644f40b09112a4a71dd428c86f0916b22d42525231a10e20f42f185e1102244ac023802b1c82390c1748fad05ce494c88f4811a4be04e48a485e10bba494441987e31162204402180451f5a408425584b50a3644ec8a292310949204692888390fda222441b87e91022497c843804107ee20f409c91490bee178c2f085db005604fc92d90210a3610440ba8449089606b489a80a5088604c42628fad095644ea92dc13f10721fb444488330fc622c41fb8139229217dc0aa8157222644f4361850f09ee1044292925aa4a3494484352618086223292fd08700820fdc14a8139229217dc93080452042497c91c5261a10e010414a883d027245242fb85e30bc200ac92e925f91121fb441c82a2a4bb0fdc91c84132042143c0ab913ca4b717842ed84490896111489a5253a4ae08b4907812501bd20f641e908700723eb492c9253223d49661739086a49f0e3c13648f5921a23d241ec83d249e421a929c06300c2003c7208e4324a5495e113812d01bd494e09780df044e086c136524f80ca434c14b924ea48f0a5c2fb9246907b421c41e88ed85be43da446c12f01c520f62ee85e300ce44d430b806521a620cc3f1883d00a20a5c15582ed05a91f9e3bb86f0827317dc308908722560fdc0209245111a494c41a883902721f9c3f685d311da222420792558cfa18fa929d0870c2244ac928c041052a493e2fb82a2911b491484386112256010414a85f70bc2176c224844b08a244d478a80670886131489d866502720a8a248c4a9096e44ec05e8fac827320e43f6888910661f8c44690870c2244ac02083f70c1a451c2fb85e10bba12448108139081e12a425984b7227645147d6822f009203840988f15094612ec26291350c2e015c21741398c2244ac30691470bc617842ed8e411c8611242258451226a3c540338443008a1334015920f038604e4052449190721fb444488330fc6226c8438611225601041fb860d228e17dc2f085df0bb63904721924f227612a4209840f0a2211242258451227a44d478a80670886111429e84bb099a124c24880ab0ac23eb428280430262057c05280e1050a09b2927c611225617842ee9251249e1292928d0870c2244ac02083f70c1a451c2fb85e10bb61044224844b08a244d478a84c500ce110a927c5110a2e493245ac8b50a32144c926d1450ae644f245ac8b5120e48c437887752289492e1749086a4931c940d48366a48f0a8c8435245a47e421a921d13d0ae61412920c89b1232220291fc2df05d243dc05d8fac883300940088418a47b0094008841ca477070c0de826ca473181c01f851b0825107e2f885df083d48de289814502ed48d639281a90a8d48ce13b824f0b9220a449288d0a46315842b9913d07fa1b040a284f8a45f20dc916c8f7102148ae2b8824f118e248441552298e721cfc3df52278096106a912c1930e1606ec911c7372443206c46d8914a43f1d8c2c4521d8176037a90dc73d0e8a1efa90cc4030cee031c251521787fe11a420d521587fe11bc20e52138176484617d82d4a41f054c0a8826ca3ff47fc41e520d8b861aa4268520b85c241d23cad09505c241da3c9c7930f461e52904d08d05c241b2422c19d03951fc63f88844a40f210c449c8cf112547f61ff91fca40b246444d52038fc62232900c88d23ff246447551fd88d210628fdc19f04d9219e3f88866a3f31fa445a51f78c2e10ba8fac7e711d921463f48850911f1f9c44751f387fe10628f8c3ff083920fe41f891b109d47be1ff841ea3d300d4019802f005a47947af91e91ed547b648d883ea3d7183c8f4c3ff08d6106a8f3c3ff0c22107a450c7ed114147967af860f1ed5478e48c883ca3c3048c8efc8d7101323f440441a78346069c01551dd834a068401551db8336066401551d98ec607bc2c451d781e2048248ec869124a24728eac3d507d504660688118a3a70a7418282d0a3a3094c12d823aa39f0a140ce81d2a39b12c425b9126a397145428491429e67112c2288f32a393139c51f51c78f561e8c0f683a0a38b01a4036826ca38706740e851c18096107a8dfd1bf238200bc0198f3ea38346fc76b80391d7546fe0188037007a3af28dec4b709663f8a8ddc28307d1) (ReplayFast.packedGroup 6 0x21c441d480190e220023fec8710ff9215643888548fd7233c3f548b7919e22da47dc8fd11f522ae47e88aa913323f444c48bb922622ea460c9131181225e489889691ef248448f48c79242231a435c92110d5239649288e48fdf24943f748c5924a231245ec9251179229649288a490d324944344857924a215a474c8f7120d218e47b8862913b243444e47ff921a1ffa430c91b10c1237e48c88de8fc324643f048b1923222c23d0c9290f41239e49387a091cb248c3d045d991ca1762471c8e30bb1238647085d891bf237c2ec483191d21762417c8e70bb1093e417824e905b20b412748299062093a3f7c829049d00363f7800c8fd71fac00647e58fca00323f0c7e100194ca602691ee87030f5c1c0438587ae0e121c3c3d7070d12561fd849489f30ff427c5305853e4c1297bc28325ed4b7e1ef92de883b0ffc20e521f8b7e487a955c3dd255547061ff91c0a5970a7c96552af87be4aba960c40525814c9e14085caa2931f448a4526f880649ba93bc6dd24ed48c62019230a4730fdc91c441980ce106244dc3d71135497e201925e8fdb0fe43f6441f8096107a11fc3ff047d489e1ff9226a64b012c90b52158c1e48528ecc5b323b14c8e02691fc86130f8c18444d18b861342168c29f05a10b5614f82d485a70a7c16945858b7e161220bc3ff082d129e20184a68943100c250449f8806127a1b2c3e106c90da61f0836886d70f841b544ff880a13fa1d2c3df07490e7e1ef839e873b0f7c1ce42b9853a0ae216bc29f05ad474e05f91d28a0f10142834501880a1402222c4010889152e2e0854a8a9317042a445478b82151a1b1c3e106c50d9e1f08366866b0a8419a42d9853e0b62223c401088d110e2008442887f100421f444188021102251c4030945129620184a48a0b101428245438b82150a2a2c5c10a890fce1ee83f28b1b16fc2c645898b7e16222c3c5bf0b0d162e2df858aa5fb100497e52d18a9e4b4295cc40525714a6614f9298a46b170491a524987c249228f5c04b23d54c8602691e6a4fb050c192927d02ed4c7e0dc931d91aa20664898818a63715dc136482b9056093a978d2f121d54c662d192e6a62f00fc208531590b6230e46d88c290b3244c42c531380d209b2988d3090ddd4c3e0f68234a61b1bbc985c41126132224484530782864a12982c2fd017e0b52981c6b912114c0631686250e8d4bfe032807108f94bf6038862f088d4bee15087650ebe0cd2085c10b020e00aa208c3f708214be61f0871b033a0d9a97bc7d10b914bb61d592eca5eb4bd4289850f206d4bd6826851b22f54bce3b185b30f1d140e2028502a5e3437428d9008a5df0ed4976c5a525cd4b460cf92d0a5d709d41d592e983b60832972c51322f922fe28d851322fd090e3e492e509ce231446389251242234445f85c9048614aa413c7c90b4a4b4c13b88dd041a21fc41352e785064b32972c1e70eba139c2b752e3813e4b8614581caa5bf1d941cf525d81a2497410552ada55a42747fb850d21411076023841ca5bb17042aa52db8d361a642fa52d987c206741b152d78f92172439992d591aa24464898910a5a709dc2d285c89fb312a425b8fd8a56741748c58511235d4a161fb803f02ea4a1420845038dba140a5ced2b3175a0ea45ce52d18b821c8421c8548a59f36bc75185111cdd140e0b08502a59b1f442e4921123a9286e50d83ab13fd4b2e20186770be94b26024921c87430f7c1d052c784a2096c0e552c584b2099c0e552c3a56a0a1412d8238a583055c28252bfa16e142484f52bd8b82156295dc33500560b2c0fa83a2a57316fc2e084fea56f18b431487be864b0a6c19252b5850a072a959c3af076a319a63fcbcd18fe0eac65652b1880a055c28152af8eca0e82956d2ad1ffa142480052ad8a2e144485c47f58faa1fd2955c7d707e54aa62028502a54f185c02b8641010a4a9647887fb919e1fea951c28b03a54a861ee828d07960fca94fc0f105ed0e8e1ef83a2a53b0f7c3b283a2a53707b411d52998cee031c16b52978bfa190294ac6a70d4617d2206c3f708192b6656c80d117614a4e9499185089e45ba949c451089a4652947cfad03663d3a946d28d251e12a47e3529188a217f4208528f895a4a367ea84b31f854a2e3d687a30e994a2601d92878c06104a444c8cf1111204e128825b03a51ae646788128d6b1ae435a87bea50b222c40ac87110294a0e3eb8790a5031a4c1ed80f105e90fae3e183d505060edc1f5527f8f8a0fa22e5c7cd0b9549f6426880ea4f703a43e987bea4f310042e185c1088d213648c884c83ab181430090a483a3074412981d4a4ef0584283435587b20d5293ac035081e0204939c491110545261ea9148a4e300d4207526f817a1282936c5c1034e00ac0f4826ca4d721cc423c925108d49a62e5820b24cf234c410c921104149961469263833e074a074c7610ebe17d2072c0e5002203a292fc0bd09454976124811ea4b31d8c2d98790a49707742b85231817a1292908c87b11b3236c46c514985060fb289ec049241e00aa889c19d051a074a44dc75d03ce0e12408c3df0eda1fd634c87be883716fc1ef876f0f7d08fe026841a847b08f4128823e854717fc15147ed8c3a017c21847e981061f8e41a849192361fd209cd2110272451c307912b24963eb441c87ed1112496488f84910272)) (q (ReplayFast.packedGroup 6 0x20f2a3fd475058551f62258617252d51ee1f183dd063551e6297846528ef188c22254758c2251ce238841ca8e304ec052546f808a184423891f0a8d71bbc47488369aaf0ba46ab447388e651aaa36c6c30ddd51ae307841ca8d31b449605467a3be4f12a32c3d70eb223929b4c27f26d1518e1418281159d1b5e36d86d6a8c3034c139820ea8bf1c2c39953b781fa4edaa2ec4b7206d500e14080f328061732a2dc0330c12516604294578fc620f2206c055006a0214939840ca8ab09f4a29c1b9103223542e6545183f21dbc2c4532b8f864caa07fc0ff020200aa04ac1eb03d20254045802aa69b4d341f6438583b61d641c2544f8fa24f129eac28127a90d5e389819706ad4e961dd82c7274951362d5820ea897064c385852aa8930c743708346a88f4774015832b06cd44f605d829f227950ee1b8943aa88b0dc40c8870d06ad081e10282071e9d510e94c829f0b1a030c0f982d70bde00aaa20c1a90a952c1e2ca8b06a87f09f40dd543d8e161cd2a1dc191272d50e60f48234a86f4a3425884b722e9056e0af815b04d950d63448b70a867134426d51bda37a460aa18c46d27d150be2d385a90b422f3a625c1910326312a9cbc7c904fa4e5aa16c1ed078608d2a15c3df03da09b2a14c1ed07454f3603e93cca84f0a249555425855e0c229fbc19727ed4d961d482c726c9508e32f82c2a8430a0c9a1c2c707521d740f39343283f0e1c43ac86b10e950769f6840ea78f0f1c9e3541b85064d0aa0cc1ed255d505e12e93050745497692e9415a3be047a416c82d023d504e14093870241504602180dea53f064c94f85cca81f0154156540d80fa06eaa05c67505ad502613b925ca80f0114052540583420d8aa01c4c1280322ac46b53ff8b4609f499553fd83521522995c5c926561dea9fdc4050806161a9fcc24b02414fde3898354a73b07dc2c548a9a73a22a29fac829115d4fce0f9826ca7e3015430c9288a7df47d447053ed8c824fae8fa8882a76b0f7c9da53e9808e47ca9f3c81910ee0fb29f2c62b08894f8e0fc83a0a6cf0b54168867726cd4f8646088d4a6634cc426053df82da082a9eed1df27554f6e46388d2a7b3475410793d7904a21ea9eac0f3023d4f4e9c68410a7a322f446885cca79f07a40f5802aa79b06440dd53cb8da24ac2416c80910594f2646388a6a7234e4409053c783da4a729e2c2810b994f0e2e693c181e2234446b884710124a04171811ea77f1e943d68790a77b1f141d69368a7772294260471d8e3a1efa9dcc481276f1a5c26053b58ed20e8436bc6d70f7d4ece34b82f4a76319049d7d1f510694eb63b683a2a6b70ee49ad5331a662047a9d5c0f1023d4ea63e185c8a6ef0ee49bb53a7858a4a029d2c1db0eb20e1a8fdc5c123f54e8e13f80d526d1226644c88d6a74306040bd802aa73f0b1c1c3539d918214b29cdc07d02414b3614183a725994e66140807d272f173498e81baa70b03449c25395809647ca9c9c25d243d4e4640c8806a71f20f49c6c83b11154e2e03e938982464e1e8ef85cca70b03c4163811f25024e0e4238802a703098c0e5537f8eba12042b8537da3ba0da29bdc0fd09854de62d59340a6ef09d42d592cca6eb1dbc2c6534184ee0344993934111ae0924404811ea6e7108c9b8c713032e14b29b7c19d06cd4db60789368a6d701240705369a3aa4d3408f43338ed207c419983a4a6cf07e42c5536583ce1d741c34f8b85d23e2a411c20f1046047a9b1c25504c607329b0c19d06d14d7e16a83a4a6bb4d348ea535b8f8a47529acc1ef0b154d5e3178444a68309dc9a05355908e0bd29a9c1f90ede162a466c81d11994d4613a934f8f9e47529a6c80b10f54d2e14193498fa247549a3c87b268b23642e653438fa247529a0d32724ce083a99fc8d910914cf64048120a677076c1075339841e4cde93385c8a66b1d8c2c553338f2e475247fc8d911fd4cc64528802a65f1a5c17b48239012208a2b7c7570add4cb613181d2a65723dc469530da3be048295dc889105d4a9e47288d0a53f1fbc46851e1850203548f085c8a5230184031826ca5131fac4175287a3c24c9a480c24f11cd20364068900a4ff181c9865275886a1522938c757249549a60798120a4bb1f0c2d585c8a4af3b5c2898ef8a4a70a8495d52138c0e490a8fbc27324b9090e3858242a377113c953492984ee49a2493c3f724e924963e485c89247180492949218c121f9a08cc2730231247e25b9288923700d494847f58ec21fd248cc3db253d244e1ea927e921b0fdc943490787ee49c247ec3f923ed0a8e14a82a291b7010c92b48cf853e484a190c29b06410fb61ea83ec85eb0f6c17a449787f6125a465c27f23ad10c61fc843086af0f641ab42ad852e0ab2154c29705510aae14b82aa854f0a5c15342f787b60bda178c3db05e1124e1fd849286b30f641ac438387ae0e0a17cc3db05f10bce1ed82f2864f0a6c193432385360c8a43fc3d523750fa61ea83e887cf0f541f3440f87ee103a205c3f70815104e1fb841289ef0ff427b442f87f210ba219c3f9086513ce1fe84f289f70ff427d44f587fa13d2414c87f105121f643f887c90df21fc437485d90fe2172425c87f1095207643f881c901b21fc406424f91b6093a412c8db104922b646d88ac90e3236c465480b91b6202a40dc8db10350036438800c9077) (q (ReplayFast.packedGroup 6 0x71c11781889c4723a43774e078ae613fa69cc51b260d34d639486c980821b2441e4d2b80ae0212693cd4b0e5e34aa33ec03d03665162134c269299219f472d8e691b8a185c15d8d31089e00cc41e883523ea1904372c72f1c691b169d7863c8cfb09a4a6486e50d863a9c33e8dc90d8a5324a7494eb1a72199ca6f8e068d9320d48fa947c8cfb3a9c361867d0576347c30b829b07ee0f4c3648dcd29be36d433394c1105d1b961fb826929921b9473f8ddd1c620104a4a8e9b0d82143c41e8839106e22244748411121a247c490844d096612a46be8e571a8e3abc7468043026202f411980e08dcb0fdca6486e51b92388c14a8041292a39d4360850f107a20cc41c8837111223a448d890d0de234d434088de8dcb1b946934d99a7a620f2372d4950896185c1fb83df07c20f8c33e8dd10d82143c37282b90bca179c19a802102aa0b646c18db5007e0a6433392bb08211b961fb83df07c20f8c00c801b00ca0cd468f85ed12360b644408db50532538233ec041052a112c30b83f7107a484c41c8835111247d4208840f28fa18fc372867d11bd09a6a6483df07c209a49c794e71a4e366400d8065066a1b4c7368e831a963784a72c0351ce34cc441e4d999a4e3664a764e1f80ae06cc0424d9987be0f841f182b90bce0cd40aa94952992387c6e48e751b320104151851127a5387e1ef83e107c60ae42f3833502aa04fc2f294951c3e37446c18511250a36f40d98e709c3f0104151933129c9349ea648e1f1c4636e402082a326620aec69354ed9cda371470f82e706723932a73d4c929ce396c22794eca9cf5324225845129cd4e3e6ee8eb71c620ce41738e5684d309a47348ea79bba0aec6a394c91cfe11340208ea71d1a12a49c78906a9a302ec16c4ea7a9be0b7c70b426984d2534475354ed857634c2a68d4e929a234e615d8d38a9a3537c15d94d0a9d701041fb8d350536532c41854e988fe53a269ad4c907c20f8c30a86170572019469a54e98f660f7c3de83e107c653942f286790572006416854e7857634d2a72c3df07c60b7c16982bb1a493a9e1348e718576347a134d4c904d2396c6e486c5808211443628e710952533420746c5a992537c16f8e0684d30f4c1348dc50d921b146e646c9806a185c227805707f20a6c2548665081e220444588832406237c3fe8ea68d8b00d430b844f00ae0fe414d83d329be36d433394c111e220bc31f86410d7e1b2c36486c50f8e1abc6e888e71186539420788811116480c3fe843128960212a72c3e107c612cc25b8dd91aa615cc05e8505094a006c2f282b8a983537c6da8667006a185c227805707f20a6c44987fb111223f42188085120e12ec29281ad096653046ea8dd90ae637442ac86cb0e52237c475947ca66300d422788391112241c25b84a9266109a630b844f00ae53243de82690066539415182df107220d470187fb23ea537c041863f09a2044c35684dea9cb539c22794e5120d539e0198617089e015c1f183dd1116220c3fe91f5010618fc08986ad0635539601984b709520a8c998c617089e015c4198839106a480c3fd91f511fa0214041863f04f203cc3579330a9bf0f7c1f194dd8cee031c16c54cd9116532e41d82a29d4f47d447e84310d961b2436280850c7e1904348944b0f8e382e46188e68153355ca6483df07c20f8c05485db0bee17742ef860f0c220ae402880190036019416c94dd29be382c6f082df1c35382e1ef83e1066a0f8c16c8e0b1b720b7c6fe4e79907a533427b4e0b9cf2382c2348ea69c170fe4361829b08920f7c1f182d90c2e532c90188df29c223f425d86650946382aa65c8332996538e01982a2a9c3185c1fc8d40a9bf355c05483e307c2176c15c800f23e5537668f94d185be34929f7d3ef0c81368e9d7863e9a83199c46f4b55801e47c2054c0a91aae52b415d8d40815302a43d583e10f720f7403a94ad082e11aca6893291b461d3472081b3166e2c7c1b78b54a9b72d54a69d4d31899536600991eea9af179425154d5a68a216aa69c36d06e23272a68c26504ae4ca40e640a98152355a9d8c5ff27620a8aa67c7e30109521e44787e4950f2a1c1b78a889cf311a473c4e298286521a054d4c907be0f841f191ef082e003c0088013005a0134023804b057217942f3861505b211a46ba8e790152360c16e8d888153383c1fc80a91c523502a66c8b7107138a62248e29299711a46ea4e2980ae0f7c1f08335052a532c90187e1086205140a18525255238a2a65c7f301aa020aa64c3e107c6531e3178071057153167208eab0e5e3a9aa61c03d0366521aa60c3e107c6127c25094bf8bca006415c54bd814a52ee00c80e0a973010430594b7a71e104aa5ac83b107952ce35d84daa963183c99454af8ae648c2a56c469082d37962978db180ce111205ac0b50cda12526abcdb11aae0b7c6f254ab84660f42a54c46d0839529e3c483d0a94b15cc2da54a38c224702a50c3e107c60f745eccbd906e22c326abcdb12916355aa4fc46b082d52762b985b6a9371b44381549988de525e3078416a92b0f7c1f0949382c21b7419a5215809a4852a48ccb706e230e2a47c3e307ba523635d831a8f43212c3d0548b87be0f8ca44530382ea4c0c377546ba8d620f2a44c0bb05a1521e0ba922f05455216227861700ae10c2a41c6110839520601e8175245e) (ReplayFast.packedGroup 6 0x345a438c915090e0b6c3f381791a9e52546b88511028a0104360883d10e220e441b86b911d238c20bcd495124205e474d8e3d0a220514020883d10e220e435c888902ea05dc20881ad036607f42248d931a8d38f6a4a8e9b0a22051402083df07c23adc36983351c8a004c00d883d10721ae44448175082206b40d98449014a351a706c88b1076367e020883c82f352540bc85111d2634f623a8e0c82f30104a4a8d9f107a20e435c88890822112407281fd246e05e471e81ad036634f471cc0431c6b02946d3c01901c5367e0208e39107a20e435c817703fa03926c9c043297934c6009802101c12486a4a8d9f008234c46c9883d106e23a46d38dad0a1e1b044904da787be0f843698d95866a352e010801301c534c6a4a83391b3e01046d6850f107a20e4444841301ca12cc1198da68fcf121c3f381371a9d1f9e0548d310226245402082db292a20f441c88370d721fec47487e71b2a38d46a58511025e34f26a5c0a90082044c41e88390ff61f9c35c8d4a9c7304fca754d4b808204bca4a83df07c234f46a581450da605dc73083349c6b525428d812f1a7a05143608e3182ea1bbc1f083dd1c3b0dc41b98c349b2b02a40208113107a20e43fd87e71afa0b0468b4d31826e357a48ac48705b639a46b28d951a62523a438c83d0d82144c0a283fd01520a5c1e98833107220dc45886b911d213dc27c923702ea1bbc378870b03261d5c2cf81dd04e21f0439b9225122a0154438824f0fc202bc2b84d31822600f40548e35107a20e43fd87e7025e34c23f3c055036601fa33dc5130d821f9a243c2db242617b419b84871aca393461c92ba890f010424394b51215121e02092130bbe1afc2f3833b292a121c6be8d711b02143c377883d0e5220e44448e1d0821121e19b921302aa0ceca4a84870cf638c471c82c11cad2c261b78373161138e635f89209c630b0475b4c3987be0f8ca68467b809219ec75085091d5638c4759467b8092143c28a8e931c623a5a243c3372426177c35f85e702aa0ceca4a8487187219ec28786eb0eee394a33dc0a9187219ec02a8041107a20e43fd80491d6e3a842848eb3045e06240d6807f010a044c2248e0d8d76138a61cc041107a20e444484110dde112475b8e0d0cb2196e09b84e2890f1ca4024804107c20cdc90985df0bce055419d949501521ecc3d583dd107a20e43fd888929fe3874208840f090e19ec02a8085035a0dc41b98189185e08bc32d878f18721a1461e4e1d8892349a706c44901520a941618d278d76197a446c055010919ee69e850f1a95121ea4a831d1c3a143c71e42dba92a0c7405482970c320b6c1fb8041090e0cec90986bf054620cc41c8837106a478c46f888911d247d4446867b1a4e015422882ad29fa0aaa33dc0a90c3219ec92a840e9a4f34f46a58d271a37143c377488d9ae236044468d5e8cf7112c3198e0d0cf61cbca628d1b1c7119ee05486190c7a19ec3754e0d9d063aac68dc0671d4d223628786e58e5e1bba243c2db292a0f7c1f084871b3e353c372850f1b5a1b4c19a8013004254044468d1a9b1f18cc152807505851b9602083f70dca346c466d4cd12351b961ef83e100861b946d686d3066a008444646e5a92a367c3608041054620dc47486ef0e5e363a243c2db00820fdc0548619292a0a5c1ef83e1054620cc41c88370d72222447486e50a3648e448d84110892112c70684871a7a39d4021813100ce02940d681751c7a04fc39783350d7e1bba243c8b1028a1b0491b817511be13dc27c86ef0de209c40c984870eae1674925872f119a06ea706c8b101520a5c6b88d171ad20514360806711be13dc27c8525090e11042628d6c8dcb0104151883911121ae41fb949507be0f843728d711b02051428886d3123610440ba83351a2e11240d68013003651c2372c041054620e444486b90dca522c1fb949507be0f847068e1b028a1444369817712360cd40fe8d250026008492846e5808202a415194950dca53a400980211c7a223469e805508a219f2730c1fd1a811b9641c86b9015218641ef83e1028a14440bb81fd0dca0cd46a0c013004204dc07046e58d7e0fdc05482971a8220ca16dcd650dca0a8c01e8d9529160cdc16d46e59aca0f8c1ee8839106a1ae48fa95011a621b9435695028dcb525473080a90c320f7c1f0863f0c7a11243728e6d06761b4c6ca8335007a008400d8145008604bc05281ad02e207f4a085503825e0c6aa80c0750c6653fe05482a5058553f641a91f510721fec04180850c8203c413c819106e21c3408f835510b2201aa7dc563092953e60558492a9ef53dc01a802f1ac953de698803b1a2d53d66ad94df1ad94e3630b863e80cb01947464e498da24aa270ece49067638726abc83d271a103a054cd57057a02a2a79c041006a347aa78cc2f06e2323aa77c5ed05b153b63a1865ea9d70514a74c3df07c2525419a86d31d41539e0a181451b7252546e854e1a4e61042a60c22f01c152fe01a841124e6020a9e9c0351116220c3fe91f5010a0dc494b53af87be0f841f1826985a652fc16840a9815209a49d785ff0bfa37129d7ce690c163772134c0a904d2355a9c7c34104620622983c34924260d0216dce0305b6393295dc2db1c05484e1ef83e11d5f055419a4ea782623a3602281c708ee029273fd2210371396e356863e9c63)))) (q (q (ReplayFast.packedGroup 6 0x13d630c940e80f301e427a8ed49147185c227864089eb05147b694c31f65033e8f687e480f301e41748ef880f301e417490c080f305142ee85db005a004400783fd05d201e425890b5094a128c61d8561097642ac30b844f00ae10bc51288951122205400691f9019e13d40b98525035a155a03cc14507fa32f451d844f2156110c26284bb216a02ac332849311462054006807902e935b62588492884b3594212880fa18e0ba47f64425884a122685f82e91fc910960168011001e1b040a285dd0bee176c1fe8d6d23ca3b4c14a8d89101e35c427b84f90a4a158422284a51f9e3f5c2448cbd084a155439486651c4617626c4c14500ae3f3c22285251cf135c6a5a88b8901f0a54360814507fa1f84006880f120622e40ba86ef09ee06b46b84d6d85d23bdc36081451ada13dc45c88b1102a240c91b86f1124607f43b885bd218535b617486c1028a0ff429284452152015c6c48cbd147610946b684f90ac2129485980ab0cca4a226b6c8b91162205448181750dde06b46b64d89828a12c485984a50ac2155c27c81ad117235e640a81749ae314946b6c7290ab5359680182e91ea5358e25b840e9a9f1eb43d28d258e021e3262bc725288130ee2ee85db098a110c61cc019094530d601c80331d9120fe41f883c985b0b9c19e8d6290cf182c6cf42c98592219a48bc6090d8620f4192883f909a20ca154c917106620f42e885cf064a20fc1544917a3c621347184867828e0b6e6b2948b05be380a164c779028e05e405480410c160b6c6ae8d4f02860b246ad8d5f069a20f441991e3109a0c942ea86bf0d960ab46b8805100aa017c68b8d691aea0f7c1f184670a5e111495485e500420b62164c2c91abe02a41a68866892f1fbc43942c98286182c02085110a2e146c6b88d791aea36043688d5f01520d3441e883323c6213490283250642175c2ea82a9055a0b24028805500be345c6b484670a5e110427f84bb0ac215cc24b8d6c85b70b6c16f8916985308cc4904c2784ea4f62490c13701c9245ea4583df07ba362428b851b1c26386c11994a685b7522c305804107ee0b7c6fe8d890286245c714883d035a20e435c888902ee104448d81fd08920b6c6924917a91637f470b8dff0286182c020883d10721ae416081750366349248ac60b1c19219e1ef83e107c630a41638bdc9063053c36584f88ef3051c3bc8d6305be522c700477985ce051a1bcc34d06f119ee43e891682970c9c42a8830828f05e46e28dbd1aa6051c33d814b07be0f743bc8d830a2e24523bcc3df07ba08b41e8467b829636e4054834d07be0f841ee8dc1291636d41bf8c25076e30b20a5c7791b7202a41a683df07c20f740a58dc1067e0d0433d86fd1ba230ac61d8509075637641178b928cf736e419f867b0681052e3b889211ba20f3c433833d0295219e3bc8db901520d346f083450c0e1b0c375804902ae242c0c48867035a0de2490c50f0a1237843c48dd88ef336e4054834d0ef206b41b994a107c20f741ef8c2529160b1c6da47798e52052c0248db901520d343bc8de10d86143c28a8dd11baa37640ab822f0312071c68f94f300aa522c6da892100fe044c072492181520d343f991e3109a0a9c16383228ef319ec6e885091bb208bc3bc833d1b8224841bf8db518722e262ee85ed0e0524861ef83e107ba309461683b917111de63c48dc129160b846da467b8f661eac12f81570da2141433d8dd90b16537c6da8779067a1e423bcc3df07c20cf46e0877906fe30b233dc6d102ae141411785731b9a0cf42548dc107be0f841ee8b8f18620eac613414b9b06146c28b8de11bb2052c3c4833e82970f7c1ee94ab067d051e3018db901520d346a983df07c20f7433d8d83028e06b461a8c2906e631540a5833d0dfa37041d68c56829736e4054834d009237841a086c30dde08b44818189109a04fc192414781520d346a989210296051c09b83d307c20f8c1ee8bdd186a2af4078827f105924866c18d53026e02a41a683df07c20f8c1ee89211bc21b0c192884d12061bc45ee8abd186a30a4078827f277924861ef83e107ba30d45918c29067a060c6e083ab172119ee6dc80a9069a354c0b28143007e24846e881370cf605d4407922d109a221c19284130d7e12cc2548dd91b9a15cc2828d3104660cfa33dc03f01520d346a981b31a3e010c33d80a900a2019c6e4861d058237742258411055a1fc63f8888a8cf719ec23b8dd49c630aa42ea8324924300fc0a180a9069a1b2c19288530d7222240bb8175082207f40d681b30892347c16dc1311b2505e61ef83e102f2354c16d8de10da60cd43f3c013004248fa33dc1ad0366029468f42db82f252546e886c105b6354c6e2850f0fce484c6c183df07c20cd4009813f004238c4378877107ba19ec49189209c6300fc28789090d7205dc0fe80e69a8f08bc07347e78bda30e46da87e729ce351a3f3c5ed187236d43f38d479b060cdc1708dc08fcf17b4a4a8dd10a1e1b043f389090de21dc46a347e78d821f9a6a3c3df07ba1ddc3ba89219b822456a558dd890e3118432f47e78a2222dc44484f92472158425492311b99121e0d9845125090b6e0bc86031b8905e6302949507be0f8416d8487122a01043f381791ae2353c0a2851110e2360436983351abe004c00d883d10721ae44448175082206b40d98449014a) (ReplayFast.packedGroup 6 0x5cc7588ebb1d3a158c284800310623ae436084f90012001424a9241121920c675d8e9d02e63ac47368e8f0ac628947358509000620c47198d7f067636aa001c4a90cca22cc8fc889d110e1254001890c9aff289473581731d623aec74e85091cda3a3c254803f028a35fa75dc1731d6239b47478a251cd612a42e085bf080a49dc7198e131b5600fc28b81431aff35e44864b4f8bba0b5a0b9ce6d1d1e289473584a9169e1ec43d485bf0b6a16dc0fe8ebb1afe08bc1198dab0f1a00fc3ff8e0d121a337474e888b09de20540b94ebb8b7e16dc2da858f144a39ac7368e8f09520bac72c8231079a36ac3ff92e719293ade3d887a90b7e16d42db82330f19289651287a90f6e3aa4759c7471d653aae2b1877519fd28963088a251d5251cc75592c49d6711a496e4eab8c223a9e02692169d4312ac2094e9b8b8216fc2e184a1093e00842f685069af335e44454e97846216da749c5bf0b86031c33b84a69c631e242dc4b518b7e16da512ca25169e1ec43d485bf0b6e16d47188b51169a139c74e92b90da23a0e1e7878c9c6316fc2da85b70f621ea47188e6b01f63a3c2588d7f0466528c3c640fb8b7e170c250849f002217748f740f781ee03ec3f04e798b8216fc6ff4e75896a104a512c7a90f6e28945b6c7471cf12cf61b38369065a2cbe15a85f4944b3ac42df8b2f167a28942cb85ab16d92cf62e08b3c965f3ac43d887a90b8209641308e931cb20fcc11c833b07422cbc59ec6fd1ce92cbe2df8e83167a2cbc1d68b6c9d2716fc1e78b5f9d062db42d18b5e9d0716542c88b649cf3170473ac5591d5139b62df85c324de48646bf82e31c312d7607e93b2969f2d745a78eb10b8216fc2d0859119c939a637e85b896cf119c6ec4b4f96ba2d9c5a74e4d8f621ea411893210f192d9e5b38e6b1c9a16fc730c1830b6d2d9e13382591cc12d7613385c104b22d745b38e6b1cc350c4962932303a52d9e7308e8f0b822d9c66d4e618b7e170467b85c319e2120466d4e5784ee394e47f85c89c9b1ffc6d54e458082377a71ec1450d824a22718cb6709523a3a711c22f01c92d9e2df85c324de12dc6bf47ff8a36144475c8e0d1d391fde3ff87f696b31f3499388ff91fe1aca5a7c5c30b822d642df8b67169e388c2408d7f1d1e0b8c90c8e189c47170c2e08b590b7e2d9c9378b4f09023a3a70dc451089e399473d8e17888210fc00785db23e1384e2e085bf1c01383636892b89c0708d42db4e0182ae14026ffc40524ed37f611885b89ad735ac97e8d589bb3019c2204d89979e16545e44d6d8ede07e41d14d6580e24d5a583c5a30dce249496a873496030f149574a25960e2c02510c7d90e991d3e3ea874e92134fac31f490382b64aa2471c37d05ad22de02f82aa912302ac25794fa901f0e2494c45f7916e214a212c4e50b1e1092275c7630b0910962c28563095e337220ac677094901e60258047009a00b4008800f080e184420a860f00f2109428984eb24ae0ba476a44eb801e00440168425101e144c2fb8f6d0bba051416f82e71f223efc16b837d071213ac7d0480f801e004401684250a26203c0a285dd05d20b8c1759079212e0b5c16a837d07120bb417d907d20ce1b2c30c8055055620fe4208851064d13ae365883f064d10962128d64884f157c27987d90f7d109621385dd0bee176c21284eb112122e61749004912317741748ffb094612ec7ff8891097623ac9018dcd098a3fe2448c5f718763fe422780571b9a228c44a87290ffa49342af488f8b6a07bc2de45d98b6a16f427dc1ef0b1913ce2af87190aad13ae1fe866509620ba480286c10a164004275889f114222748fc84f31ff21114292866507fa13ec41786191fde0b8c7f882fb05a913ee00584fb0ac222e41758ff489e7185c2278a2111c513ae258866501560ff42ec84950976139c27584431ff2185c227805708622884a4344258bba223a03cc5dd005a0044007842500f2109c279888f9e7e0a8c41991e305be3d0c16a82ed05f63d04340c61900aa0aaa279c5dd0bee176c1fe82e9200a1b043408ff90886111461d84bb0a4a3fec33284b10bb232f451d889f114223a48fc882f09e618dc2b085630dd240043b885b48d031b041fe8617089e289465e84b11ff61294251856109763734448888f11d247e447084f30d0214943748fff0e52155245cc5b5079e16da2ecc0ab0cca35b2213ced705d23aea03cc5dd0bee176c0168011001e051403c86c11212176475e8427117222c440a89030d8248dc378892303fa1dc42de8ef4884f0ff427b84f90a4a158422284a51dde3bc430b80ab0cca12c465e8a3b084e4a222ecc6c1028a0ff414a82e91b1213dc27c85250ac211142528ecb1d9a185c33285630bb23b44474922d0de248dc3b892469b13532c45c49098bee24246c44dcd8c2e113c02b842e9213176c17486c1028a3734481890911621ae427b923702ea14946ec81b3088a113c8414dcd8bb617dc17486c1028a177437787290e5e373445c881502ea06b42af81389bb3035c65e4dcd8d82051427b84f90a4a158422284a50aaa42bc85384b1089e32f26c4c6c1028a362441e8833107220dc45886b911d213dc27c923702ea1bc437785250ac207f40d687710b3e1ca42dd855b1fc536266c486c112161bbc3978f5a9b13051440a817503663d6a6b8c7650f19)) (q (ReplayFast.packedGroup 6 0x12bc2df8cdc80bb052428a85fb007639d444388e91102480c1fd8d0b0b8216fc2b185671b42101493b8d8d05361b0ca36872b0e5a237c334848b11ce230c0ff85290a56112c02e842e83ff17042e18597178d05262e085c30c32185c6c392fd1b35016e02d8da48163165c5e1405b895e17042df85c300b636842b184690162366c6728cd7084632fa058c5c10b86385a02dc5c10b7e4ae428085df0026485a029c7a90f6e02ba005c299015a002c0298e1301623ab43d88e950a161092029c0b11d11002e14c80ad000610b4709800b07ee17f401d84b500b6014c7438e910a121b04209888101b2237c14a8dce81b317042e186190c2e37cc97e8e7280a712d401d80030bfa0fdc70985c10b8602ac27c8d131d4607fc28a84511236014c440888b1106480c8f192050ffa20048fa8495092603642b381491cee4bf46fa861900aa13d4155840d0c8218fc386869303221cb427641498c2e015c25e814889f312d401d85091122490420941ff800617f470985c11d4634fc28a81c70ffe104c73b888323ea11dc2ae814d8e5251f202dce1300b61994743414988621904042872b0e5a382ca25405388a217f402981fe80b7175c14c80ad085a002c25a803b000617f428484131102222c90188b11002016c6888e910d8e34ec228856509f200240038149029a174c34a80d9022e07fe08a94be822f4fd426040d9896a00ec0ff811701b1174e2df85c31b9a205c663456588a2344425a803b0bfa1424209888323ea22048f192030ba617042e1875b0aca1ba46e68e7325fa37cc02a84f50556103432094bf0c7e1c3434981910e5a045408b89008dd33444374481788be39ca374c6950eb612d401d85fd0a12104c44388e90bae1654374872b0e5a239447388d1102e09142e646c7815a016c7488299085a002c00185d70d8d205e45684c08fff17042e18b668d8f12d401d85fd0a12104c44388e90d8d016e14c80ad001612d401d80030bfa1424209805b1bc6222c41d803b0545016e05682990016142425a803b0006016c2fe94cd08251fde079941280b7175c0568299085a002c28484b50076000c2fe8413110e23a402d86c78dde071c2e0872908ee157202dc0ad0532002c28480030ac616fc02d8d2108a2332202dc0ad0532002c28484b50076000c2fe8413110222c444191f50ba6112432080030e5a1cac2eb8d0d00b63482005ce130006397c7378e630bf61b0428585690cca158c1fd8891113e22848fc882f001613e22b4c5c10b86186430b84ef9bde4bf472e405b8cd219ac47388d90892158c25780ab09f2001c2e681ff022e016c06c442d885a3992276c5690ace2402216c0ad0532000c2fe803b085a39d4445883b0546375a25fcd4300ae112c2fe85c309ba044ca5f44858b82170c6fb92fd1cf510b628a8eac885717042e18dfb25fa3a1214cc0ad053110a609d84e085330a6401c8dda85333a2c05583fb1d6a000c2588ea51c263a642fd85c10b7e4c8c0f28e671a8a143c228890719b6337451d8299110102c63d487b71d6502be3a392dc815b000c0589321015a02ba14cc4ef0fc20a6473e80571d4a07946a2429980a217042e192fd088237e423180551a8902be1748dda815b02bc3d882990852383474a803b0bfa12bc0f28d3f08a2103c056888488531424212429985d2371a0f2c5c1038e11dc2ab40ad913a02b207bc2fb057102c670680cb04b209842df8da91b3a08dc6d0856301622f242848d971b4a02cea3a92c5121902c66ce8da91c1a36843d885a5084902be1748dce815b199444882e91ba5029e2df85c324dd016e3fb80828007000c7544005a946096413085bf2642380a001c0031d7639aa001c0051c1a3a742df80030ffe14246d58eb100b639643c48dfc80b70b9c6ef400380b63914001405b8c16377a001c0051c1a3a740018145029e36ac19d8e3280073aa476b8411110210a474080050b82383474e83fd0b7e170c02d8cf314ba33dc07b842b0fc2000c05880b31165000e2df85c119ee000c0c985c319e609f468a8829115e4a7c3cc84c1090a337202dcea91dae104444084291d0200147068e9d00b6029c2b68e6d1d1d029e0018ed504fa00142e081ad0ab2391c7068e9d1a2a029c2b184bf0b8e11dc4688d49035e1fba053c00304fa22c490180051c1a3a741fe8d151d1e3a4c70c829901ee029c27b85d5086202b4363805d245502b600285c10b2a1bf467d40a787fa13b4053405b9d523b540018e4700b636ac0d984771a91016e0028e0d1d3a170c2e08cf109da000c0c98a4d1d523b5c208888108523a0413e83fd1a2a16fc0b280ad00b6015c21681b711be205c33087ef0ada127c74740ad82ca000c2e185c119e2064c5268ed70822220413e80051c1a3a741fe8d150fc2079477a81b7102e1fbc05780ad116722cc7474ef58b861704678800304fa3b5c68a94bf01da4a7c3e687d119ea0c546504ef180be1874217442988be3b52053c5bf0b8610ac21487e111be029c2468661094e3a3a76ac003035a170476a4ed7800606b42e084491dab155c7544ebb800606b44864eb98b8611a46bfc13709b924362e0890c96db17042df85012572006c2f39278944b137418b84da921b11a42ab48b39d263862418d2d50e6d05ce9888412800b000c0d687a90f6e2db2001ce6d1d1e19945128e6b0952) (q (ReplayFast.packedGroup 6 0x144c731840524ee0d1209fc817007a17fc212816501b202bc2e085bf0b86146c9678ead0a024ae409f80210d7e17b42538e910d921ca42ac8555091e028c6a6448f8bfe0a541fc8057107a20cc90187e111be123c6e64817884a205c6e3851b1bc5205e40b8e0d1ba513be71f81651a7e4b142774817884a14446e3466d8bf234cc0188165258a38dc277d2bd03661ca48dd442581b219b42ef92b90c22109475b943109dd19b6a5480d90b8216fc8e084ef29b21402277c16509de34fc2898d4d0166350a277c165237e03ec2778dd30a26378c0598dd689df015c22783f90bfe13bca2b8d2a89df17fc14a80af035a05a441e8833106a1f848fa86410e524af474480ab1aed10962128eb50a263a62212c5190a1a3a8a206c0311c3d07fe3d485c10f6e4b1444840d981b217042e1840c81b318cc06c805b03fe384c0ba41ff8c6603640058817113a228401985ff052a02bc1fe81ff08561b042128df109de141e46f924289df1984400866d1ce510962e085c325fa109220fc6610cca20046f941ff87fa0364319805b03fe4c8420f41ff81b207fc44e88a100662332242c1372591109631980d900b6002c40b804905be0b9c6f38425026e08b490e441f8b82170c27741ff8c66002c40b805b0b8216fc2e18e1302ea07fc97e841f1cba14241bf8e7c883f18cc005881700b6384c0ba85c30b8207fc97e93210856142c75b8e7c83ff18cc02d8e1302ea37c40ff842b0a1e12146f7845900a507fe319805b1c2605d40058817009216fc0ff8def0a120dfc6fc41ff9be218448f88459090903662e085c3090a036420f81750a261444286842b0a0e4bf46f784590c2207fa283ce5d000a39f220fc5c10b7e383428092b90856006c2f3851b24f2397420f82e9102d036641781450286141c0ba86dd01b120be44e88a1298620ba212c5c10b86109244ec89d1165227e6d1883c8a0f17042df813f028a141c0ba489d88c61caa336c66d119e38223ffc03d107918de28986ee8ad3213414d88df064e198447140d98b82170c06c449782ca02ca243c5cf1b32173c2ea863728d5109672892fd1bd902be30b8619015e12121bfc22f0b6d036671292fd1bd102be30c8617105e173c1bf8e79015e228406c8165258a05d4212890d0ad110960a28511090d05d62e085c31bea4bf473b40d981b20dfc319833b00b5036630c8617015e228431981750016205c212803301b2014a0bac7a90f6e18cc3a380af029317040b292c50ab102be0ba837f1cf2185c3ff8e77092e052444e889f0b9e170431980af0ad2230c41c8889082211242ab48c3913e173c41e8424915f17042ab417586fe39e430b87ff1cee125c0a4889d113e05142e785c30c6606b40ba922d110e02bc2b484110892027426e40af88e21ea43db9475015d227630b86190a22144c2b494750855125e0e3889c86ff0dfc0a48497113f00f42124497884a0dfc0a486190c2e20bc2e786150b82170c41e88390ff6125c97e87ff1a4606cc45744978c32185c41785cf107a20d48fa883710c620e43fd86b9106621341bf889f029217542e08d0f1c4a050c1938325069e230c45081b302e24af42ab81db0e521124322837b011219f43e783ab04ea03bc24b91d49187186430b88b3857637c244fc1490f6e185c3d48633035a4b143ff8e250146109471492dd0e8e3834a3a8e770a2215a21bfc2670f6e0d9c30c86170b9e175430a863302ca384c0058425102e22740d681c7114200cc41e8833107221343fd88af1be2389473b814f064e0dfc4598451113d22ce2e180850112014408982b9061e13821bfc6190c2e18543198165084a06b40e388a1006622bc6f8800b102e1124042808900a2044c15c82fb1c120dfc72888b1845a0392457c5c10b8610fc93c844900a20212450c5c10b8634dc97e8d22913b186430b863302ca109400588170b8222742ab80d9008200cc2b4845928de34da06cc4490b9e20f441c888901b2227e75c856881b3173c2df85c3081e12a493780d8913b18cc3d485c10f6e22463a38558905f17042e18e3b25fa37aa40bc5c10b8635aa3adc0411b3110962e085c308491cb605d82d48e5717042e18dd88dd31ff444a466780660154a2c405b80163544395800300163544333805b0eb6365a333cd85052a199c3968daf0dd2000c0a485ff07f620bc44488171b2e0104254840e902f002c6a8875b9d723692396cd850016354400188170e5a1d6c2ff85bf0b86010415188391112103c254926f1b39205e3ad85ff0bba18444008d971b3a01042548d568eb7016c3ad86111b2d20062df85c3017a129a333c6650cce36747498d8a8eb7112402d92271b2d1cb68e08d968e57029c6ce46e98b8216fc36086c31b4237fc6c646c7845e2d42334c4f90815175e2e18d7e8ba70a049434567838e4af22b2c14f02971b2c0a5400b85d2002c74982e31b6d13e69f5929680b7016c2258d9a89e3114448344b5846216fc71840ad88a24f4a005c2eb05d202b400585bf096913b638688e4896b3a5c6e1442d82761372212c6190c2e10366d992fd1b950a6614187d107da484497b40058b7e00143c485b483ff2d5422040ad85d2361202ec7e109e2237a02dc5c10b861124228844100ce3472005c003015a002c6d48d9d00b636bc6d48d9701960964130823700ba36bc6d48d970a2a) (ReplayFast.packedGroup 6 0x244a109c389068908461088241042534963d787a71a4939c60ed8826841b091c1064e6d968632141b98cc29cd73234621836d168d39a66808cab06de314a705c0b91c15396602380a49ca3018c2a54e4f99be1a1c67148318f9220c2723c687193d3916273814a9c6707e41d24d35a4e60222340c70d244634d231fc6190d0247fc31f4e3187d219ec39b4c598326064462c4e298e1a2c1a712cf3b1e663cba70fc06f0a6e111270cc7c91c2f09f42e64e11801e52ea705c21b01bd382642188930fd9368e0088da29c0b3bcc84f844d214d37f63d387b50dfe194c3a34899913217326fdc38f05ad37ce1418df29bef08cc0724df5a5ee484443f4df38fa24d1c43f4df1a54a020a6f7c75d254d20c641885cc9bdb0abc1b44deb855e4d826f4c70d0e6d379e6f390a1095a426a6f3c4a9096642c26efc0350106373e93989069b874b542e64db783da0e826d9c3070d5536be6d7909b09623d7a6d7c4b709523d8a6d5c0bb01c5368e00c80a49b43010c0714d99898e497a484c909081d36363f8840e9b17050c0a64d8780320b526bfc0c305a935ce18382d29ad707a40b1456587fa1592481ce0d1205356613e929e9aa309e49c546e58bf61b92243c041090d2c1e3e08b068d9317f43644d4984ee513269bc7c327fd34d613c93cc9a5309fc9b6489d84ee2272400c2811001129e2cb84a69a4700ec750413f8bfa04fa3a7c3df0e9d345614681ca9a2703f49dc4d1183ce4dfa687c27f275534361dd937899cb182c67248e3834a238a685c3b526a130d60208c34870b0ecc1c24cfb8792509a67bc27526b5247e1fb891e92370fdc48d487f8fa221fa679c7d7254133c62df91d899cb010420744f18bfa13c266bc5730949331e2c892f6978f1c949fe46218c3e18843df43558e1a0d525b3c021002604d411480e096ab07bc2c44b518bd2178432f4a5d80de1102526c25b04a608da51dc62708852406035826c91c70acc1b448cf850e040413648cd8b86041413648c384f606e2459c52b262a4fda450c29d080218bc074489d8b2e1722448c891096612a48af4891a2ae12b48a8482f8b4a415240bc677018e16cc25248158d4217d2400c0f1282a4c9a336c0f30d22130a2ebc6d30e05159e062857b094913be05d82d689d316fc9f944bf8eca0ca41e283a104b60d8a257c28907e5129e0ee848e892f09dc106448f84ee083a218c7c928790536361832482971f2413e93d1289504fe22593168167096413085bf0c6605340598e0d027e35dc74a800b02ca001411b8ea50406052c7448e9305c638420a5c563095e2efa09fd4a3016703642108633029a04fc00580b302960aec23e414b8bae35da09fc13f057602ca09fc14b029a0364210863308fa04fc0a684bf01b107960a29480829b05340f2814b9b8e17fc7068e63016603641fc80af0862051414a82e905be0b9c6b38e051c9e02ec17d88cf05a219841be838902963882218c6330016016c6b3813705be0b9c7028e4f06ff08b496441e5892e18443198ea700b505de1c482d0829b05dc1bf814d01b217f43198431001607946aa94e5091d10c606c844b0bfa04fc01f81450822222c40a883b107a370c2188d5483cb18cc0f24177894e053431984ef091e07941bf814d01b2112c2fe813f007e0514208888b102a20ec41e84e902ed07960f2805a89df03642fe8633006a13bc0058e711aa913be01a80d9089617f409f94e11c3d123e06c844b0bfa18cc68c8d21001600dc24744e98b7e07f47188d550406376a253c14d1b7e0ba46b0448f827e3662218c20102ed0dfe0a68e0d1ae618cc005803701b2112c2fe813f0822222c41d80370861053606c844b0bfa38340a6837f027e00fc208888b107610c641e8dd286ff17f42e0863300b6384c6e98041107a1b2499887291a7e071c2ac414d81b2112c2fe85c30c6605341bf805b007e104444587fd107620f46df813709ba11dc70f8d20885302ec20fc2fb05a10dfe22585fd0eb60dfc01a81e51a410dfe22585fd015e104444588830ffa47d43208729257a07940d68d2b1a41053606c8633027e142402d814d0b7e00d40208d211bb6159c1178e68829b14242fe83f9015e05341bf9203083e237c14a829b067636ea20fc44b0bfa02bc27486cb0862015c19d8d291b7634d42b3437f8b7e20cc41e837f1bb505362fe86610cca20046e786c9107a1ca499885671a7502ce06c83f9015e18cc059800b00b635646d98e13052a17fc6fa814d091e0cec6f486cb094e37bc214883d1066107c46f44a78c6602cc6fb805b001635647098df5029a51fc247cdfb0a163adc6fc414d8c6602cc02d800b1ab205346fd8e131bea1ec43d485bf014e3adc6f98df90f163aaa0a6cdb30bfe03640a68def089610a46cc414d8c6651fc6fb40b3827e03640598def089610a42fe8411110647d42478df7250a06b40a692bc816705946fb80b31bee1ea42e087b70c6611a43a38554891f17042df8145028637d46ff8de8885301046d94425a9463ada09fc13f102e109406c8429091e19b4732448f9c1a00f42ff851109de3a52214c13f1c1a205c2ff80d90b8210a42888e950d921ca42474429902e00f42ff84251cca20f42148729094d10a641a91f50bfe02bc2e186410c7a11243568428894f1704247c5590146155209fc42502ca17042df813f1cde))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc26d43e785061f4497392f711ba21f41f383ed06e60ed457d5505990a1a2464649efa59a1a9435087af0f4e1e3469286f918ba17d44f7943d87524b9aa00c3170f5e1e9ca82878b0e021be4a1e855f082e0b0c712829d102a5002a82c3172a0a136aa84c2c716b9541618b830d062654143479503185654341e29508aa1b30ac3508d2518ba542e34795032a13515c3e4938b2a0f3a8c31d88fe98570f3c6928c2b0abe132c20b8e24aa0b163c18b9505259a30aaa82c58f2a0a105c9668d24aa0b157c2658e24aa0732743448cb6aa03515c1f387cb23a953f6827850f207153ee3e783ec963f0dbc1b98b1ea9e7156485585b6a9d705540c454e9858e0bcaa72c44d1f9d536614e82c298bb0f1462e94d905422052a70c34d070153661e2833118b9425e64d8bab29b2425c632538b99362eaca6c8c6501ae4e2a417c16d105d51764c5881517492ca657c8b37165209dc06b945ca9b3326c2d48baaa7bf09c49ef534590f61f449a254d58fa253169a39148a9871e9c3da94bf8dfa1d1aa5ec6192761491e37e8748967b4b3c59e4b2fa59e06a473a9247165d317696f9315255d2e4e16e90bc87cf515c1f38b9327722e74a0d4b93960a0ed4a0d43e787ce0fb43e783b517a92c165c9836d160930ae3d787a7287a1e32599cb3306da30aa5b9cb7306da3172909c1d7242552ee3e48dc3086152d62268fc4a957096c13180c923b552a614094a8a86f1b9c2d1932aa51b4a3425c9436a953034c2d49338a94f017c15654a185061732a2ec5a9091d4c4e3de87bb28ba4c4c15c411b82361722a48c1610a09520678c844d226101ae035854aa7670674a2e4e3183064ad255fc32927660e8255cc70d06de38c2549c04301492a1e5498a8706e60dc455c4a9395aa2a4c1b68abea8ff094c1b450ab8f5e1ed4855547d88964e3257bcaf906de2bda247c1db091d2c6e594836f163551ce7ff80391e9d226689a9147089644aa229c89908a551c6020803d206d51be2cb8c98a8db055c0c44e318f9638c2a35c10100e52c96592836f167d316e62d9490a8bb01b49e850df80ae015486f5459991a33441b98b46a8af0a0c13b827d15f1511e4719446a8a7460c79c944d889a464aa20c5970b4a3322a1ec60d254d509e13e8b3ea7eb176c9fa5413803a006400782b323ba01caa00c07114754ffe30c90dea7fb1f2c3e78cd0a7eb177435553f38be64aa29f5c6031bbd4c5e2f49316a7a31ef43d787bb0f4e4f428dcd18b2372112c8cc53e3817202dc136524f8f7a1eec6db91e5249d01ae0358442a7b319c416a53d3818609b29e8d2b7057137d62d28df4a79b144448d4913a3b6244c01553c9850a060c96182390132023c0f481eb00560a8419f53bda80217229dcc32916024ece12d8366a7173efc755537f801e0064073537988a23b3a9b6c04901ce4d6e0108188a6af169c2e4420d82da16bc3e1820c9a6f1d641d88d36a6a30064221533b8b4a3ea26f7cdef11394cde2cb81dd2465425e84b85c89a9316ac99b8d489b6f19c4169490f80c606aa42dc3c3066236da42bc16d104d206e1aa885b10ae236440d890f124a06e428c8734a527108c99d85cc892f16940b6827900fa171c94988d3048e125a99dd40126f5244e0be81ca8cf709d41dc89130cf64a7a998c5e70bda1aaa73fc1910e1a39fa98fc33127c54aee0f692ba9aff0e7c6bf83a0a62b07d416a436ba62a0daa98ec45f0a954c5e2f786aaa5771ebc1e19429257608d298ac25b07494c460f683c306520e82967c29d05420d9295dc6710e59083613885c911aa234c40c8821041a06e2741c7af0f4e3a0a953c61f0cbd20563528814a5430cc41d0529f8f821b9c39a52938b4a05b42e3931d036d4a1e00b802501cd49e681b903f089a3b82933c2af24cd37a631d8de8a4ef0abc73a527380920622933c32d06c9495e3d387b50dee1d1a92ac4050802150a928c2a1080a1b742fa524d843a039a923c32d06cd37a61b78de8a4830cb49b7523784fa05b498f92d2a463064c0a5943d0a26514a854d0a9089a428a916d45d1e9d48ae00782b8a42f1f0c90b522583de08da911c6e70ef54886088826ca43b09dc54c52178b4e1712253c277094d123e24785c6894f171c46980d71042129a909c4e50b1947fe1e3878ca3f312e47e24ed58a923b542a151e5817e0b528ecd2a90b19473613e85a10a363ea2863cd112792344a855c58d04b6152a84dc27d03223ea284bc8d301ae208475548a983b6125e410849690d703f40cb88a8905721ac415507d8eb20e0a454c4230e2622a2833c16d0421400e2d993589cff39fc39a4ffb87120b4a7fcc7c90b993fbe010801b02213efe93385c69f534c7c2e34fa1865249227a0c1970a5533e60c98cf8891f499c2474f3380ae5214374c6e901053be61de833506893bd63e185a30b9122a645484c29daf1664240917498b70dcc1b68c5a9dab068c2824ebb86522c0275bc0d70b523aaa759c19106a93ac604187e589221f92755c2771d530ebc99d4e978f923a5a753c70b0a593a5e13e8e969d471f342e64ea1832206e274ec7cd0b8939c61d78e709d2f5354a224e25a5263892748c451089e4262747c617276137c602b8df127193a1638683710e6d3a068e68fa509523ea273bc1bb24421cd273ac1a906d1046e8ef811a916f187445b4e738772) (ReplayFast.packedGroup 6 0x1cd2753c1931d4d194613c940c8c931924328553f8fae52faa9ec7cd278954ee24d84d0aa730b043a546518ca203a2a9bc7d30f1554d63e393c511aa235c48888fb0e661e7c359553386e64522044c0230949021e06582c8800302240008086aa630f0ca14552f8096183c8f8552d8c561efaa95c6210cbd5206a409138aa530a741845527a5320c223d0c27f23a90bde1ed86970f420bdaa92d34d023d548e0f683c3047148be01e883d245e05c2a90c2c1039545fe286917ea8470a742f585e32845547e2f3865ea36346c48c6535da6ba048aa8ec6d30669546e02691f2aa330f2425755078f8e541aa62c2bb0395193e14194c48c8f193c32380e8915b2d749db88ad1091545e059800283cb182c28881e49caf1f3472b55158a2e14447ee461f8c3e53b2a0cc7cd0f8632e2121c591048536ce3388db297f31d945fc52678e3e499a93bc71b24ed3ace1b88eb2a63f1dbc98f537b8d2e4dea6b9c6711ae5490638f924090b71da442d50038ec6400a73ac7251ce936663378d9887fb0f1ca0c405d87fa0172a89cfb11f4e112c7d24e5180ce3942729ce531d4528ee2658a3a99cf0ba483440b18162339a836d51305d20b8c83655139f0e0b7c7af506b94de29cc2738a649f0b3e1417582e105ce3d627c2d06b1eba0b7c7c2506b85d241aaa88c0671475355e30580411aad543e64a83b5177946c68d8851120bd54364fe83ab133d542e19492de9b6718a46d955058bfe113c02b87e8a67709dc0b6933aa0d70b8c175906aa6cb54149b24f8b9f1641cc1718f66aa0b0b8c1748ee6aa07189c26586aa9f5309f47d454f38dfa157aa66c51508253b2e765844b1da54a2614783cb2555017e02f9288a92342e4800851321894b868ed92e0a04f406c813850f203d4a160a28511250951761a494eb06815106287927ea84f00d493f5143a84e146c2889142a84f44c42899128a7eb1b0c37853f38d821bc29dec1f916014e2e2af8555033e152a62ec3ab18b94d9676082df1d792c861b78b209f170b7c7c5534380aa4d0a9a2c6050bf242fa183c30727b14d0e30287e8a62f3ffc0d990868fd300cc3f4883ca57740dc0d9912aa12f476c0e94d35920e00d469a4e83807e146c93f4e7f8d821baa692c6dd2921341e302883c98570cfc3c4834483ab180c0ea4b6b806a53342784a299e020b7c77449ef8e02184a3ddc9ef17420ebc62f43e782761e9c3d783e7079e1e442c78e830dfa0c3414392bb24b20c5c3da8d070f762dac98b925509aa30ac5158a27146a28a412189f09a0f0f3c1438183258e04dc11a4b6b87ce3a0c37e8317061a1eec2af84d5262d0f9e18b83130f5e1e9c34783e70dfa530c3c6878b0c660f142c78d071a4a09dc5b54e538f9a23fa692cba30d122eaa683c7a70f5e1e2c2c792cd0f19328e13b848e96d74e2c3e68e5287cf0c5c18687af0f4e0f9c98b87bb0516027426d8b6b0f221e2c19e81cb03a24ecc63bc47505852dae186831707ce4c5c3dd809d27ea4cc4189858f0b6e328c6838d2504ee2dac63b85c69a4b2eb4a2e8b9516f21f242e282c711a2211c5ae4d078b1e4b9c18b858f28020ed4344950c99471ebc3d383c52a1e1e325cbc59719b927be1da83a9172d0f9e3d787a707ce0a2c04e89ef0f221e2c19e84d516a127be26a89ee98bb076c6134b6ba12e32da55cc275157127be18689ef1b6e0f9c04e828b020a04dc26384cb1946317420287af0b6e2dac2c68cb38aaa204a651c0c903ee16da62ec7af0b6e2d440be818516d6155440981d30b1a4fcc8ed4b6b8f7a47ec2bb90aa96a3072c0e8819f0aa927be35083c5194634949ec802518b90f9e18b830d06261ebc3dd8405080610041ff80250bc200a494393d9027613545a88ca307ce4a342c289ef03f62daa1f3c4d507ce542c50243e78b1e1ed42008b5107fe100c20283e729e63892651c7af0f4e0f146b685b70f211eee09587ba93df32745d18c61075e27ba619c37118652fe61e283a296d71ebc3da855f082e38941f3858f0b164a34594d44117611eee09d87ba960b0dc473f4af795ee2c123ddc31706261eec1d383cf16d60f3c1e283a716512dae3da945726892ca6a8189ef965254143448c95174631840ed88568f7727bc18b830d06261ebc3d3878d0f22163c3dd828724b24aec26a8b6b2a062fe43e385c518ef2344423868917e6324ca848c6097f32fe464d8ca31966509c3e493bd1a252dae5b582831a0e4b9c1d4868918ed341e6838c812686307a5b5cb6b25ce0a641b9868907522caa5b5d2f7053223441b9886916622c549b28b6aa5774aec19d94188f771ebc3d3878d1a4a1e4418b830d062616dca8787bb2a0654143448c9517462cdc630816d1ce15416a1390978f92425a98dcfbd05d242523ddc7bb026e0c3418b87af0f4e1e3469287910b6e543c6db858f2a0a1a24a8683b51f760b8c87e47bb86260c3418b87af0f4e1e3469287910b6e543c2c789ef0ab2544409e845f0f764c6c58f8298a6371a24a8247bb8f7a1eec0d4931b18ad54465ce92e6aa1f1be43de87af0f761e9c3da8d6d27720a7c9ec8671102a006435593d10c420b0aa86d43d17315416a0092e6aa030ebc630450182b61402a00c3b507522e6a57bc37315ed27be18b830d06261ebc3d387b52802541414189ef0b1e1e441d383cf268b4d14a8049efaa0a)) (q (ReplayFast.packedGroup 6 0x3cdc28b8f2c9daf10241ff840308463b5c53653fb83de4feaaf4c7af09a1579eaf195e587fe100c9468a3ca7074f549c18b5cabc704dcaf0c025002e038aaecc401080603c407995d8abbf164c51e4a5b880210140c8819314b54836087920cabbb0a140c182389a8b0ca46a24d238c0e348aaedd54b265d296e4ef8c5714b55766527920d1379575e18782d483d307a40bf82388db31b6427f55d585120f2411c421384260d22ae9c285285548961429224aba30eb4a1b43838eb20e0aae7c7410fbd57360cf8551039d572e3df857d2b31572637f874aab8f18ac3928db0ab8b076c2d483af01ae4ce2229c7cd0c76114a5e4c5930b5216845e455c38c561c646d844938976124aa88c69d2a2150fe0c88371287d48869f192208dbf1e8c36f55c18dfe184aadfd09f216e14447ff55bd8f6a1e9c3a646fb8c0a180c2fc90a28deb1bd437d85f4ab7742fc39790c0a64b1f6c99255b98fae35c27edcfdb0a1e3f9aadbc2d505a256d633a83a0ab6718ac38c8446a6174c2c37855b18bae0cfaad7c03f081d56b630385fd229956ae3618326ab5317f430c8908a7cf4304848833d1ffd2cee9f38b3a8eb7182c3ad55a7a3e601e420b4ff9833e1c642a8854689f30a047fc44f188a213e427855a1851a2112280c15b0ae61404a5b85330bda5682ad2c62f24920ae2ad1c73b0aa956862b3826cab3f19cc2bc84a4ab3b1314aad559b818e19dc16a5599aab21412acbc0c109921282acac5dd1a4d564e2f385df0cbd56362bd82190b6d535e61d84c523e2003c00894d70885562e9018dccaa531b44a5bc5730a09527e2a98660a6bb1c6c9b0527584fe0ed4068935c9c1f1f6c93a4dd5817a48fa6bac60f293d351e6ea8d471c1e522c1748d749a8f0b7c6ea48c9809202f46a3471d8b821c72455c6d7066915c606b8c26848b12043ae81e71a2215c4464824511561302a34c1db07014c0e360814526050e2e1c5833482af316c5b74123808a055a08ec11d048a048a9f9c3d9032220a29edc25b0741167e3e281dd0b3e309a2b8c5c927b615c29aac45f09a14a863b492a0a5071d9494148f9848a4d5447c53e7862a2d843448b4ca7a70b4405f93d2a70b1bf43a553258e361d32951c69311ff1f3447f953ca4871f349e1510b84e64e12813d143204d3ad66928c56941311c49f44971941a2824015496f92e225bc0154ea59fba442c16e90b89d330aec73a4e9384f64f9a745c14f254539f632586530be930b66168d529ccf1eb42a54e5585d63d6a63cc3b7075231e2717cd2528d20d0270ac6890d16340a6fcc6890d1634226edd58b22dd37162f285dd0cbd36a614f95289af719645104d458e360d9a435c32b06c51cae9e782348cc3028c0e840cf819e0aaa16dcdc505b60ba46e245698f92552a283c69710d5107e5de85ab19c50fee05e9260864b18641a6864111d6478c42682ad000e0c9214ac2951bb5017e14b805e852b107c74583fb052a399c22dc4a91aad107e749841e87f70a54733844907f635143958e7d08960b0400143fb889217042e18451089a000c9eb8e7c852b0fec14a8611264a3a9214ac295083f0b7c70a4295852a0fee1748d7a852b3ad46d48e991caa3a4c74583fb2b1a182405d93f3052a38bc283884d0ad20c9c30a845b06fa107c6fc4507807a18249214295817600f47498e8b07f65634304829507120b5c16886610bca0bec6fc850708b717042e180af0c3a000c73e845b087d4fce75a8da9007a3a4c74586091cce146c25494b69a47143c691930927e536a672a8da905d235ecac8c0bb045a563e09b936a9cab0b9c72a4e99828a050c74c558d8d861b0474cce2f1cf23a62ac5d1970a1e463a995c5ab04ee4caa908d53d242253ea416c0f1105956261e092aeab0f1c642a1558587c61a9c3df533984ee4ce29ebc623087d07de0fb93d6aacb010cab241cd833e0a140e6558388b255f22c5c7670bea12642c5467b86de19eaabfc1f926ea140cabf558183f255fe3b783a0a4eb0a341f945f38e32153493a45e38bc617cc381557d8c22105aabdc60d0e0555e610c8188a7af07cc015468186e21a021f4d3d707d1022604485f4aaef098c2a5557584ba1632ab9c7630b194dd60fc9374aae30f2c1f947678ece1dac2fa556f802a009c0c4535b80224d6aab6c31701c937962338de4aad7006c0c4445d88ba47caab4c045038e0292ab3c0bd01c5559605e802a82af055c015556383be1f82951c6cb0649022e04592a2892b199424a5561805e020a056c61900aa220405691e3281d395e34885a51cad557e75193e10a5955761f0871b0f7d10560638414aab701c4aad51c5879e1e4a883c7190e8d440e00a802301c542a68e282b89e0b440c883844f1e093bbe7e28fcd08963f92748ceef1d2242a2aadc62f08853bbe77b8eed08963bbaa05c3912815556636c86d50f7d4276285909caaaf143c85c491d923a0e1aaaac6cf0d9a1efaaa9c27307760344107555184fe553e1db91d4aa9b05fc0c3810a870721d41c1532f84fe0ea48ea4e4381fa4cba720ce431c8209b2327c7d10c9d552e43d88d92789552638b87150be9551e1f6824b10ee206432852f38fa61bf497955458fb654629a6c27f2699550e2c78298aa83195c510534da69a0482a25c71b1bd550360c9870b0f960fb443b881911822444461944b0a26) (q (ReplayFast.packedGroup 6 0x1eb4336d38b14090c46523851f09ae295c53385a10632130497b88d1114a344c18845cb8a3e291c53389c90b6e29d42e584d714ae591426c8a348b9726844e48a7503ba255c336827714ce291c2d08a7b2c0a172c49488dd02da21f44bf8cf31a1613024e4c9a1148e100c202937513fe2724b0295c4939327fc4ab89a104ee147c5338a470b42123c18c8a1a92af268406b8a468cdb268413b851f14ce291c2d08403080a2a0c3e18ef52c8e234426b88c514ae49c453a93752b8a27fa320cfc71fba143c7f5451f92ae291c53385a10502171c46b880901aa4eac4e495f127aa295a278c403080a1634447858480bb0a0c2c894fb27aa03cc336940316b2048430b848b091a17e4017844f00ae19048dd84f111d606cc02e851eac8f291c53d8685150559161ff84030b321204204917486230c444e449d993b201f449e5643933e490c4c244a7876a129ab20c4010806589244ec7c9113958fe1eb83db135958f607980f1132a57c44c2563b938a279452a8507146558e613882791269251620084050e162512921c281248558de3e1954b2aa14d1e14187c3268e0faab1ac403080a2394a328757135a4dd44e052938d2e4a4ab18c7dd2a3158461528e42ab57100c2029610a5d30ecc9744a51880210144ee8c5714a139ce3868eb32b561cd24a2c70d128921d643a89612c620dcc39a4875877239cc43a837312ed58ce20084051352315c4df563188021014385870d2c0558be5368c5713c558b62ca85a7148158ae32c82c2ac531004201962789b6138cb12c10509a1588e3e2934cac3f1f3c3594a1981e603c450c561d896e3f42b0ac0d310014bd63498a54a4e3120493848758eae1f143bd438590ea0e12613c0d1184d3f6e13087be9e5b0ba4848456387fe10142b18f2d0a1a145c8bd4fad9fb63f1268dc2e91f59158e1ff8403080a40dc823904d20aa158c28492f490ab181c3618e8b10aa242c68d56138e360d92af9c34d2be63a2ab03d1e3141957ce42791ed141957860f6839ca353456c22591669bb70ffc20084051bb6112c8d4850f236d4bd653084eb27f658045354dcf87fe100c6e79186a2e74bd48b984b11f8953063e19336a94f009400b94c0a5eb12a497a53db836640da9c1c7c31a914bd625b8fd2a4ab20cc683524b9016343a923c32906ca0d8c3d693da9af71c6c6bd50c78a1e1d6a6e7cfe70956468250fc6930d2228664db95f11471285e382870b24aa28fa50acdcf0109284e3d687a30e91283e3e99246941b1874a534a05804a17bcaf18f8b2bf60b524f6c3ff080a275e97a918720b214448d549b1830607424c6c7ad0f19231e13f88c7024203acaf5496b81aa0472463c8cb118d25164f48c5714e1231e93489b8915b163c2d585952c0d229e1ec83db13511e5e18a84c08a470c4c260c797131a1304afd89b1004a17bc1ff80170806101416a8523142e4dd44f68a13141a039c163840901ae3e1a291d5fb1362148c5078797131a09dc014801f004a005c2cb85c711a22294b0f4523914e148a3cbc5230f2e283c453c4d714321a245064797ac3a287cafd87970a4e27b23cbd5fb1362100cb0e8a1f2006285c014801f004a005c4b88593218d149e01285ef09870b549e344c18a4600a400f8025002e281426a89710a46587450f95fb13620f6c2028a0f0d2e03f43cb8a1719e213acab9898d0b1e284c0eb825104ee171c46a88d111a622ec45287ef1042130c26088a7142a064c293819712d6275c04f884502ca082c255851e914f10042028c572bf258523cbca0f2c3a287cafd89b10b26120468990c7114e22944f688c711a21e5c4c693c7058a22b23cbd24b0f2e2272291d5fb063600a400f8025002e25c4b0e8a1f128a5784b099383141e57ac269825d04aa098c50295730a46284aab9c403080a55ca291d61d143e163c14085c711aa22ec20485230802101450b85b72c4608d4af981650f5a147c2a584e71429588e2db961d079e287aaf9d61d143e380e3ea878c8a47163c20184050dc21df43c485230b1a05947015383928a0a04afd89b10806101406a93ab2706200c16388a513da344caf95613abc2584ab10c281023d587e6898970ac3b1a2c506561b8cb21d1ab0cc281282b50542e45617830608d2b0ac9d7032225aaafdc30d2bf5584e1ff8403251a2832b08c97726ea25a2515c403080a27c49ba8a2aac1f28fc9f98c5713b5583612883f2ac171f242e25609929e16942c89607926a4fec4a956058f921f3453d5603930e315c4cd44eb8806101427556018b56168c4cc4edd93323b744c755ff8a9a1c6492a55fd86520d02afdc30f2be2137aafcc401080a067c2a78544abef0a0409095f59012235ca9e55f18d5257c2af9d375142d57c62008403021e13428a5c3ff080a44b489f850f229557be12d8253047146b61ff84052bd9416e8d6851120b557ae20084030d3a1342771cee3089217c42f083ff080a1c0caf5855f2bdb469c8c1850f236957ae2f885e10e0610042028c5700520a140c1823903da0cd41a1520b948227cc5068edf2842252c18889b6a1ff482c87f82df2125482e173920aabb74594170910c9e5b0ffc20291a72306144482a4ee3a7f616842c88a409dbf1f44aed4edd92c2112400f83ff002e24d4052807d1dbe3b7479885111dc53b7628685091db93b7e1ff84051dbe) (ReplayFast.packedGroup 6 0x213a472c11b13f623943458a7891cb07b41e395dc917b046c4fd85278b6e149c2da475d89021d74427c3110f92171446b88090a8a254a3aec401080a315c08d89fb0ad6213c3a885b50eb9213e2b585b70ebb13640f3811b07fe1004515855508123b5c8b7454581aa4f52121c56b023615141218973090256aa121c3110ad615143e485c511aa24440f3875d048612047228a5084870c442b581e7080210144f18c5714da090cafd84c113820c6450f89528a8b57ac13184d3080210142af8545148d1d7618883710e1a15ac35681e702360ffc20084050f92171484d88d502d221644888a051ce63a1439a855f109e17ec289851b089247d49c6916c8ad7079c08d83110802100c202868913fa4dd453985992c0a22f48358c5713ca0f6438685c511a223743ae856b0ada12044728a550d1e58a4b2084d12bf22554075897d05024fca3aec31103ce1a24b0284050806046c4fe9375117a41ac53985990b8a235448889450802315c4f2875d07fe45d42da8cfb09820dbc89348bd8d12101445e8a6f2c0a1d740f38403023627f49ba8a730b320c441ff85c511aa24444a2917d22e216d4240851f14a92516200840518ae27943868409146657e44be819106e2473439a48bd8d1258143ae81e7080a100c08d89fd26ea29cc2cc83110e1622f42e2814b11aa25f446088bb050a14ac28e8521031610240b281cf256a11dc51948bd8e161014201937514e61b9c53f8765078e4c444f28957117a234497b8925098209bc955475d8d121014201811b13fa4dd4539899f03ba079c2cc8311004a0ffc00b87c925a616dc46888a52bf627146898a55128a03844aa875d01a63f1c2888928928b079c34484050806046c4fe937514e616641ff840109aa590451987b508124e2c8c1491d826e529a3aec3ff080610148cd917d09563f723a8c765262119b6200840513f2315c4e945718f5a1e3a0f3c3110ae229943e381e714d6046c4fb866d0ea257ec4de4751abce163c2e288d1114a1014201937514c2344c28f8a4e8cdb1014201811b13ee4dd42db92872bc915c6188866d0f96079c53584050806046c4fb937514c200942f785711332575c9e3457183ba16741da85708cdb0c44afd84c1137a0c6450f894e8a4f57ec29341e7823627dc3b8840508064dd42da95e68237046c34581e6870f3f648bc84b11f9509168d685bd1b9e08bc4f642418952462a08dc11b048a0c440f389990dce58043e08759070e0ec4a1b877b048224721c3c2452bf60b1c4c2411b870e4fec0f385f10bc2046c381837d062200942f78a3d148227fc37395fb05b226dc1639110870f100c202811b0b6a13ec3d1831103ce28f41c395190981172e4d092f513710e1e3ac82832ba1090e14187c906e648c20f3c1e7074e046c12289a50b960c444a28a6b07ae1f241c38a790b22090c538960b11a22394347875114b2590452585b50cda3b8c2698a36870f0c443e4811b048a26942e5894507ae4fec1c3858f0eb9079e08d8245134a172c188894507ae079c9fd858f0f920e1c3aeca590b8a234447287518d2e57ec4e84387823609144d28a4b0622100c20284fb0f5e57c4b2089d1143e257a0f3c11b14f2079c12289a50b960c4453585912c16234443483872bf60b1c4e845cb880610143a8875d09f629e22d8c3ab23a909162d883b306221f043ac81db04ee352406582448b63046c0fe85cb0b620f5c1888025002e25145258a790eba1f2444e8def11a21a3c4628d1114b2590452b45b194b616c42d68a6a94b7292c2d78a3c8b97046c27887510b95295e0708245823607f42de831107fe100c12245cb823607f42de831107fe100c9438245abca4a3413b8a4b076650da08dc5cb02360914275858f062613041d592e68b97046c122840519e20c5c4c98689133d046e12284eb0b1e55cc0eb840519e20f5c188811b126a1f2414085c911ba21f4b1e8a570b96258252bc401080a35649f996028fcb1f9404245cb8f9233cc99784c08237009412280172ae6075c1eb83110052007c08d8a5712961f2413b92d31432237452d896f19e6172a52dc401080a3564b074a57862257143e587972c09046e12284eb0b1e55cc12e825b03ae0f5c1888a3d129e57643e482772952034c919811b075624a452d80750982059468a8974948f156c50246818f8e18ec3404a3587fe100c2029175233614448244a1b8a721c9a122c311048a286c5308a410b4228d44a98a1f2bf6270251ac319287a130250dc24514361e5a50fc28109f203549ee4a1ba87a27fe2c895de939333cc2af495789ce3d02276c6910d262534af88938848b58141eb831108021014122866d147a291450f8a411296090c2c8875d264e13b451f466d8622100420289570cda57c43448a6514e627144aa824303ce03c41408a6f09f2315c46e89e509c64fccafc897c92af12ec26f45cba5da1302122c5cb0cda255cafd824513431a4434b89c4848b5814122868914e525fe20084050e161c34b174957ac0a0f5c1888401080a28f45228a1f1482090c2c8875d147e3a74276cc5711a213b44ed42458b260912336d60507ae0c445278a5514a6090c2c8875d14a2171438688d911ce1a4cafd89b88b97100420284d52c821ed43364311948e0c443448a7a8a3f57c429343118a3e136420085cb080a0c4453a840309f6)))) (q (q (ReplayFast.packedGroup 6 0x28f42db816d0b4a20bc82790390ab2143c62b8b0513b50b9602f829b89820f043eb95fb0eca00942f783f304a20b541d142438b2216944ce41e1806a2852081c10303ce046c1888029003e009400b8403080a27cc172896f26ea27fcafc8a3f03c2090c4a58281124a235414d89930b6e03840688fdc8487040c00f801703ce00a4012896f2bf228fc17289ff0622090c14d88d52c150a6e0f3811b13e607b402f83110e160b9451e88c112ae3aec4ed42438206007c00b81e7005200944b7809f02260c44afc8a3f0e16078417289ff0f921014201811b13e64dd422483ff0802264c2db889d232245f479b88d500ae249c48886070bfa1cca081c1e7023600a400f8025002e10042018405020627cc172896f26ea27fc2db829b033e152c3d2805f0eca0f143c8410384860a1c02f81e702360c44014801f004a17bc00b89f305ca25bc51183df278e07b428f89ff1472582c46a88c105aa040c8fd8555147e078450b84230a51090e17c8243050a017c0f3811b004a005c4f980e3078e07b4b0b42f983ce264c0f3811b062200941ff8017080610144f98a3d05ca252c07093750b361f240ee85b701a23f1ca8a8928853710142aa81e1234d0916af884e08487157c50242418052005c0c48edc83c3079c51e91c905c902d6201840512a64dd44a0405fabf60c443e482410632168cb0588d512220e1c2f885e10e06234c47b805f048a078439980b506e60f5446e887d11a2211c46c8243023600942f78403080a0be415283f526ea0ca414d85b903da0f0c16a839c85370ffc2008403080a462c8cc91af234a446c2fe8617097a0a6c2b2866b11cd0fd672189ac85f30c443e487330c660a0c1a5811b05f219b44d68969252627c405182c285f3100c20293750652491c96c83c310e9091605a82410632168c14c40b580be0c4412083190b46582c46988f711aa24441c387c90be2178438180b503c24a7a05ac5f10bc21c0c18887c9070e0c6412085a32c16234c47b805f03c2130418a80b483c310042028c5702360c44382879b0e161dec4fc824506524dbc2ac40b58802101402f8c5706960c4412083190b46582c46a8911070e1f242f885e10e06079c1ff87330c6602d41ba81ad0ab2461c8608ddb1aad02d618887c904820c642d1960b11aa24441c38733048612ec2e5805f06962344452884711b217c42f0870303ce100c202885f10c2478c90281e126ea0fd4b1a88e701fa4edc9bd8757016a283417c43f5880a0f6c74f89c109ce58ca0f0c11b06220fd4497963f13fa239c31c86350eaa1d4c470405f8622090418c85a32c162354488811b00be274c386929f06de130418a868713f9017e18882410632168cb0588d5122223643e48243080610149ba805f07b21c3494f836f2bf613040f088e70eae0c543438a7283c30c544d0405f880a100c9ba89e32bf617c42f08703070e0c443e483190482168cb0588d311ee1d5c3bd824511a2229446a88bb11b22374121801f07ea17a42008405114e0ae44d4869701fa4edc9bd88e7091a122c382870b0e0e1c249c589e12bf2152c4b3818b04fa20a42b681e10a3a14848728603007e017a1c3c311070e0902121c2410622090c1c3c6e70631090e121831983ce292a121c24305cb079c08d8403080a27cc9ba8a4084870c4412085a32c16234c47b88d512221f2412195f10be2178438181e70ac21d5c3bd824505ca134c26a89b7148a490c4a542e58be2178438181e706220ffc200840527161c1451185b50e6618cc8dc424585ce4302121c24102360c44201840514b227d49ba85a32c16294c46a88d111b21d5c4608911118a090c528870b09ce14ac123856e84871f041ec870d0e66239c94f86af06de1e5c52a4241947a079e0f385a10482079c08d83110be217841ff8403080a090c38182450b6a16f49ba8a030dce46748bc8fd90a2208bc82542438482079c08d8243048a0ffc201840505ca45c48bc8513206624747e180d705d645441e283cf13110b96201840505ca467428d9045123a5872172c3ff0806143c288904b123a0e1a122c3ff080610148ba919b0a1e4692121c24103ce009400b8403048628d419e90b122be0b9491f8fd4848709041ff84030f12090c8a883ff08060bacaf18fc2848709042018405048612dcaf18fd08487079c12084030a22090c25b95e31e95090e3c48241080612dc48e8f6305ce3eda120c1e70b4215ac0f3811b0622100c20282410ac24dd43e485c511ae2024122831913ea13c420484ab1456136412144f1880a100c9ba811b19e2262413b957303ae1d8c18887c90b8a234c410840508064dd44c4801f07fe005ca21928701ae3e1c170820e848b0c4408d8405080609049ba87c90b8a235c404856b03ce17c42f084010e0613c450187ad0dce09149c584b109a613644fa8243a7aa2502120c56b0482135c12185b5004a0ffc00b840301c64a32121c56b2bd60974af880250bde090c18cc56b09ae57c408d83111282287c4d6424385aa2fe2120c24302360c644fa8a530a4e0c440f385f10bc20ffc33d870314b21b9c120467b823627d467983c50982129c4ca81ed2bb90c6618887c90b8a235448882430ad6046c240897f13f61d744f188bd11ca267418c87650faa0f143c786e10e6a33cc1b784c086330c444bf856b03ce29e433d84c10632) (ReplayFast.packedGroup 6 0x138c26e830f2bd64a3416a825d2692482c1d3929c848b0f5408986ad05360f941a18449048a0c6a1eac6ad05360a0c9a48307076a0f54186829b0f9e0a0c9a483a700be1f4c1fa829b05060d0c02e805f080a25a44d68ff907ce27e4b20929313e90f5601285ef07aa250426189348537017c26087db06260a6c14684bd09161a1cab8895e897b0a6c26095fb06261e5c4aa8a650502271402f8e0f0fb6123453f8ef511ae20249d580d1091f54644cf448d85020e9c1e08cfb13fa590c06885a5091d122e14d805f09820a34afd87db24861a1cab889d085371e5c02e897d09820c4c49895fb12ca0a6c4b4910b0d0e258467d898085371e5c02e897d05361a1c4c043d5abe20d0c02e805f080a24c44a689551ff2512c7518951127a4f849b94343803e005c1a1848b07aa00a402e802512de1364344897c89170d0c02f831309820a0c183934913e20e9c1db8a3709031f4c1fac6fd1ae10d0e02e834312da251c1fa95fb098226cc18a924314650fd6513894705024d241d38025002e4bbc1d4898f13e2060c14281ed01c608d21a1c05f0686017449883f512fa490cafd896487eb01744ba82810052007c012801709a625bc4b985a101e6171c46b880901aa047a1eac05f0687154c50241e78fb2586a02ec1e70a460c34012805d0bde0b6413d8343070f04dc7c243438a460e9c9a44311a20e155c3a541e78622079c23b8a04863357fc02f431180ba06b402f85f10052005c1888335070e1f4c37e83192a320f2c0c4834286330c4402e831909810e1e18895fb00ba0e1c260831500be09bca8c83d5140626944e88a7f2216257a1ead6390f86173446888690d0e27144fe93a5133d0e1e02e836d04f6274c4f483ad26910c661b6827b060e274a188c05f03ce197422481ad0e5200a401283ff002e1004201834b0e360c4426087db2a320ddc0c480df10ca218c444883711de1bec8df883d1b5e103c84c90a311463bb2188c1e700be197402e827b0622017c17c9349076e280a188c27b060f0ea49a442f98fa652fa0f3d5fb03cd0b96228910883cf100420281e718ae06b42ab8a0484df1f6c3ec831a83cf009402e85ef05b2007c00b81ad014a17c401483ff0bd2100419a82b903ce130413782f91282251c49c82c705ca0c1c1a690cd089a433a183c3ff080243c422690ee85f301740f384c104de017c00f85e9057200a42f88335002e06b40528025060e26ccaa2807d130a037c17c430780ba079c260826f00be007c2f482b9005217c419a80250bde0b6400b81ad014a0c1c03e89f12a8a263c06f82c701a23e041a68f6e860f017c3ed80250bde0b641729519004a005c06f82c713120be60688ebf069a3b0a172ceff069a3bea137c01f004a17bc16c8017035a02944e989d9127a26a4137898701be0b1c0688ec084df33ec4f483150d0e27920f3c36d13b224f44d48103919602d640488d7289d0176201840526ea02d41b681e704de278c081893d00ba26a43e882e513b24f148ef88ca85cb1014201937513c609ec1ea805f13be331c2c888d511a24b9c4608847140a15344f0819309ce1fbc29581d70f3e0bd41628bf9076e27a202ed5f113ba017418789e480bb24f4496805f0e521f3c34893c52806235446888d711ba120445d88a5101221f402e89de820702d41b6826f061a26a4081831713c9040e08189dd04f63a8c46888dd108e21f45ae82e1269d09be05a87d12942017c1949613055e351412d88dd10fa00942f782d5073a090e1d3941a83cf02d41b6805f03ce57c413780f304862772137c0b506da079c137830d127909be05a836d03ce017c121c329055e584a0f3c05f03ce1c6c13793b9048509be075805f004a17bc200840301e203cc4dc8d4506520b92121c1e701d609bc12195eb062e24e407e894c85cb096c26887af26bd09be02f802513a2257c07e8d450652296412d82e52c25090e0f3805f004a09bc12189c51a8a0ca407e825b2c262954172d6410f5e0c1c1d2426f80be1c6c0758401080624e445692e701fa0e9c4a695e9157d090e0f38249080a100c9ba8243138258cc2ca92f711a223142b784e71379090e07e805f0e36101420193752c5a1a149738a39074e59043d78abe83cf26a407880fd127a2774081c4d72c8227941f389db0d0a27a205ac05f2bf613043ed829b0236040c0f383f3051e266412180b504de257c18a868712a909be07889d1062a34344e2424380be1f6c1f982531a8902d6afd84c10536017c3ed811b0206079c4cc88a713be064402f87db07e60a3c202840326ea0df405a824314f24cdc18a87cd14fd090ea6083151a1a29ca05ac95f298202d2120c71b06d1079e1de84c082370efc25741038536017c202840326ea06b4394802907fe005c2008189048616e42b1810302da413c81c90410a1e4acc3a1905b0d924002081c029035a005c0c4829b080a100c9ba84c1077a16e42b1805f0fb60fcc147826f2bf626944c2899d048224d477a854d11aa23444cd88c1108e139c0c9852b0f3e1c4c48c8987054a491a02fc3110206046c02f837305c9017e17c81e71326079c51e811b00be0ff418e810306220c6408d805f0eca079c98889da863309f43e4870d0322206a08dc1e7023627ca17cc1e7023627cc0148103035a005c0fe818904fa0c443e481e707fe1004201840526ea)) (q (ReplayFast.packedGroup 6 0x120e14692aa873b0e74186839d09060c3c26f448f8f8a5542246ca5f132e284453480d10b3d121e13183088907043c3548da8873b26d4241839d135e4b9c2d089ba89070e744d783a9076e26ac20289cc8847197416144098a6a11121cec4090906269c2118963090e271c1b8839d053e122e83f82df21e5121e24189a7073a0a84011829d002a1f6c1898937081212bc4c180df01a23dcc7d1834d1f29120e150829d06ca0d8c3d2825307e6102620483cb1399108e679840913990e761d3839d13560a841a0833f084627341d989832a8a178a211ccfb19e655ba204c687062a270a1cec2a1053e0ef41ce8251073e1e8c1f9405f83f2017a202c2a1053e0f1496f43238d460c220efc7ad0f4a0ef4b0683a0836b0594a24414d855a175419141178d86113430e8607006a0fdc02a8297069a2834421884123da224c3fd888910a223847788d2b0106103c0a683230d2a120c07981b5035e077c08b44038a5e3592200c3a1073a0ffe33a872c87eb1cec3a087be87ab08bc05e936a8687571c9b043198a2e144489f4307878e08e2177c7170c61017e150829f0ede0e9202ec58d0b0e1d8c2de4029802e098c084810d03a6048c0e7401f803e3c6c2279158803f11342258f26802f281402f801f0aa600a402f801f06320d0c26082ef002e01741838951129e1f34aa28193246e24d2183c05f003e0c641a184c12bf6005c02e87cd248626fc4de9545032648dc4c2401fabf60bbc00b8307003e251c92189b2860f0d0c26082ef002e00a4183868719e6257a183c4c12bf6005c9218cf30d0e2742014c3430051007e02f834309821f6c177801700ba1f3413e8ea311ae202447d801f09da1a1c359895f0c660f2c37e898d2a7d0bbe1898306853723b484340298982005cafd896524860c4c49840258f9a515200fc28100fa4fe49cc4017802e0fd417740178052005c53284091489005e00f831700ba00941ff80170806038c740894a803f0a6c00f802907aa017401283ff002e100c08980e31d02286418a962309810a6e014805f07ea0a6c37e8a3714d6102452542ef891628ca14dc29b091629fa14dc40100be007c17783f50536100c3e994c3220e122c537963b09a2590412a957106350c1e1a184c085df00a400f805f00ba1ca4202830722820bbcad6914d084639fa177c05f0dfa0bba211c05d121620ec6cf908a860f0c1c01483f508960c3c51943078052007c02f805d0e5210042029137226617f417786fd22721b04375890523ea18f4200805d080a44cc287848721050bbe1878a7e805357ec01285ef05aa0ffcaf1906c803f017c32c8a6507fe017c02e8405005244a42009125140a1d0c898829b0cb227941ec83f51466007c01285ef0bd2100c81391430a160c1c7fc818314de41ac4cf819708464dd413b8a5513fa171caf881db11a2271415c82d90fde434417790f4860f129c4be402987ea017c32c8a33140a1d0c02e802907fe005c202848d091e409c8e5914b060e071c9c7430780ba0ffc20094810a1e0c1a253c29b13ca017484d448f80be1964532448d80be1964532805f0cb2281439e874300ba0ffc20084052286472c2468ff90a9625f40c58fa8891b1014201829b005217c419a9375063a279402e8a6f20d61c4c0cb88b287eb017c32e83f500ba017c39483ff0802421c89591350d92451a1fac05f0aa60c641fa848b86861e5a1fac29b00ba100c4f28a6f14ca25f40cb83f509821f4414c92370b4616444cf8a7f200629ca1fac97d14ca017c02e8029004a005c189954512aa037c4cf818902da03447a2434380ba193a14dc34305360c5c1fa805d0532163cb0443f580ba09fca6a429b86860a6c4be827b00ba53521eac05d080211342289136868757ec02f84c10fb60a6c38d805d06260f541a1836704a60c541f9897d12aa0e9c532848d14fe083424743d5853610042028c5700ba017c32c865d12fa29bc4e289551466064c13c80f10ca201f49c843438982017c18995fb004a17bc16a871b002e017c3ed8747004a546419c80df1f090a6e02f92f926ba06741a1829b1af6017c38d81e70aa64be49ae82bb062e0cec42282552bd613721a1c05f09820afe707828d066e531214dc29b057e028c51942bf8536017c9ae8401080a315c02e83ff06860f5415f889887ab017402f83ff080210140e38a6520d6409c89991290e86112c8a0434380be100c202937513fa4d2c1d383ad075629fc979899e8537067402e8a651c620a6c6fa899e860f01741ff8401080a44cc894844d1e250a6e0ce805f1a8a38c4a8640b58e26255a02ec29b016a01741db934b0535017614d805d080610144c08283060e4d2450183a7076a4dd44d281ed0b6a5772122c2d51f1502d605a824505360d0c02e805f080a0f544be89551ff20c3414187d114de27149a49293076a0ea452a899f0a3e27f21eac0b5062e0a6c02e8025002e24c4071828326920e9c1da83a9126a25040f682852c2d02d6089834308920f54271807505360c3c05a88c687ab0a6c13f8113048a0d0c22485ef07aa29149a48edf074e13744f995eb0eca505a1eac3d50b1e044c14d83430892017401285ef09c60c3c26e82d52bd6097412a82632ae60fd44bb8edf094e25a49e3896087eb39840e543d589d6005c089802501c60a6c13f83e5068611242f783ff0806) (q (ReplayFast.packedGroup 6 0x22360019517111a538a4a3cd9101f60a5490a8425001635824a2ce131c7e112486349439b22384c71f80330e52250c3a18465242a392c71d8e370d821134a204943806603ec14a8003001602bc6b093b1084a114471b49418c0e34e2499c7a90b821edc4998748927f19342fa493d9a9a34fc2878d32926719742ab40b39d061afc36084ff1c7d02b612c8267039602cc0578e0d0b8200fc2fe80ad1a7e350c28885570ab2112449940ad807e096413381cb015e170406c8451015a1564394929711e21fec4448085123606cc2888e3e815b09ac133825904c2390474a80ad279924ae0a18145095224aa49dcd970952367249ccd3324fe353249bc0fb000a0a5249ac2e91aed22363f1888c92671ca49f68410911b00cc4464931869a2832497d607106521b6135826704b2098443644658b82170c23293d6925b18249fa49278d821b0c4938dd2925717042df8e271bfe3a1a493ce791b75247691c803f1af121b67208d4303663692424d4750c22099c2e0825923e2155c02681ca907f00f49d8447b84ce09643a192bd25ba11ec0e544f78d7e1b0436192b91c550e063a1847525b903ee07d84f7070120ae415939e8f6351bc5d1459b82ca002a2cacc990b2a327a07dc0fb0b7e135a27bc58f0f621ea41e7879089af135c2d1859119d113860c9945489af338c2ca8cdc894f165c2d58ce8870303ec2df835386a616945cb4353977e16445de40fb81f612b41a983811d723a2206cc05500ae0362246c00f1b4d101636086c31cc639e47104381896612b472f4353897212b46b740fb8b7e170c93780fb096612e46b34351a3e6105c00785db08850d3e38993f7041e14b4365883f116d0a4e2d38298849f1ed43d386a50d4207743a4420f8e263d020efc1df157e0d9c3d184a683bb1bfc37b85f480bf051428884f6803b182c020850f2615005626183a7073a007402f895b079610141e78943127e24cc13a81db002a21b443d9333273d00561ce81dd01ea03e402f84c3003a256c1e78933080a24fc0ed82c70796250c13a8023002a037c49583a705420a4c14f8825041e3d647c08209007a050c3f09254841f017c00e895b09860f3c26b893283bb017c261801d12b60f3c4998405127e076c1e5891d073a0b1c4a1827507b60a8414e829f03ba24ec10783512191083e1ce83db053a0a7c1a7824e83bb017c261801d12b60f3c4998405127e076c1e5891d128609d41ce83db05420a741b1818b049d017e1ce80f109860e9c011801500be0f2c20283cf01be077410787d127462642121c2c701e2212443d892c841f130c02f83cb080a0f3c011801501be0774121820f10f5090e12184c2841f0344925839c83bb07741ce80f107b60a8414e829f09c2262c4f580d1058e24747c08f6f049e0d4c0c5836313a9077613f82731315017e00e84c300be09fc1398a1d0792268a02fc01d073a0bb426183811402017c1e183bd063629dc4d181dd01a228741ce80f109860e9c246811900ea166c43d8825041d166e26183a7053a1e843e5962b1501123653b89a303ba034426183a7100a2084107c20f0b3612321c0c01d073a03c426182c70702076c4d183c9143a249c4018809108e21e4496c2f50f324cba493c39d275603545244381873a0b1c078891d073a0f6c150829d049e062c1c0836313cd0e0614e829f07020d3e1a78353219524761ce82c709860e9c424886d12270bd43ce939e8703130c1d3839d07b60a8414e829f070243244368351849e0d4487648e7814626c200ec4c3074e009c00e8023002a239c18a868b269625c2473c7710d0e239a485c0d124b924162d392e692071f343594901814a0b0a477c5a92c2923b6410955291cf290c3458a7c91cb01bc48048e18aa65502463c0d126d123161e5878e860f07b418348bd823e1e649dd880291770a1496382349167043401548ad876a4b9a453c281286d227606d80dd0c3d226602094cf10cd224e3b1878c90eb1ed43d387468c8b382450646438c8a173c32146278c4e54b2435d207116d1bd615e8308802f005c37a4123802e048a432c0171cf9218600b95648113005c044458b802e162a3b3c0170ecd07de00b81f68e57005c395485f802e4f3a324c0170c91191e00b864690a3005caa4484f802e5532417c01726f920a600b90969037005c9704815802e52aa3e7c01716791e6e00b8b2e8f2f005ca09477b802e511a3aec01712251d5600b93c88e7b005c40a4095802e025207fc01701fd1c2600b93a08e0f005c89e46af802e4a5234ac01725b519ee00b92528cdb005c93d466b802e49b2074c01701d1194600b91dc8c3f005c8ed41a7802e069a015c017005517d600b85f48be318eca2f45ef8e3257342a8833d0e9117a616f82e91edd178e30189268bc33d5c17190608b97097c7ed459f84ee4e0a2c3c6932c3d15be03895a48adb0a0c908456b8c1a187a290c2ff0a41147613e851c8acb1f44a50438b82ba0e2a2b1c5ff0ffd022e0cd808a8343068443545618fa25062294c3c52a15149e22b94d68217005c176839d0215148e1f28af68a4319c4927451f8f9637a228ec5a10b8d13c62278f3289db1b4448144eb8c524c4a273c3730c9d136608984d889c327ac0ed898a89b30bb418d44d781ae2522261c29f1f0a04dc88144c1862e290a25ec2a1053a584a253c25307e5) (ReplayFast.packedGroup 6 0x25b41db83b5179d25b665783bb174d25a62278df092cf2edc1da8c8c92cb012c6d54963a2ba114478e4961850a47ea4afc4511d8d256e428814892af134426f495587763242484c5fd1211254e2ed82b892a307040e480ae929f2fc458783731809253623780e2929719643ec928b1af605d415c494990be02ba4a3c1550055049e0998127015d251630285f91ed5250e12e826302c5250655d8add06de2b2a49ec1f70b1124ee1f3814882af316c5928156927332941b68c50926f0ba47d749358c121ffa213c7b90f561d22060c0c50182109a495c92b05be0ba47c445818b02172a499c39b05ad0b661cd82d892573d84171906e924f41d41718f68921b07d40f8802a8dc71754371863c8a8315049f248e59e4611348ad483f809206f40e1846f107e038410a825891bf0db41b98c4c884b10949bf48cf87524d2a457c255270122ae1f0819d015d223634994e890db35b4692484989321dacaba84d083bf0ca41de81de907f005423780490e120382056c5af0159204608583088feb0becacd47c180da01a405747bf80ae113c0d9803101091ede96c87a99cea140a3a7c215015d1c1e383874f20a6145481a474f8a12142c81e4707a9fa4172375c0c3015d1b5e3ac83b326551b1e14481ed077e08d209ac13504cd1ad638c854d0e9919b698b8ef287d31c0c33686cd0d9e0fa2336d51f0e05000e00188e48c4f000c31343f580060fd2310c0032441170e00195ca8b83000cacc45bf8006574a2cdc0032435140600193d289ef000c45544b580061402248c0032b0911ee001952a88df000c9f1446580065562221c0032aa910b600190a88857000caae4427800648ea212c003119d1016001862087d3000c35a438180061d3a14ac003084d09b600186d684d7000ca15426780061c1a0adc00302b5098600193b484b3000c94841ff80061fd20bac003256d0526001866c827f000c91440fb8006204206cc003241d02ce00187be815f000c13640ad8f82488a053c27507560fa4975405b850a29340e74053a0f60d34832400b80062394221400596021c0a001c0030892014a001c0a7000a014c02d847900063a540058511015a375a005c0fb052a369400586c71aed000e029800500b611e400184631cf6029c03a8e0d1c2639e47568da51c5a146c09f80af0d862204741884d2876362a057c0a71c1a39e475689411c5902b63ad80a7814e00142e1846d0859029e732805b800a11dc029c0050b8610b200ec61d11bd00160028d43000a029c00280531a66016c00e81491aae1d6c255893d1d3634ea029c053000a03ec14a85c1084a155495e8d1908de166c962405b803a001402d8165070202b2029c01d000a052407d829500a6016c25a894480a7014c394801d000a1ea43db8d4d0e8e11bc69980af1c2639e468e84f71d0502be0028d4d003a34fc49e86c1115d014e2e085570e5200740028149258a384c69f80530e8648546a68d33127a1b0424840538e52007400281490f521edc0018747015e21249d880411a65007600285c10892007402982610aaa4b143a18165015b002c053c9471a31014e0028d42803b00146a184490b8652cc0294005800a112405385c10aae03ec14a82670b7e38c42db4005814e001407d82950b7e16d42db801d293239340ff401d814e00140a48033015a219c41c87fb003a02cc0d68d2b04d502ce3d487b701b100760a4875b0b7e03ec14a85b50ee2029c00287a90f6e007428d80b3035a036695e89330e8d02ce43388390ff6182c01986671a5605d47098b6d1b3502b62df80fb052a16d43b880a7000a02b40a480330b8239bc2028609107a20e441b87fb11d21bac394872f0ab2000c0d684651a563972053c005029203ec14a85bf0b6a16dc75680b303fa1824053886d1b4a516c003922e814f1dc407d82951c26393474a8e65003b1b0400e4005829203ec14a85bf000a029c2db822f1269029e0a48005126e05944a183810006002c06c8d66800b03ec14a826704b2072c1308005014d016e12c82670396052423d92bd0006016c39480af107d09862e084490aae02ca053c0fb052a02b40a4825904c216fc215860b1aae16d42db878903fa08d4053893b036624ac917442b829202b47328d9708f606cc44641499bae3484056826704b2052421581650366072c48687291b8e24e400184650e86372c6f1844d124e3a0a215c1490e5234846c2842b1292000c2328743242a372c6f18dc7124e143c226942682931edc4a5800308ca05246c28e1308ea4e2a4a5c2670b8209644a481cb0ab1252631981650016250c6aa494781f60a5469085bf0b6e08cc4a2c2e71a5d250e07d86c7052924e66e385fd08a24a146e98e0d1cf2378c4a08dba81b3182c06c84510fd2044c30585c3015e538c41a91f51cb6137a059cd430b82170c22480b31c36000a059c449016522be6908d330923010449c442b9ba6384c6c2426b885639bc30586668167170ca5940ad84d6099c12c8261092205940e580ad089202ca056c25904ce12440b281cb04d6098405680b3915e3902056c25904ce12440b281cb04d6170413085bf1c8211a471b80ad08f6392c95e8729016502b60b28003015a07fa248cdbf1a5a00cc13582670b8209641308d911c82250c2aa8559089206b44a38e37128a392c44684651c7634ac248883510cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170666b85ed296d16062c085c09ab326cc2524d558fa61d1a6a6c0170b71316e3eb8c5a936719bc4d94039808200e23c7c7d30f1d352619493bc9a873f8c10090549a7f0e54a7783349a774ec48c24d39a30a415c28d91b6977716942d18bba972b00ec5ca4039807200f47a44d3387860a42697c4db09a21054ac094dc9a5b14248d54d2186b60d1238fc3650e3e1c0a68ed473006e3d9a4ffc253046914e603685388dc717ec3714135806620f2094c1290269231e1da88c680530954014472b89861caa3e3c27b28190c1618289fe894f16a425346f58d521bd22f8c7c70be11e6e392879a90931a844244d19833a38c268ac7c925a50e6636d83989a2315cc2ee84a50042177c2824d0b8136024c0508015005505d61528174819f0a5c06745138a264c0a613c3b5184d33a68c191870a3240da527c317002a293a1c5c34507160d22636c6d318d9339e3e487c3197527c628689f1230120be967882e964f0dcc1b78b26884f256c00b842699bb057405740ff898603fa663c7d90e8d224e3c988930b6d151e0d38546949f1a545274cbf84fa2cda323c6471c0532c625b84a91d9927b695989ed25ca1c1a20fd42f083d17060ad85c0883f107c2d185a517892ebe2d385a9175d32a662f91d08e3b1c740594c738faa1e42636c6d102c531ae1a283c5066931a606284a098bf036c06e802a931f130c4c7834898bb1d947014c5b8ec602ca629c7af0f2131460bf8187005531360c2817d0055311607e94c0964b217c5924c3d963e36c2616c6990d36077443a4175815205d2602c5790b69263e0c3898e8193096c064865097330ea41da8b9887330e640ae833497c330b41644bd38ede476217bc0fd05ed2f3e2d58bb28a0f32446538c3d1962141c5fe46c58d8a0a8a0c4c0d903112f269a58c94977f0ca49b7435397920d4a5cfc7cb18b92e5e2218702972b00fc79f4b938e4218c221cc72108712db68868b931fc51e563ca82e70f2a0b7c8804b598b222f4a5a7c06f033e111a5a4c0412b512cf616f82e91f1d2cd659a8ee705c23baa59ac2df05ce3c0a597cf6705ce3eea592c90d07a1178e02b85e2963f176c2f38702949329244144b1d8c3e00ac06c81ce94df19d41694a6b94d629bc5ca83b1175d2c3e17182e91b692c1633a80b296033b141748ee895ef0b9c1748fa2957b31b44678c8895773dac171907695070b444d48500950327d417182e494ff16dc44985bc94fb3bcc1748ece94f729ec1718ce694f73d6c16f8f8294f3346c8434a7785a60b442ee923c94eb33145d885ab25ce3212539c19f0e4d29a650e8a6907be189c534838f001529c617489f4944f38c45134a6f87520edc5cf4a6d98f231841d88c9e94d70ed41dd83af18d129a616982d10bca4d42533ca6719220ec462f4a67876e0ea46394a5b94b62d2458e836f16692996221826d068d298636d834094bf32fc5ff8c85284231aa52dd4f106da0dcc6224a59966e32747538c9694af193c64248dfa9b6237c58f8b3691bf237ca694a55818637ea48ec51b1239294e01082d094a314ec0594a4f8cf217d2525c25704ca072a524c04903a11cde3e3873688f718343bf847a8ed30e943b489dc948f02f42684a45830a1d72521cecf296a3f32520c1b303c928fe38c8a0e947b1ed43d38748946b1da43b6886493d71d8c1e849bfa13e4f9c28790b681f70f7c05980fb13d504b63d68a34812b04940968043012a036c4df49a7934e140251cc9511b4528de98087470e360ae250ec675143928d633c89c094671dbc7194a2b8fb61ad2513c46f01cd26a600c89a89447086c2378621001e038a50ec39105a5286623292a8942f0f3c0724a118bb610b2502c0030889280e1438236940305d421649cd8f0227324ffd3af04aa47942f2842c93fb07743a341cd8a9e07324fac9f51d961144a7249fb80222d3a4fcc71b05f127de3e9842a93eb3f047e4844f1d9127ce6548593192927c628b870693db1c1c28d92b293d71da42fa471d8e3a1c842fa49e98a363f9a4f3c55f220e155a4c2c985197510e621c863093cb2b44575836f1579278e13e8a8893c3005c43a49df9c0e19e2199c333074a27763b685f493b70ccc1d2876f09fd27669478ece93ab11944e9c15b255127363c380b291bf237c4e649d19e9212a47a549cd86e230c24e3c68b286927166558b6106da314a4e1c51b0a32460a4e0c7230e3e17d24dfc61f015d26f630c8f7693773c2c16f8ef6937314d497e49b785ae26d62f68334936719cc05949afa3ce1d2a372c8e90dc926b6176839d07120b340ee8344935742fc84f844b214d26a601081aa934f0e3c05749a5878a4a624afcfbd12be3ed24d1c6a30d5e216c16b454180de15024d0c0bf0221267e5d583af18c92676142823493372f841b68b1685cb3c144cd82e51e0d266e225844d1e1526663ec81dd132f21443a3499581ae035454d499381a22e824b1c1bf038a02ba00fc01f12c6453a4c8cfe526f23f124c7c17f01fd262e56183b115ad26264bb87ad05f1100605d840105a1261e90c9172930b30f41b88b4093073c240d99010930302e4926497f80ba16da4bec7fd000125de37e87d30f1925d612e8255047125ce3d687a30e8d25564b98955174125ce1db83b5177525c6114821d015d14e629c862d06c206ac2a9872692df0e0420d85b492db) (ReplayFast.packedGroup 6 0xc244a188109753164c5d44c338cba1d2a5c9c5930b4e33fa4f9c4bd13e5268e14f89a2884b10942464939986624e2594ce111651054e0a995788667030c69f4027804e0cca0afc50302bd04d630481348f8f0dcc3e346a58d4a2e4a62dc3dd18b50b3e3e2954e820f041c1674d89878256e2182c25d06091bd608786f494c7163c94649478542251a260c4c1002928be00a8317145d285e00a831714c50d3e0cb834e904709cc411447b8f0a11ea4fec7db132d27ce38d89fc9347268c9ec43e98c1a0fa24edc317142d16462c889f282bf057c4ed4b5996b2362277fc8e90ba101ce230807298670dcc619499b93362fea542ca850b993bee717854a9def0ac41844ef59bda098ca124c7788ee31da773cdb501653b8e6a580e5278e0cd276ec4ff0e0d24a649482492c312a1613e8a849daf0abc18d4ecf89be10d49064ecd855e39d2765c47705853b16ac588808f731e943dc4ec389be3b0623084d097a30a0490e4bcda69632da5d3c5a90b262f425c8cb91179a0dbc5d34ebf85720b0a75cd22b05853abe15e8e74969f2d3c0e94e0d88da3832756c46b05853a9e32682b5058539e673c84e29d3f3a542684e9d88ae11a45e34e7988ae255a73bd1a922a9332673c8603214a17ec85145818a6614c42c046698bfa19a25dac70d032239da2a3d35b28da151a594c0151a62218239acf3d0a1e3cd20d3c187034e08622cec7c90e6916665948599199216745d945998b3216b45da4a5188ca294274dd35509bd3a5612e8255046934263e487c30f9a3422459c10911653a264f684f69d0f3c6ca82914e8ae31e942b84e85a57e42f25c9c43b172527862b389e09cff42dc28790c08433089410c80ae94a34b042ba8a511d0924b6474892c895712ac7b645918b42164464c46d98ec61b62100c2011fd139e630186090bfe4632416ce79105a39fa742c46525613a0e792915708a245a2696cd2d2bd939fe84e90a49cf34314aab90a09a5b34b428a8e789a5b34b48c34e7d99c632541d68c749cf71e943d687b50e3920b628a850921750f6e1ed882c895712ac85a47b98f5a1ed43dc871c9cf3142c8bd486d90da524a5d8d0931fea080c7ae4a75976229d21cfc329177e1eb41cf4e738ce6497a737c0e5030e08844a64621845208743104e65896612e47644e63875a4d2a45fd1b1117e4144287903a9cc30ef47074933818624ca72fc7670b19285601a805514292e665cc950117452f4e6b6931f24322f4a6e1c2d32b360b442f6802123b12f4e0fc9581065e2f4a31fc2ed0c7d2ee65c6836f1771242e140890a8e671f246e187c90e65002e266800a9cbb03a43c64cc3800602bc0058109005530fe61f8c8506de330a72dc3d1066e28ca61cc1831175309605f86ea95b306fc237936a932b265456c448786e23092220c487048110fe21f84410bca30e262acc5506da32b272ac5310b85393617282df1d211a6634c838093c31324057469b8efe0fd234cc317002a1a6434d89e09c4335dc2de499393262b2a627c3b726312eb664f8c4f06da2d5a5a5cc9116960db46234b8b8e2e3882530ca611c652c1625b8f30948f02dc5234af98f8626124f4c9e91e9d21ae4358ef095bb522c58284ee95172b741b98a8a8a47148c5c58af906e22eb25a2cccb168a0dcc6444e4b8d760b0a064c263019138de71b84b709663eba722c0d501ae4d2c54c4c61a6962fcc1638c609c830c3cacd4e3b96ba4cfc70c498b93160edc71d4e3f9cea156271dcad707522b226e5c3b1076e318a318c7ad0c612a1614082771509122e6e5848a98d731ac1a440e188de038271bd12d09723e9242ac34d10a938ce1a08eaf0691239647291549c5b01f40814bbdaa360742130d2cb04c24a62550cbbd01ae03545504bbd977a0344570453f8a7e274a52ed55b14b92d3e5a7847c8fbb0a343ee83f28a8315042684e2ba17a389e1748fe29ba70a7c6e94a4385d2290a710c7ad0e2a293a1f8c3f1143a02ca70dc255265928163118a0498e331c44678c8e9c270b7c1724e0da6520742704d07105c63d92167c2cf0611381e354920d021e549a6ffc0f1261916062c080ae9bf710142fa4a5d9cea10fc52e862b06d137d6acd91729be30ba47e24def8d5237ba6d4cda905ce0b7c87e4def821e0c226f4c66d1aae4f6c7974d85859a36126f1c0b30c4e1c9a6edc00f2ad5375e4e083649ba704fc0ee4dcf9eda0b8c83c4dcb85c20b9c8344dc7826e2592338cb530d0e2d5a09fc6710cea04fa3d4c7a929250546939935b02a60544093936a9b7f391c64d4d9d87e20fbc50e82691b6e474c0598361134d2bde4f6833481cf02ec07346f3826e36aa376cd9d15ee39522e8c6f30ba21bb26ddc4212abd36d617f93d89b5341cc17090909b4f1c645104da590fa0faa6cfc7db095d36767d182e920fd366e14787db07e52d662d285a316b1365e81b904d0a1241526c8c2ef03b935e617490a29763331464283b917612cbe6bc8b2e9b1714348a9489f8bfe186444f4d8582160c8a6bcc2eb1e59335e85b86cb20f502264d98089086e335a4ffc25b13fd35de115821f015d35c60fb858c866707c41994d6f844e086c0574cddaa620cd2096c7b5025927c601589ed82b233724cfd401133d1c1e4f687070a3227c26b3c7b90f561d1a6b0c73d09a127464e884b1096e40ca66bc9b3093d)) (q (ReplayFast.packedGroup 6 0x3e2a040c4ab00fe074426a865d0102172e19e8b2e810301fc189828b061a074c0ce9263102602041a085031f0a566c313408180fe0744189828b061a074c0ce819924c6204c70d83170b96566c040862780ba0d4c2db928d1a5a26dc49b40819c02020437587de8b9701fc7c544ab826e01fc0e8828b03a606749318813061a172c3138ba90955189e1458a11047d12ae2e5807f03a2061414582c3053a20a4045830d03a606749e88e1b035a0c5c08984db09a2566c24d83530b6e12ac19e95da8b9701fc145830d03a206140e9819d102613545a7828b142247ba24fc627088912566588ec885b34b5439b40c5898e031424f85ca8187030c2e5867505b102ae055849489fb13f402e4bb38a060d1203fc09d00fd2af675a9248957311a49ca407f826e01fa525c1f9253129163c1877d0b9528166448c4117662ae466549b7989233841b78c9492fb3354648836f188d25a677c83489133145c6c54815908a072c1a281991d124cc419a47bda1860b7c887439ba4ae37f439e41f58c2208fa03fc1f508ea01fc095828b062e205444c8551061a566c1cd87bd07be0b4400c94772865246e1748dd0873706fc4b1850101860e6c6da859a91330c5c6e2830d05a60b541ef80c312c520560fa847500fe0a7c095828b062e072c9638a4b16a2067c5028743292e136c027881b018e483426882131b6d1e1e896831920451bae3c393348bc72e2416a458da69632321cad34b192107d603f830d2b3604ac145831705864ebc0fa85510aa6359426d84d127661bac6da41f5825601fc189830d05860c5c145858d275e07d4224846909aa117c2a78db309da0e5458f87df0b062e5c0df89630bba4c54280439585864ebcacd828b035a044c2f181bf12c614044d381f90b6e0e522f1c2c32b360a2c0d68113108a4b1c134805d0b6e0f141cad28d0bc507d69d78b510aaa06fc4b18501134e0e540fa856f1b6a34ba2f1c6fb0bc634d46ab87f99d7a0bac77545e38bc60bac3f4c2e71ebd178e2f18e872119163614593af0b1a06fc4b18501134e0e541a0458d908a084c1344583854a02a442292c70859141e42292c714963112255ca8109564d9401a906c895733249b2906d157624ac4b486891a69127e2c184a486f74d948368451157507de73a935d0aa902064e99331143101fe03f8081067a3e12040c0810a9e01fc095828b149613b49718199258e21142a9847509aa0c340fb837b163e31121bdd2c70516211437c929d066a0cfa0fbc19b258e154c2348c77009e0a7415c88150bca2c7c24f8789243d020603f83131f0a0a2c0d6957d01020f4419e83df03964b1c5a891bf033e2ea439487430df62aec9b291bb1255020619e86fd16a101fe095807f0aa6117c23a8469089206b4089837b030a31dc14e82a50152258c040958d0b6e07dc02886fb14f62aec9b2906d0ff21cbc69a87e9095502060d68abb26ca41b4495803501010dee186807f09aa0a2c9718845033606642a7846918ee013c1a2829d0572205428185e50bce127c63589b7066901fe283858d1132485431985510e5206b47c28a7b26ca0e9c8f4807f125631a41bd8d2a80ff18cc8f481ad022651dc028807e913316342a88729035a044c1618d650ff32aec9b2892b1d7e17e464388a28b1b141c0df830d062604ac1458317284615543fc82bd2b2639d40c2858d260e38cc05781f50eba25f4a35458da42a06fc14583a7066e1634a358a4502ca06b453d9365125631a48368057123622644b18de11b720f4c08b80a88b1b0c5c6e295930c4617d42aa852f157a258c3d583df0f660f443c58c3b0b1a16da55ec3171b8a540c2aa8535074e097c55e89cd1cb616e255ec1d70aaa48540b2828b26962af452280c5251a2e8c64a882719392af618b897d887a136a3fcc5550a0e1fe47c2491b83ae07d455e8c71104e4d2c5d047f98a4a0c340d68113066e0b0c2b78abb26ca24ac75f897d2909141e1a4828b16a21ca40e5819f03360c3418981ad074e141ca3b91bf022629ec9b2892b00ae01fe03f837b8ff2218c9a5837a8a0f0a2c5a883a70396067c0cd818b14964b1c4228ba905860d1451b842d0a061f4c2ed83d1136e16e428384bb082e1c1c48d49b78b7a5142283cebf0a0d113e06189ed072a26da040c5f9089e015ca828081124e373c3f987fd2406222ca4285250aaa11a483685150821322e3dc854a990f4a940004c45885a0b0a617d59b07ce0f1426882d30bca387a283d34b185e141c6438bf119162e841ec8c4498d34d94836844d12552d3e5a78cb5058515ee2bd8c68923741b455d936512563b1448d45e3803e3ef48ac8f2722ba12dc2f14a1194220b0a75fcabb26ca113c495465f8bce177c32f8ebe975328145d3cd65058526d61c489b51ff525f64be88948b0b514494c82d70ed6161259ec2eb1ed52aee59e8aba926f24dc84440b1974e02c23d8c7b10b522ea24f1c28313c53c76131816311653c4e16f8f909e171f0c2e64f0985322b32783c2df21f118c63c686311cb93c1625984a920913b2679584b11d912d660728229129916562ca85a716b1278e14089e29e071aa426f4b39816e0442391c1830b791246391849096432c8459c4d3f8a1a44a2663c17505710d660c88358996b18bc23e4b598b2a164c65a44a7894e2d62428c851198d33fead883489287) (q (ReplayFast.packedGroup 6 0x4dc7aa40e181c2138a45cc8b9200a04dc4b282df202903865a480e118a6417c7729005207a1144187894d202a566c22d904a96932d2445cc8b91ea92d264a69015062e25924a6c2df20090386802894d01c211c618b848c81c311c407090431c6a40149ca894d85d23d52070c8b91eaa118c070894d272a40f24a6c3171b5a22e47aa80431692112454990590392070418b894c96934014160905f0d5a2d22070d3e9207a0c5c6d684071c6a410c03384b71eaa010c54984b320ba416451281c9038213344b880e09c6b401481e80410582417c2ff86ad28fa532c4794b29817a00540218b291c6a187c4b84b4996920aec80544719e6e40f423890589e6f0284224900505d23d540218d57096e12a47aa956720953cd602195669e67015ca4394849e631a7414a44fba15613ec26887ad2aed3b2e7ee852f1fc5271e4e3871c9c6b2a4c6c9806100c625c26edd2fd06c928de0d2836291671f6451b4793845e1e4a26ec2c11c95060609b948f1a8e02a41528ecb01520a940248d470586071c0978e3482f706040c1817b058207420c0c285030605ec0e8928b2a6250b403f8e7e82f701fc2a980151bb605ec0f683df12c6060445984dc9bb70a141ef81ed0aa628946ed895102124984a164ddb8aa601fc2718e4b0aa6289403f84e30d3a0a146ed87d90e2e25bca914f2b85f60b0a6edc30f0b0527b655d892b089641b212fc25b04be269a1f9c9ed15ee376c1ad846e828b0514a43428f851e0fca78fc2e905ce3dca4f8c2a129be031c4f8436b866e0d92165cee705960ca43da87af06d527066a789c09e3b17d43578106935326a461246378d8218da323c4c30dfa191a782c86512e5054656c81509dff0d241a080491c4608bc03f94ea9cf7098c737894d00864d8a310c48d0c4203922a1ce7b0a853be612a8263039d3b9e010801105962042764d2391dfe221a064c0c9025a0da2762c4b727d53ad62b78d648003158c0d980008fc71834a7640018fc6000274dc45f2ab53a1e22b93949cff010c6d54ad9838a2b62733c71b1aa9396e116892095b301fc56c400b844e002c6b74e159d36138a700ca05228937ee26187d30c96194c72e4ddb80560acc19a4d6b82f635aa6d9c6931ca526363d2898c9b171e0c3be84431bf5350e25490849a6b0f3c3aa4d2b9a562242697cf05207212b48194d2b85ce379a67bc31b19d70c041614ccb8f16332c66a441396da104a66ac9730f15332e3b0875f10c932fe67d831a8a83098c2a04cb5808a073a658c2dd22090e2e6ed838a99230a048eb4c87830e013a638ce07063531ae03f84e298a70af47254c47873e491c16282a505e128d651a89f29883235c125933c93ef31044fb4c45874e2622620c75f0ec221944fc4c3b84f201f43e583732a8e4d325d4d40b1dcd2e567a182df1e7d2db601c8b94870b0e1467b437790c60dda5a7c283197d290e73a88de905720ac8de4a3da256355c8434a278f4e314a415c4b323f10f5e1eb80f1105528468ef811c940b145c25994b89407056ca944125824a4ffc8ca454988761522500d20d09a2097412a82631cce28024e9c25d1e39271e35287668dd736fc34586ea937f157c98e8558926f157c597489d858a3e12418c4a91e3d1b7e3d286de905319d416a481ba3a24a6c2804815850e08ec0bf818701fd081e40a82071a8520568168fbb040645923aec79f10611cde70a8e4e8dd71a2465c46db86a62db2338c45f165d197e2ae8f8a8c631a2452b461d8d123272278c9ff0a0227fc13544eb88d23e2a26dc07f0abd12ae234855e884f24ac55d84f126c90a2e6fc8cef0d0e33aa132c07f062e271c03f83170ce1049630b861d21d1027e30c82ac813b14ec31586d50e4d02562e5863080ff12ac04e807f012a099495a409580fe060c03f84eb01b60374092809f0986025440d4125813a074204fc4eb00fe086c04f812512a1027e03f84eb09b6027c06d80dd062e206c15094230e860d1204fc4eb00fe027c14584c3045a109a145c09f00fe13ac06e828b113a289a2f3c709039d13ae03f818309b60a2c04e830d00fe0c5ca9088af03a24b1c42288bb140606640cf84750aaa1d143a1942d079e0d1440a8335292613dc36d84c70bb1136e04e813700fe060c26d40ff846203fc10c44db83a201fc45d828b061a136ca5682c30bb6160a26dd4d9051613ac18b807f258e280c26d81cb03360664457865f0aa2179c3c485b50dee1bfc39e8ba9009e54ec01545e7a9b213ac18b807f258e280c26d828b0396066c457865f0aa221d44b985e7079e16d42ec849b009e1d722f3c4b513a613442f38e1e8cbf13ac1458b508b971e9c3d7878c89d701fc0c18427884e154c0e8442780fe060c21344ab830601fa213c30d062604ac09b84d5051601fc18b8661258e211445d8a0318ee160c27585db0c5a27343ef8b970b6a106c40a408b9cfe427a040d1e52b6a140203fc08100fe351a040c13b026e01fc0e884ab29620a2c9318813010211845d44081810201fc2e581d08103020404541d385ce3812045c07f165d020618b828b00fe12ac0408313061a022c0e88337074e0614319816503a6067493188131c36136c31388290cbe109c3758a431c09109e3258653147a1344acd849d0ed2109c1e846eb940a3eb417489be8cbf4ac4700865f093628f42684627853e) (ReplayFast.packedGroup 6 0xce438d935d00fe079c76b427184e23a822fbd5070c761d722e8c6f90e0217d22adc4491d8914660038c25163913b600382851291136e00381d101322c7221fc4c5087d124e003852f09d910f6a63923525f90f8e7fa83e305d23d1a1f1c3e320522ae481643e3887a3b6c1f18ff505d23d1c0218dab05be403a21ecff5087a40bc5b582df201e10f481784510c0612a4344902b0fea566c31f9006887b10f481644798a2a038221ecd3d07c704dc7a382e91fe90f86261871b248e57f455f82b50dfe1bdc4ee4397872e29ba1efc99500fe2bec06b8b4287bb001c4b641cb811e072a1e9cc95195e1a1465542dbab76421a039c47900e50b261648e1d16460dbc59d42c998aa2d8a09ac0070f7a0b9c05d8ba922d102a634f8f02800f02a4152813505863d0400341818ac620dc474872f0a321dd42e84179906e23a431b41739d26230a09ac007026a525a0b8c93916422d6a0a3c6050ccd04d600384691a8d017e386859c8013023c04c802a800f0024003805f059206046be405f800e002426d4007800e124c00382e91b79001e003813500fe0f4c051817305b651ec03f81ad05d200ec35680a907be0f8c25b95a91a8e112c0b88dc91b06539c48e8de1067236e41a6805f1b62179421e413585b6002400380a9054a0b0c1f083dd096e051c09a82db000e00ec05484b71a8e17f40b9833d0672360c6dc834d02f2156c6e4844b1b1a28322adc2db08ce017c2ad417982e60ce46dc833d1b06351c054861905b61ca435f8449089637242ab805f8a4a14bc6e88e8b0d9617dc02f414785b60024003803b0152186415282c3096e351c2fe8d570546112441a91f50abe1ca431e813b0d5a51ea09acd6711bd001e054861905b605e409a8147059201041518181106636046ae91e3069a001a35fc5fd2839136e1748ddc89270b240c08d5e87a70024a7f425782760b0a0b9c77905d60ba46e041718896351c6e480671d1904d63d98be08013351c004847509b6523a004c17100120b6c12b803b026a12dc3948de106824c1c30394950d7e3744287817284af051c0b8c009129a0ba45f08179068104d63a18d46822f050c0b84009929a0b6c160948f16da044c0048d531a3e36f4054805507be0f841f184b7161e4fac16882d30892113400c80211b8a351c6e489b50e521d0ca3c8db91bc2215448d4009a91e044c160894d05d253dc16d80a90f560f4c12b83e317c236046af81791a2e357409a934305be0d3408b88330892356ca7a89171ad2481425486650012124c534494d81961ece0c082c8810f560c22f8a250996133404395a30aaa155c6b28a450e823cdc725896f1b62071c4a885e507c60b2421ec2d3161d021e22f8a25099a132c4a695830a5e14dc29a843b148a25fc043855f0e8610f46bb83f509861df42da95c11cbd10f63d994f30bb1021e4a6852f08be28942658535148a25fc21e84cd2b0601fc27189610f6653242ec87891c9601fcab4808713392916522888e9e971df43c18174880b10143a64f419412351a451c72f11450b8617382e11fe13c760b09528894b17b42524b59898a497a4e1c411110647d444388e90dde175494b4201840208141018fbc840308048b449818f9a586248fcce91386145c8da46f19302049c5ac46018c021bc4984891e803b0fe400e44f19d2a13c2783d20905ce3c1a769c24711a620849ef4d119d0212540d989d0924709f472947919b6e0fc22a0cc4303be31ba156d59b0a0229bc6db85410165001e48b8007055917060748790886710cc7b544a39a2247bc00880130b8110ce7aa840d0a4e3f3ca188ed300ae3f94234957d2b4e47cc20b8fed1fbe004400985dd0bbe344425192a91fd212ec2928935106620dc90188e90866175449149fb8fea2aea206cf1d095212c47a08f491f922aec7a58f5328623b4c0198fb11a0e20e43fd840d2afa47cc20b821313f510362248457081a3f3a7aacf531e974c8c7f24f499e823c742548f491e960b9c61491589e973d047a48ab905ce30a48b34f499e3a12c425484ad23123fa455c91b29e833c742548f4121453d0e2d98d249e833c742588f6b157242fa78ed0b31e3a0ba47eb4f3f8d6e138a78ec13701ca3c748bb84b3234608cc8b082e721653c7655c919e8ef712f43bd402380463c7212fc25d04bd2b660c08ad89e6f154c6354e6f8bfa51f26b5c1811cdd2e4e2d08b928a7f094c29f483f830220fa094c1810251099e0c0826698a720a49b34c418b4631020ccc1991ad52db61608c528a831ed42a0472187824a0a2a4c7210a911a8e2038b6c86670424a9d415d82ba0cca083c6a3020d037e02480df0e9f08840c0874e97a30a0ca2b807f17a10d3e1a783569c1b11a47064547aade151a72ace551431370e5378dc287e30f741f84e5d8986397229fc2630a7d3b9652e8bc68ef71c6c3bd4c2d8cb230b2620c27d275125b661282d4927f31049cb450d8caa24fa285d4910a16401428690ba8a17142c28c8ffc92070e9c11e896c901b048440689029c6b1f243e88c8e9b5b519cb104b6785be404a5a4d28b2b7a19e245cc3450426524a0add4af0ae617b4acb850516ce056a070c8b9207a038425b84b31eaa417409b8df7200a0b9c818494d88be241e2628a2481c3038480247f1889a22dc3f8890681c322e481e80e10892355a070c0e105d2)))) (q (q (ReplayFast.packedGroup 6 0x10fe297843e8f2300ec3018d62829b0d340a6478f98ae269a360c2d30f2214042f285ed033a29ca340d34b0dd5196625b90808c03154c61945f184124b1a2f3c72f0d89174e13f95248ae339dc17389aa88ab2d240ee434fa4323e2a105c28500fe005413180610212179a104c07f002a026404784ec82cf01fc00a84cd00ce13b20a4caad156217c4589827904120e740b3820b17ee0db45ee871b08aa30642b886330c96194c1a78c1d02921a3c729457184162fdc0b385f116260db45ee820913f230741db820b26962fda22ac20b17ee08242f88b1302ce0db45ee865913f230741a7c68b1815082e18a8167069e33ec5c08aad156217c458982790412306437e83cb0f9a03446a88c010cba35542b8953d0b1e234c2e98981104206cc124820a869f082418a95451702307460c8aad1a1a2ac20b3c60117ee2ab455885f11626059c60081bb2a7a11520ddc07d04f2235446b8819101206ec12585fc82cf08243008bf7155a2ac42f88b1304f21a042a68c1503261e3c2e38fa911aa234c460885910421b045c0816701a23aac5f3834f03be2f72360c6c111251e3e104878f2a8a2e023c7c58f04121f6c2d58597183a305c3b186fd11891a06605860117ee1a045c0878f112733ec60e478f8c021b045fb477782ca27fa360c3150d0e3062340c209155a2ac40fe85a901a61a042de80e51f5d1a0637e8c328c7720244b54601a6960e9c10483b7075230745f386fd0eca550c3c745f18c022ab418d8cf30be118062f882090cb20c545fb8c45269517c660e8209155a2ac42f88c191a1a2e040bd8be70c0255145fb4601955a3b7c55845f1862a4d1c5fb459d833e0a142768cb524c5108e05184228a3f470423e420995ee0822229c5a9115908261048aad0635082660c851f16262ab4558953d11ae202446988211836114c1b88bdd03be2f9c10485f11701082613c80d103b60ebc08e81b30411114e60c851f16262ab4558953d11ae202446a891104f2306c229839d0c022e040688d0d27aa307460887d70796224c37087010df252ec2ce873d182a1c14386843518b62af45ee4601983217c667d8adc8a3f1ddc60c4455862a3062229cc0118362bdc60c851f1836300431d8aad15621f249e288d51222225c14087771626157c03e845308aa10842f88681182a2f1c5ee45f1955a2ac43e4814b0be21b0434386011aa11dde3bb8687079630723bbc48315b9147e60c863b155a2ac43e493c511ba21f446a891117ee54cc9a595350a3e2c4c1d386e10eee2f7460e898d177e4cbc5f34af7862a2fdc9a58aad1562306c3e493c511ba21f45fb8af70c9e0dbc46783b517ba2f9c3a88b8095ef0fac60e4aad861a2ab256ec68718392ab618b8c190d12302a374cdcd00ae1ba2541c303063529a65ca82e305d23fc2532cf4f05d23ffa353c6a70635294685c82031ff91a9e3538ef694933bd418d44059406502a003c00708091bc600386f0855b001c156415b800e056a522c00715ed271e00389c69473001c7984189800e06224d4c0071351288e0038a389433001c59443f3800e0fca060c0070181054600381508017001c0054621800e1882501c007184928060038e7a93c3001c51149dd800e362a2a1c0070a8527560038d9c939b001c5d4481b800e206a278c00709e120560038814893f001c24f49b3800e280a4d3c00714010206003808081ff001c07f444f800e113a4d1c007150516060038580834f001c0d3499d800e29424cac0071c410866003821892e3001c744496d800e39524b1c00713c11a6e003869a92c3001c4b8495b800e330a29fc0070a7d25460038de2929b001c50c494b800e374a4a4c0071ab1022600380889277001c6b74939800e24ea48ec00713651c76003871c9237001c4d34917800e2e5a470c00714c923360038b1c9187001c4e6447b800e11ea42ac00712c51f0600389508f7b001c4ad47b3800e252a335c0070f8110960038424824f001c09343e9800e0fa2001c00700050fd600383f48b87001c2e1459b800e166a280c0070a0113de00384f6896b001c25a446f800e11ba232c00708c9110e0038442885b001c2164507800e2332274c00709d10a7e00391fa852b001c14a426d800e09b212cc00704b107fe00381fe8293001c0a4415d800e19aa06cc00701b102ce00380b2815f001c057413f800e2752099c007027e141c05d829f1e560b0c39682d10bca1ecc1f082b900da04cc0f6842482671cb42f2936d0266057419f47b38e5a179405d82d107fe36d41c783c3026610ac09b826e8267001c15c842d026638423bccdcb18f60ea4653475d81e636b214fc13f01762e2479582d4827f001c14f875d027e1cfc432844305fe1cb23aed57b171202ec27782d510b60c34072474186de2e32283c0bb00fe0394142829f01c6010c524850702f61d0439d86ff13462b72283c07f0176038c021848d053e03943848285163e292428387432af617b442d84ee8a0f3cac28344798a2e11e2035c26300d518fe0688bb68c6f2ab40688b7a8bfb09e49cd42bf833a4d7497c82bf0c6e35ec9ae82b5000e17f42a8871b0c6e23849ae863f06921d0c3ec807f002a490437f8695033a27cc4d9875d0ef11eae14294c48ef3359434f475d84aa531234fc4d1144918fe38d863725f20cec0f34637a6ba01fc76b45fda5f2) (ReplayFast.packedGroup 6 0x147c3d6854b2b8203ec0f3c403144903ee18b800301ee2ae42ba81e702ca1adc3ec813501ca1aec1878471134e147c3d688e10692570400a89752bde289407d855703de15220f3c563062e039407b8ab90d6e1f6435d830f08e2269c28f87ad0aea152c1ff8315026a079c1f1826d0092388cab3889083cf079c53382e1067657822bac563062e1f6400186bb01ee2ae435b80e5046615d418789a7026a0c54238851f07fe0e9c29e83958d160e522bac69b19a9158e18787d90d7603dc2388317134e1adc0018ab90a3e0ffc726453d9c9a09b69a58c84826b0c5c07b8ab9134e1f6435d8d4b01ca11c418787290d5a1124269854d16721adc18a894d0a3e1eb473983ff04da0e9c1168233127606ac1a582c306b614f45e492ad026a158c3218b668ac723ac478884d1112339481a8e8b202d04d609a864311e620ec2b14135826a145c8bf453d8df634bc6f387ff106a47d43218f4884db0c5c07287d90d760c3c28f87ad0a9639cc394853d083625bcaf0826d08921aec19d8d2b0d5a15d4170848b166a43fc0d98b5e8aeb28641f1454b8dfa079a29ec7d90d760c3c28f8e730f5a153418b8d4b129a0c542a585b50ed60c5c3ec801503ce14f475381dc8a9734ac5368bc918c23c1c87f850921f514f66a584f7035635ac19f451f8856331c1614493ab0e1b4476a40f7861e1aec18b848d0f660b0c18b86bb1af6288438b80f70e96005479a8454880716d43b585750aad0e66702803d24f10e4e23e86110a3d07ee18b848d0e9622cc4d38e4a8263012c8f58ab9135d044649d8d31052202bc237839313d607ea034c069167103eeaf7833f1a4a152c2ab82bf07325772037c4d308be118c72592fd00de02dc05d956d061e10f429e893b1b5101be18b80e509a6115c2318e4b25fa118422f92ff062e1adc35e830f087a044429d853d127602cc1ff8da880070c5c037845f09a6000c70895b32a81000e03784d308be03ec110821500065502037c31701f620fc0378131044208547258d652ab614dc48f413181f60544037c6bb0fb20c5c07d8a21002a1c5c4e0806f1c2103ee35d83171492270c09887d908e227045218a3b01663a1c00a8e4b05f21d1c6b2862f062a100c04386ff0a6e03ec3b3806b09260c3c6958a6d1792297c1f188991d05270e35d87d908e2270c524c47108c2117c26995b31441290e48e8b58938728844e0c7ad0e32127a4b0d4830e95255e75e82e71d8d018603084d092a33ffc28d90c0929302cc3b389489203350c840483f907e270c6c94709868a0f0c27b41c59b46010c5498e0b11b60962035c54b099a01aa0dfc361015d037e0df81c508de005456c80df00d21c223e7ca25109216da3c7ca430ab91d0e1408dff09f1181e30394cc8d5f02eca0846958dea4a649064507827a141a248c491004518b61e781ea8b7f0bf416841eb8e0207aa11ac6b7016507ae37e86d3054207ac3ea8695046a1abc7a1877d06763a544ff8cfb0f9e4f1c0f685bf0652205c187874316da02cc161862d198e531c393800f00a21e3c8f38a250df6112437688df092a36bc33e89d08e871d0c59747cf8dfa1b4c0f587d5046a1abc19d89ff1d2a0a8434a877d01660c3c1af890109ee00841688f8486bf0824718423583d608d4639835f1a964bea1afc23503d60cecaf793bf03fe1f3a11ac6d3054207ac34a87d50efa08a4059823506be0cac1ae896108de392c0308043005508d63ea830f16da12347718cc71cfe0b0a0f5c2350f0607aa3d3ce352c32250211ac2350d5f0cec11e42358da60a8411a93c70e4202ec930831b05f60b342fa82c30c9a138a11ad3bf0da60cecaf78235017636ac168801305f60da419a4235944e4efc11a44a181e236b211ac6d319f6292477141eba4b21abc3be80b319f60c6c11a81eb050a12847c286fd19f60c6c11a881705f61e9c480c7250f73156459747a78da60cd4009802100360b5c2f287271d9e371448044a18dfa0cec74a86d30efa02cc15093c726220b3440b87b912a2255a11ac6d30efa1abc1508d4b091a08d477183350cf60b3402189dd1e5508d615089c106ba0d7c083896105fa043c250812c83d733ec18d86af067608d474a942d287207ac4b89425102e138c6858ec31e551abe36987a70d5e0e74257831a8d5f0c5c00a86948007000cad9439d85da0e743574af785fe36da2f8c3cf069108de1428237149a09742f84add8fa6332a558c76523fd018e031940689db06742764793845a1e4a48fc4cd015d11e6674891f08f24152459c30f11650f660cb83d911aa234446087ef2426083a539c8c70492309a511cbbb179e333250cc6fb1e0e56bc44191f50c861e5207bc3170176123493080f71c95271e7978f390a2e3b82249c93b07a109b613680e51a961d1c4b9871b19b9002e10d800a82cf11dc249413192d604c400a895b08c6010c30f941102ce28924adc46300ce2a4a438c60d0c4621c2037c06f0036012410a822112b5270e3a79406912f11dc44b49b38262269e23b8981a4c225ae05b80b914451d0e23b87c10abd1cf63a1855e8b1715ccacb89b2892714bc6ec84cd092515f635e80b28a93162c39e85e50a921344645855f0afa0fd22a1c5432b0e2e22462c4572a351d3e03180610e9d225e0988a1909922892449c607138515d638e89c70af21d9c2ba862f0f1d)) (q (ReplayFast.packedGroup 6 0x489c895829b0fea44ec223c4a9147910f618c813908a244ac9138a7886330c6489d8d8f21a61fd414d43198c660c6403a9087087a11f468d8965053510f6843844908ae116c895443780de11f218cc13714f1088e3c383191a7d085e10b8223015d109613f80f3117a4da21f9c5e52b290e3652692b486b714949e54351868a0d6c1614181871a560c22c93952b4e0d4420b85db23e6003c222852f07e614d470f80110bba546c0c08f650a4e133426590ad084a12c42858a5121720e7c3ba8ce31c120f1c16b4181ab0611649ca95a729320d4420b85db23e6003c222852f0a6a387ca8d84cd099610941748fdf03023b2a212c8c313290fce85d82e91fc10e3622c93952b4e105c2ed91f3001e1114297838d07e60ba47dc43f388b24e54ad384170bb647cc00784450a5e0b9c1c6cf6505d6423a1b4c0c70b0a10520c0cf651fc23d340c08faa865734242e6421d8d12055a0f4c0a31025025e97e853b0879025604b8094834b4a849d6850c824f0e341e840e18502203206ec5512551010610e8f45026e01046fb81268143112cad44041808208747a240418082028406e901b0082112481184b31fe63394445883b1db20694a719024808301047f9902101ba406c81184b301c207ac311901d0582355c2268ed881c3037480d902301c2142480f8041026e4084195804303d240744ad81c902cd07a60f49024865740947f980dd2036408c2598b6b1db107a622581e881c3037480d9023096652e47f9404181ba406c7f98041204612cc07089150c0d099e05e804b247d069676c8407034a0b9c80c40a188da406c0508449043a3d1402181e99fe6355c0f48dab091508761748ff283d71aec3f141e9896e07aa0d2c1a505be40320d2c1a50d76406c224844d204240743118e1f03d21484202859b1b8a4c1452a80ae83d31aec224813d09c5069680d82e91e8a06940f441eb834a3d120f4cff31aae406a0d2c4b31852408a093d01905ce3fca06ecab92041036e1e28480807700ec01a80411d79032692484470c56376a04bcb1b06e6121a04acb3318cd02363e88af881130f3c3238988809f013c37e808912e60f3c4bb4089811219740274089879e013c37e808d01121d2a046c04f0dfa37ea044c6fd0fa6279a027c3cf009e00542b58cfb011a022418d8ed724ce0254380877d0f0607ac24885d318a230aa04accfb0636499c76b8015131a172c4718ef5102e0bf427184df1cf2134476089ef086e008c6288348811302342b5804f011207ac9248559067e08bc59740898faa023418785b3009e15ac5588e0314de02241a083491c5e0d6c04b4089861e1f545588e0314de1d7c4c688e30d7616cc00a8e4b28620d2477f89ef030e501c04a80890191025e4c689bf1b51023667d856b009e023418d87d5277e00548e281eb0e020d9415a85c0811b4efc4718a271bda3bd4129826323a2099caf7404f879e130c2b581a5009e49242ac8b2f043a037406d8651024d013e2b581a5079e130c1f3832b03d2013c046835b012e04063be87830165025e1a4898f043102362b583cf0986069419581e91cea1ee2027c56b050e0f3c046898d06ba0cec3958097058635d4027408d862e0404471898d06ba02343cb8871058507a610e80dd01b6317c3288424834b0f3c261828703d247149df86f9277206941b48367067608f44ba80dd07e5069626181a51951174e1598a368ad733ec2b5857582ae1a2446f456b99f60c5c18789e3150e152416488df0ac7168406a854ba7ba171a2a4c99b16122f62299c1db058e244a247cc0d19de390c935848e88e30c3c5f943e181a23c221cfc5331746193c1cf8ba308e215241cfc3e106de0dcc5c78afd00fe2a741f2854b17824d2ca9e83a717322344923839f108e0abc162928116f9152e1f0807f153a09fc3e5830f16fa03c41f285cd269623441d38b99108e311a2a4c315174514ce18a8471978214cc03f8afd07c2139c1898ba287c311c45d1840315fa0f845c7853d86da193a238c313153a15242388bc087c3100c57e827d07c215245e087cd06260c2c54e93c316f90f865e18ba326960e9c1f08b988807100c29e8ba28807152403f84e317860f94a4f80a30aa61974619833d10264a2c19d83a10805152618a86bb17464d2c1d38bc3076e26245e2453d862a2f0403f8533953a11c6921830b16f9100e5cc934a85bb22745ae41fb81a6174a09ad1111fd60b7486240f7944a0c4c15e8135026e131c07b4135944a0c5c2b58313080607ec3478633026a0e9c1a444038d5204dc26386a1242a0c5c2b583130f5e1a3c319807f057a100c26185cb03f604d45368d7f08e20cc443244718f1e1bb2201c3a7080608c41f385bc88071a3c946813483f707ec51284c7062e15ac09b87af0b9601fc1a494b1251a16f42ec8557111e14cc40a426d8a66155a0fdc689074e4d2c189831700fe2cfc1d3858d144a132c2638137025604f40fd86a9058252646888c690462148461785bc83f7525c946413580fe0c5c5a780fb9ca64d2c64d40f7a92e1aa435087b500fe189c1279173165e3e2c53c88df1ff60d9206fca1109f1000e18b87d900061aec18780f701ca352c4d38ab901f6154c15f831502f63cfc72581fb291213dc06f86fd067e0e9c29e8e4d072903ee09a831701ee2ae44d38471061e1aec3ec80150d6e) (q (ReplayFast.packedGroup 6 0x16ac19a46a3809e193a350caeb151e0dcc5684237859201fc4f286a300ea023c04c86d10d421f4493a8b9103060a1411b872b0b1e4b32350c2c900fe279435180750d4239a46568743061e0522368c2c900fe2794351807501961b4406f8cac8d471a8473482c900fe279414086d5195a1f2418781490d46032c9c393aa8d471a84734830f0d451b563508e690da20c3c06586a28da31a8473487d1059201fc4f28281061e05249d58d2910120e9c1da88d7172217242c787548d4726dc35182c900fe03544f246a3859201fc4f2814901e21a8c5c881831c6222ec52683cf0b1e13f4b0c46a3859201fc4f289b7050205242d493ab115a202465688d712491a8634489b68d3700540e081c90132023c280890d13421f0233ac67512651a3e59784ef1b5119ce7248bb28c8f373c1748f128c57566c9ec80608c4f04dc53d457580fe0c5c2ba4623879e55ba303cc9509ce33822fdc3e713ed17d61e1924706524c4415a91c70eda28d22f5c371176909c61b882708bbf1bf430045d987de0c6a2e0c30b029116fe2b58a690a2e41b22c2c183046d0d560c189ff1d2a0d7a18fce65160a3b420cac31f032a0d522c0c6d3148915ae49382df05d23e3229fd34b193914667968fba89fb1f44673420b8416386a0e5c183293d066e0cd81ca89db17ec45140078e2e001a00ec2970039113e03f844e878f0bec4ea402180220082088c3c7022100de3518036814b17ac05240979372025a260c0bf0b7d097e128825e86ff09741bf44ab8daa14fa22ec22713c10fe61fc8f328827101c20941f383e613f2040c081015d115628d8ec8889f095450043a18c1a27721cdc7d319a9031648e80c48727160409f437f84a2113a1b3c32906c50d466d8834f9aca392a19ac90b2812092447688d2837b1f0c9ab40698b4a4cec76985c6808f011c5ab80690d0e2d4a023c1bd008d0b5e027839e856f0ed49a541bd86262a34140806916a60c2c5888cfb27820e7c993910b0b1e1c84595411187fa0c5c3168c5c80d30c5459b8b4d008e313c5ab404b876e4b9a023c047169a2cdc02792ef073d011e3278b36802750c415b813100261aec18a8047022204e446f830f062e392c26982d7009603946d5839300d236a449d81bd06a10b5e7c58b2f058a0e9c07142b78d7604c418a8013008e044409c939523e6546c20b957d1cda4fa47c580110bba084c16b4111802604c425540e3a69602de64e8b37192638ec5f94013861e1ab426083170026012c55c80e501c6123405b84ed272a028c3308ead12a64ca2009c111056e546c0988047061e28248f984170aaa392c457800f0026176c15c8c570d6e1af4512896d09a10ade2348111835a0c3c0888449014619840f48e4b2652134c2ed83350d764c840988317061e0c541cf82b705b64ca42ef85dd0bb6392c023834f06ce4ac45e382b91b0e3e2a1b3c05d12fe0d4c53e9193236a015ca2d4335850a473c2164111a8622ef2023c317061e0c540238335298e060435b86bd08ae556c6b28eb5099a06a4392957d2a3602cc194834914ee04447c543358576060446281d0856f2b8c64e8c0d01a21f441da8d28808f392c023845c826304c46ba82b708d21d2c990856b08da115c224872902720cd41b39057232a3cec02b93450cf90d9e74782e91f990cd633690a7217e3bcc9a291ba85df4d9453d81b314d10adea4b82b714120adcabe8ab92a36060420b91f30bba177c008801305de0d1419a832905af0b5c75f4335868a0cd41098ebe85df32f41a483a705de1f4c3ed8cc526323212177c349197a25cc43a87290856279c4b4870908064bbc64242b7a92e55f43a5426f92ae0ba43fc4021804202ec408424f80861abc1bf874f05f906f66d588b11b5102962ed85e5056e375a032c7ad066e0d9a01dc4c7129100be01d8c351dda00bc7af402d827600542b580a508ee071cab482c10736018401686731472138a016c2c10ad6029423b813b2ad200541cd93232b82019c03282ef038e00b40ee89fd10a217d44cb8c7110b60cc4a3686de814b54e416082bb014a4a2c2b5833b0dfe1bdc19e813b002a093c17785f5037a097408484c9021e0e841688678837b1bfc09d80150dee029412782ef0bea15ac19e84d10cee3e12052c56b02760054127802d00ce131426684632b8602943a681c3037a146422a8ef704dd018e0de80628ad746fc3518037141200e6a39803d1a3900de01c8f5f006e3fda29dc84710d214ca293c3bd1a65142e059928b12961d22284c71b105d096600c800f11b604bc705825889d31fcc440956101aa103a0ddc1bb2789133e17c84f32709124637e8dfb1311121e90c8415099e13a2240d2190cee258a22dc4b9073d0bf626192c90176085411089470056100417e80d888b356f4177417982f224d2226c07f0fba138a225d31b05ce2cf2030c06700c1111e3978892887b3d2c58f4319973e0dd20c4c25304c647440c4429b8cba399a130c55f027304e478a924524c229e209cca790632451c09c952f14f244ac09b908705360b9c88f837f1bee380402041398632451c6ba829b225629e421e913b017a0c648a3865d0c9a1aec09c92992b3636d4186830b088e12cc20a80e5228a07e42d98df70fbe0982223c449147910f6224843d088e44aa21ec3191aea451a18ccd8f21a604e418c843d14f2) (ReplayFast.packedGroup 6 0x1c2c39942838f9a1a4c35988f91ca5012e35d865d09c6192c141804b067a0e1a141c65d0e721cfc0f580f70a15012e025864b058204dc4a582ee809700ac25383130c660c3426e86fd00961a1c5a0404b8dfa0a0c0258db31631012e02585a7008d137659f86fd268e2dc2253c65d09c507a60f5813881c31a4c07880e0828f04dc7404073821e3b02015c6bb18d611ac03984dd03d600ac1609265279607a4326830b030601fc00a860d2592566c72f81472796060c253810306a6389c74244a783060cf424185ba828f25fc946407389ba07ac32e81e90c1a01cc0c184a7067a16f487f407399e600ae0a386f909ba06140be81eb0582386c03f80150a1a0af4a4681070c3e01cc015414789ba0cf430684dd0cba07ac0f48183028e129e2c7870329361b3c2c484a6828f137432e853d057a0b0422481ad028e1c8c26e41479e4a435c0a390928a7b07ac0f481830c1a1c0c9508a6a89bb07ac33044cf9b52522459744bfa936150a24fc0e504dd100e0728b2e85c30b841f14223844601020f5c47503d601fc39e41eb88ea138c23a81eb0c4a13721f6c5d70e3d0f369df81fe863b2c0435d865b060f11d409c429396762cb41d58afe84f3075c11cc6890205075e11c8cab0fa2075c5e583b505262ba4aa587a08473075c5e5829315d2034413981030b520c2c2a5814883f3194cae441d784f22d841498ae9063a32ac13f81d703f2340a0ebc3070526090c11c83e50c9e075c11b4307852609e45b0828503060c1c681831d1956193c9a583a70752072c63e8237278e4c3c0ce884514063682183c23905262ba413c8b61050207e60fc858f0f86172446e887d059d09e61498ae904f206b418e8cab0d4632ac0818d03037a369446e41f983f208e618e8caa83f30a4c574828103060a143e8810303f233f42c985c911ba21f411c83eb1a0508e61498ae9060e4cbc63e41f98206060c14281ef04720f340fc8d02879b0e9c48241f982060f340f781f917960fb463e43cd8206100c5e583cd2bb9100e2d48cf3115a32aa1f6c5a905262ba40698ca3075633cc65543cd874e0f349a58caa870b28449e2431d85262ba408180d506160524078831d1a060a041c1c7c30b4e505218eccbf05270e0c681831319560c741498102863b0c741898caa863b01fc1f2831c870701fc5b08a17062632ac1c189c506e617ec68043838626193c655431d870a271213dc65d1455075e0eb827b05da2ab45748b6104f20fb4655831d1796013c1c191490ad2340218ecb61063a31f42018fa119f10c761f68cab076a506c43d882506390fb6185827b829209ec6558cfb03be4a245e58c7d15d203c41d7853b103e0c7675b810284f70f9418d807f16c2285c1f389f71a020dcc3e5827b02920fb443988470272157c2ac84d51cea584467a41d799e632ac15f8d010f9601fc574819d06363b5c6f592d90f6e0d9c3da831d18fa0ea4997887310d2226c67e8cf11796075ca348c27058a163c9c994248807100c0ef832900fe3b5c96c44039d760f145b081df1956096c6a28d0106e61f2c194833f02ca05ca0ebc1d703b63aec63e438596c22ab41898cab06e63404201849f070a2f2a24fcb6106e6340413d8a170bea013c63e8d0307520b1c1678873108e21a4178907d054a0c74b09440396c20c4c65583731a0209ec5568a1704920e145e585f5009e31f468183a9058e1d64a0f82ce870b1c6c1898cab142e100c15e86530c96584c49c831d0652340c1c28c7c88072d8413d89f91a060b3c43d88d928110e0e38d8a17055e499c6f6961304c60c741948c7d07520f6c4fb94251a060b141c182ce87b737f41ce43d38d7618cc65583d315a22ab4349807f12462cea1e9c1130d7632ac31984e309be0f4c2308475057a197409c92a3046e052425f86948773019c24f436d8ec21d7c78242438112138a0e6c3331a15040e0e68c950206193a0e6c1cd19be0c2c189814924862b820e6c103062a193c64a4103839a3254081831519bd040e0e68c95020601fc570830b0292090c67d8483073e0f048858c7484871ab439b4103839a32540818cbd008e0c4c57082790486338432e87db0d6a336c0c99545073e2a842e0910b27560f6c3438c751006075c6718847274e2fe2121c1cd192a0c4c57080470d5a0dc4624830b03be052463a8e4f221633ec1cf41cd87ca0adc1cf81cd009e0ee467141cd820632f405181cb03060a1442289b68207073466f87cd0486011c70b88d71012040c1b68ae10bfa03c42e0436d8626040e0e68cdf0f9a090c0238e1711ae23ec2248c950c0e040c5708aad0b0e18cc26787368207073466f8243008e181c64a864f06da312438d8bc9074e1f3470b88d71012235440c827d00fa35442fe81030196092c0a481b72a1e1ddc6f64243839a112463541cd84860c5420181cd08060c5c570830f029203c418a8c950fa2231c044839e88070c5464a831715c233843e58403289e4d2c46e887d265e543c0888c748807338c18a8c9507730edc5e44243862a325418b8ae1008e09e403e8c3b19c20c3c0a488cb1012202c43c8243059e31d467183b90a7a31221dcc6bb0e361a620e6cce3192a1ca45e48e7d077205ec20140c78306073205fc0bf018e134236fc4e31e7e15f236ac1c914060022357c12f0d5d1b462d780d120cd016e0c1805a866b))))) (q (q (q (ReplayFast.packedGroup 6 0x5940958313074e085c0c58024843b15340d4818703120c4c03f8317043a135409b8011034f3a0490c8a7a8313062c0b28137062601fc0238b4f11be06e40128819074e21dc46a81892292163c4928c9c81ef061c0c58165025604dc189801100fe155c29b81a9144a069c0c483a701ee38dc0124245868a084c52989b4847726a44e642078dfa0e6a008cd75002211a4103823b05b600446ba8469048a0ba409b8fe4848b0044103813b08d208ec12782451e79093e008846908ae081c11d81132a0a465c122c72f027108ee008820708d235d418b874b062604dc597823b074e14fa11dcb2f0d120e9c5e64207840e09141e7823a848b00442348137048a0e9c5974245826e4c840088469048a093c532839f02da040a127c207026e004423484d5165e1e247158f8b097212b490c8fd2848b0c4c03f8047062e4d2c3448b3e840f081c11dc137002211a459742198e32124a103c3a70626041618b868080230414186813723e6105c00885dd0489041603f81050aad081675f892b26ca1ba455d4105861a041409d8d7504090416abe8181144a04146ba807f249206a462b81610dba157c282887509a215fc2834205882e47cc2ed8eb883df3eb4174808a83d717a42f041e994f60e3c94c402580fe0c5c0238b4f0372206443b887f004a326a07bc137050e060c2ab84f301ee08ec8e881ef1df503de07b812b026e04ec0c1821704da07a207bc0f72c4a0784a8d812b06260a1c06c81370306157c27987450b86031411d83a706d207ac0818bad0b4615aa0f5c313072a04dc09d8c6883d3546c017811303060cf42ab855f0a4a25cc43a8b552c4a105421341a7830608c410c855f0aae14dc0d385b50dfa1f4c2e58ab1070e4a64b1241a78432060c2ab85370462130c13684fb0936069a0f0c183009d04be097824e83a70c5c5eb83b5197106ae35d843681f7501c060c1c3008a071c03f80150182132446640958d7a1f7a042c02b010a11d461940858d76366c27140838cee0c8a029c233045e0cfa025c6591eb500ae0e9846b089203ec160804b0d7621c415e81eb027200ac04a820721be020c84f90a720ca180c0d580850cda3ffc8f181e1250a283425490b700a63c7485741aba0ca0cec83d80532be619141ad90b68107074c22481eb058211ac09c802b0d76012c15e887101f60254103803321be081441c87fb0106044c0d5948d058207ac02586bb057a04e443880fb03a61124235802b012a07a4103c2e71de507a618681eb00961aec15e813910e2074c224846b0056437c0f4906521ba182c6ab82e90cfa12a47bd900907aa43820f4c04b0d760af443881eb21be0bb4160813903a6112423581e9010a478c15588b70b9e429c33e903e810b1fcc41982050cda427c01a808483d3012c35d82bd10e207ac86f830d05da04e40e9844908d600ac19d81e91086478c4448833040a427c3c88e231ecd08160198d0683d30a9c45b834d22310256791915521be180c84885190cfa04dc71183e2805707ac0e9846b089203ec0d582c100961aec43882bd00563c8c86a915522b6459486f84b30c06377c26c87f0805707ac09c81d3089203ec0d5802b00961aec43882bd0c6607a4027809528ae491c0ab8523046e169472b8e532326439c349886a812b03ec0e981e9277e07ac09c802b009e11ac22481ab0582012c35d8871057a081c102833b06ca02541d78522840b04e419f87a90409081e1e98c7f06e60a4a0f4c1eb01f62cbc0f580fb058204cc6d441d383a607ac09c804b0d76183495383f301f6130c0d5802b058221c415e83e907420cfc0f48a5b168a39d42818207040b56fc4e38d970c0a437c33e41e980961aec30692a701f6130c1f983e9074207ac09c802b009e074c693861503560b0443882bd03d20d2c1028207a3d62cba102c39924f23814683883323c6514c5028f2f281e43720f4c523046e081c8f5927911ca271c102944d2305074e0f5813900961aec30683f301f6130c0d5802b058221c415e81f50676375c52d81d311c903ee02586bb07da012c35d82bd01f639d40d5802b03d604e40ab846b10e2237c0f4813701ca137ca4683c31c0d07a61d3934b10561e24342898481f703ec23586bb03d607a426f8137130e3e2a0f4c0fb035619341d3802b09aa00544f1934b00960ce40d586bb10e20af4370863303d232dc729869317f61a1437a869519760b342e841e98e661c14385870d06ca30da07dc3a703561aec025802b0dc218cc0f484d513c603ec9a5879f0e6632720f4c6330056012c35d81ab074e07a42358449058207ac23d830d026e3e2c9a582c5016d11ee1d386e113c611ec253833d1bd111ee4f1847b0d22394a23dd34b194a54d456743ed88f60fa20d5c4dd0626005402586bb10e207ac30684bf0a86152c1f683130056142c7c28d4b091a06ac6b5450b8a7a2bdc285454b867a150e26e8313002a012c35d88710c1a07ac25f84dd0096183467f853d07da0c2c189802b0d7607ac2ec89a3079203947c5453d89ba0c2c025860d077a1c0c2f686cf0da635fa285c30b06261aec26f84dd009621c405f85e289bb0c2c189801500961aec438860d09ba0f04955825104aa137cac4929d0da6566c6b044dd83d60c2c1e584ce87db0fb41e583ed19f60c4c07281eb165d0fb6306804b057a0fb2253cb6f16d2) (ReplayFast.packedGroup 6 0x2eda0fdc07f02f6090c6378e6319a5034e1da93fd00fe2b6c0698d2918060f94102807f15b64ff40fd824903ae16b461341fb80fe2b6c0fd8cc084af076c1d985af0f86034499c424f84ea16c2056c759015908760329458842f0f0c923420580ca0c342714065831201941028217049e0c3c5f88281033a0c5c2b2934b11ae0874404807502420474075835f0c6d093e10b8189040a067418b80f1049e09fc12b807523ae099640488d70ac9095e10b80f1062e01941028189033a093c10e934a849f38d414085cd11ae2024090811f00ea38c44c9421d833a38c465989551d761eea10bc31703122b2c9a588cf076e0ed45628adf0ea22a6a102c205191e0c5c5658e6d061e287c4a742059cda0c3c4a78317151638d406a84a080cb019473680651c6a0624766894f062e081454584a100ca0c5c10280d51515081618b8acb191e06247668065129e287c7364065831238d4032831715963b345f880f103ea2e8410296190b523212102c317132501961028189042e08740fa87250d7a1adc059806514ba093a032c6b70e4a1af405981f51d9a0194127cabd0ec6030e4aa934a80cb06b41ef81a90e4a13140c0852f099a0194963805d12fe16649468f511f8e545408140658166215403280c31f0908761028189062e07d43928e750d76470c5e392351dca132c262951b0d7a1b7c4ce928d14ea27bc450421783120c5c0fa80e4840b3a640c441f59cea06a40c187aa831307d40c48a5b00fe08145dc8183079e17c4316833e840b081452d807f1282062471a8a72840b07d40c48a5b0b1e081469a8bb8840b30fc2d6823683eb25f40e9c189187e06fe1db8904831306245f8830f18d6296a0c5c16f02d603b407787e48313296c03f894101e206240c5828112fa30fc0c7c0d50705062652d807f128203c46478ba1031238d4b0c85a5046d062e52d807f128203c41e783550eaa032c2c787a68313264c068874082ff060c1c64179830648920a9c6170c32436a0a3c467016614d41dc413d86820d1462883d082773be42ce4137802a0394549844f0b3904ae54388df09fa4782094c30f298d044e2ff86c4820b15bc97e40f78c1205e2071c0f70cba038a07bc0e30aa61d2c3088e0c81c703dc071874b03ea184420e81d081c703dc307823f01c503de6ba807f141247f4abe800f09c622cc16140e383a211cc4b040c9831a063c3f540b18a622532012c951213d004673a8503280a4aa2000c0010626009418b80110162259c2c640b18022032400083130c6100460648105004a01fc18994570022193c2fb861c80230c341898317020a0324327807f01620004acd8c9b0abe0042064c1050626009403f8317019203dc4cf934b196e31945d58b3f03b6215c0eb40c9861a041418980c9069615d2064c0c901ee041405882c5004a01fc18994570252038c08941299d46234442386930506541c17a82f3173a03e404f934b06ee2102064c105000201fc18980c881ef0414000807f0abe03dc1e2817e820b02c407b8491074e04143258153141e1c5432992cb0e0a01fc0008a3f07ce02dc012831328ae4d2c008807f062e326c64b80472c4e312c6dd4011802204dc8b9411396162f941b98bec81c71f344678b792b8a2fca058c13701ee02c40a98f8a816302c409b83130aea29ea058c0f707ce02c405bc4bd13ed02c609b8001144a12ec07b83e7002204ec08980b1016d03263448e6c816f27bc01782c3040a56746b288a10cf21e6a058c07f1d5e197a000c00108ea02c409b8f8a8163135416280010cba0c4c07b802500fe02dc2ba830d016211d426a8025002200ac4c3937f291204a410940b7860e000626a801100fe0c4c09b830d020a03241629219028e135490c82c50276004422480f7004a01fc089857501624a3420684951b5e00044e885b726b6352416840b1873e011c07180b71a920dcc05888ac8193095c082830d027a04ac09b831309aa03dc012807f0c4e15d415985290192038c5cc8c60819304142ba84d5089203dc1f380110276044c7c2936520da2aec0648daf031212cc0c541898af606fc46140c99f0a0004a828a6912560cdc0644147828e193c05b410581ee054c9c240e39732038a07fcc6101c503de1898025062e03dc07f93470dd503fe18b81d3269632e207bc025062e1a24375839f083e22b2012c07f004a013c132802500fe013c189831701fe03dc0828189042e29b410e86eb07521a2c641421d80fe00940278313020a1a24536418981ee05fe09b8b2e81ff0c5c14583730dd503de1d3831300fe00940278104804b189c0088137061a566c74083130272062401283a70209009609b828700fe13c440d817f030e03fc07b821d004a15620c4c137050e01fc1e7815309e2206c0bf818701fe15640d48188842f04ac09b828702a64a6ca16826b01ee16d426a854d17a5054e0a982570dfa1f4c1f3859b00fe192c329836d1cba0a84311834482a7054c37e829d07ce0db42cd415393f20a743e983e70dfa04ec03f813d061a0be41b6930102a6147c21687150715062e7b484b72141054e1e78988804b04dc09e8025285a01fc023854d08ea04ec1778af7061a0b0c53789a30a020fd46904025862601fc18b854d004a013c1868153074e1a020a9c18709aa04f409b807f070e206c0a985b517a6370a012c1370dda)) (q (ReplayFast.packedGroup 6 0x544435e81470efe2c943e0806500ba544435e84cd088610643814061808a0c3c19e833900520c5c00a825f00c207040e486d507ba14040b185dd00cd018635d8045061e287418a802d00ca016c19e8009290608dc4d595bf2a2202742be4009808a00ec0148317002a01840048339067a29a453281c1039214842028a0307ea026418795d70d360b4448d85dd13a6019e1e2949a8013018402d803b001209b45344009807600a418b8015038e018c0e1817d0012280c7c5406185d2016c01d82bb0d7600b401481ad0d5a25143ff883523ea01847be81eb00ce3dec0e494751eea39bc0f28f7702ce3de2033c1651efe22e439780f71ef1018635d803b128a00b401e805b008a0e9c01486ad00d618642f3806106723f9c32381c103920dfc1c484c1015d01860d687ff1066478c42688390d7220dc431883523ea1ab430c863d0e6201840b283451f3a51d4033406b8d7600ec02d804500522aec035837f071213043e08fe480d71aec01d8945005a1ffc41b886310721ae4419884d007a059402283a7005206b41a2948300ce3e7c7e48143022e0d341bc8a0506320c82033c7ff106a47d441b886310721ae4419884d23c606b435686190c7a1cc40308f9d1f2e072473781e51f32059c7cd4061807a050c08b834d0552027c190837501f214ec439824e80bb3e2ca3a89ec80b70aec014819d26c20d0c3da836700b6130494c869e80b70aec014803b03ee3e2a022c03b1f0a00a418b8015061e01140e081c90daa280c28081f1065e56da022cb2f00774e5401d804305761aec0148317002a01149b092d92ace04b43098339008a0aec01486bb062a00b40ce824100ca0d0c0fb8570808b0c5c072804504b20c5c512869d107e000c35e83cf1a961c2418b8da1130204dc61e8a46808b00ec18b883f067e0d2436980450f5a50a46ca404580060c5c41f8349067e00ec01483170c5a0a140218015163e21b46d481c112d61554728806b02b900ee02183171b5500b618b802d130204e2016c029005a072409c402d944a1a740168029062e005401d804500821aec18a809914f602fca18861f00b61324740839f14ae544c10183e080b713440578a7b14961052022c045005100ee014803b008b071c09c403b805a00a453d804506a2179402d825b04c600ea02dca032bad01165128029062e00540cf843b039e1b549f48de5090e3a040f981030b6e088a016c029013200b40338a2500520c5c00a885f099a00ee3e08138805b00a41428183144a04e40e08a7b0d3a00b411e8e9509021342016c69d017e00b4087942d05a100b605781e909a100a600b8317061e0aec18a86bb1b4601d401681c50052019401d8e75008a15747c595d70bca36c44d582e91ddd011603a8317062a0c3c00b802d005200ec0e282bb1b4639642af8a3702ee3e2a01dc3a713c6152454380f11922200c404884711ae21e4a0d87430b9a1e6404682f5078a0b1c633402d802e24dc18b8e388053098400bc6bb000f50c4512803b000e005c0e081c9005216dc016849912c500b618b87d91e7e005c01d8007005216dc2de876307ea02cc2158147038e2894268825d0c26017445c8b8a805300ec00b81c9000e1f645128317048605ec44787c10992043c01487470c260ab45c54029944a0c5c01d8017000e090c44787c1099a16d479f801507ea1dac15d8d90802f001c01d87d9062e3cfc5128a210e961c6cae180171df21344030817b050a25c42c58199062e090c00a85b50666002200bc74b1b4e060c9e58016800f00ec18b8f3f144a00540148a212b86001c04780c109a20424626400780522884ae183170fb23cfc512803b1df21344001805b2516001c3a58015061e0264047959b01f6005449e86da805300a401d8003062e3cfc0e381c10aa20724081830f0b7e280c16a882918a617b41fa8edc80530c5401d81ad0fb2000c18b8f3f144a1ca401481c7038215440e4802d09921f040228393018a1eb439d8cc90e0e1e2c48185851c8a107c7a88fc71fd63f7401f8512808b289426484c5096a258c3e78243111d00b600187290d5a10340168daf0226185430c861706a20aec0a984b71eed00a601d83171e7e289400a8a212b86011405f80a103ba483426882d5041600a43e741dda53205ec03040a1800639049464045a5161f64003874b1b4e00ec00183171e7e289402280a1105503ee07d849903b903ee510874b0d9a369c27f40a19442570c18b87d91e7e289401d8ef909a24a2c003874b057e0054030817b050a25c42c581992b82266424e800880c316dc2b98017a5161f64003874b062e00542db8849002e16f2022c015030601149e580a100c24a3433c8d711a99028604780fa8077000c01d8f8b062e000c6d1830f062a00ec6fa874b008e2cbc7c583a7067a0b449c28527285a4d2c0818a75073e125c566403b8fb2000c5128317005a1bec18782bb1b463cfc39486ad00760a0c746828720da07ac55d80a10c32051c31e897311e2021c44485bf08250a1e168882907ea084a050c6ad20da24ac05081ea85071ab4315806720da24ac0f580a1157500ee18b82bb1b461f6400183171e7e0054ae089e7144a1cec1fa94f30aae079c352803b251909d619e8a6884db0c3c122c245069109ae09782c284d30bec13442058a3624d4a5c88370d1624b20fdc1fb056e) (q (ReplayFast.packedGroup 6 0x4578409d80022aca04cc001151102460008ad4811f000454f408d80022a92044c00109bd021e0008acc8103000456b407f80022b9203cc00115a50056000801480770124a2e40299cea09042ae401f84de0004246801f00522cd200fc01f07c63c8c55c803b1e35007e03c801f1dd500ee79284b3007501e602684751e45013635d8050807b001c026401f87c600f401682a3107222242ff80791e363c8c1a48087003e103c20885111e42056c4184079a9460d2200bc017069d01b60d6816d05ad01aeab6800900d6000c1178229062e01b45a8804f00f204e2036c00900d6392c18b8d4b02221f541879489046608bc11484d30c4201b40078583276613dc7a5834680db013c245406b862e276c07283cd18e61d9418794d1001201ac2454065927e3862007c19d001238c2003c00f000e0f94032864e8037422c6ab912e801f0c541878bf1062e2b2c0038c85143e323a003c317062a01fc0038acb190a32241408562800f1ab451783150d76006c06180030d6e28940078007058655f49a583a718721bfc643808100da1bb2040c0030d76001c1d38c390fb235ec2fa842b056a1dec63c81e713e61274946406d876e2d2a00dc6fd001f1aec3a587d913ce1d1c00186ad145e1c5443a8973220e0c3c51280071c96147c6b2800f0036043403684d123e60374718959b0c26020442887cf0ad502062c786bb040e288a03fc30f17fe0c3c03f8c0701122dec18a845317e101fe187831517e20edc4828bfe80bb16940a4404d8102017403f8adb009a075c048808f176d017602e804d027213cc040808d19a60f2c04282f8811b01745a3808101222edc0eb87c3041a48dc1d981910a810206040805d83ae01740468bb701324bbc646409980ba01343ed809919a60f2c37e80850621026602687db168e075c0468bb702da169413e8c4111a620849748c6f077a0a3c56d83bb0da10236026954503ae013c66985a3009a28bc6468e6b25ce0eb42fa8c6e80bb0134046805d01235514026408d80fe2b6c02681d7176e0234047ccf31cc2334c12b8c6e811b013402ec1fb191901360478cd100ba32343e5808d176e075c5a3821d02da1f1c0b98041199e06446218fa1249231bca75833706760eac053804d223a1454891408f811a2edc02e8c8d01a6330202ec08f011a2edc66881d700ba2d1c0b683711886077c7388c6e80bb075c668808d176e345446b880911a62084468884704ee16945168a3100fe2b6c6798cd30dce1b5c63781df18861c3496b830b0c7e300c1dd805d01e250dc108814103b204643ce86630ea617e40b793f11231023e0478cd3139204e2047ccd103ae1b9c0468bb704ee2c1c09c86d71c521c142af8c6f177e310a046ccd103ae023403f8adb050202440408cfb011e334c7148c42812302646698cfb0122062204cc1d719a2023403f8adb0b4602641d388a725ce1d6464683bf18dd02660468091089a074a048c08d011f0a140c1819d039e53140fb408d99a2075c5a3808d19a61b9c130821d06e2310c0ef8d3718dd023602782608103193c64640798486157a035c04f03c24b0a02eccd3176e0eec02e406780560b0a031c08106521402030c7d3132e2b741b6910708ca277a02ecbb70b3e334a02dcc0507e90116848804515723d72022c0cb0302000423493232afa011451284e31e7e569c35e908f14fe128c74f40458196424c11e8bb108b500fe9a98c5314de4e72016c02d224100ee28b8102805b112c8b3805b007645a401683e3212a01148ac89b3007e355c8b58087003d00ee01683e300b601148ac85170075016e0229159005a0f8c25b84b3081a3ef48b4909522ce056c44b916314823c9a01dc04500764562028c00109c501168b38ab908d2000402291f3295a138c03c801322c6128c2064045a2d200b41f18fbd040208f422d402d889600b43ca403f8a3600eea5c9094805b42540978f2700660004964802904420854028866b21b242543029121107a00b4419911523c621341a682a7029a0bb41be9488805b112c00080bb0092251c9648221042a19ac135402980920bf2004c009057658c418b801500ea00140148e75007600b40278a87011a1fdc2698170805b153c016403b800a00e623b8138805b060c048813a8053001405180090ab204e4027800500120aecb18831700ea134c0148217005a29b418780fe805b0c5c4f1807509fa173401688d70c761a82016c4fd0b9a168446e91e110fa262c8ea868b15ad00a646f82c90b4204aa004c2bb0e52005c224865709a6000c23b846308da1d2c5978009067a00e2004c6ad1f16049424489870d7e044c84f4005805200b40e386bb0076011400481c91576070418b8015061e14040028212805b1aec01d8489001300fc004801700ba00ec0168029062a023c187805b048a0c5c00a80630386280c1ee82370246177411f81ee807f00ec7c5800980ba00ec0308647007600a40e393e900c241b4534802d00121cbc01d805d00524fa403086bb199206b4356803f0a36144c033923908aa221c44188e923ea1b8c3774067912627b4704843f1b5d018601481c700ba0c3c02d824480bb1aec003806100b9001650e825f0382072436a852107ba140463683f50bba0e24002405d80ba00ec7c5405d8d7601140148099011e0c5401d802d062e005400b806500ba) (ReplayFast.packedGroup 6 0x325c0a5843109c219fc71e40c982ee149464d8c9d010e0134140804f028e18e40238e1911ba23440068115019a01ec03b820117e61f342248a071416324c21a80cf28aa091c1268191031a032461887e107f20abc74e820b21b5033e0268c93086a149404380cd008e01ec03b8449140e282c0bd8469020605a43f587e107f220e410594e3213100360278087008e01ec03b820117e6326c3e6804d08920a045038a0b029e32740a1875d028e092c0768c930c6a18e4a2a817b028a149421a8469020605a400680cf07f2222c74b95af18620abc86d4145808e013464e8e1911aa23042248a071416296464b88fd028a052a0bdc04f0271053e64d87cd010e0a042e6814311ba092400a4131810e0e7c068804719361f340e4814311a6092441081a7010e0e7c06893df020503d603a8c9b0f9a021c0268449140e282c0d680f5193a1a1c64f80b5073e034408185a50286031e0c58928816b013404380c7050a060c64b88452a7a1c2c61888d5032e230429584e519e2326405a810281eb021c026860103961bf41cf8335193d01360288c85010e053c0268c9f01ea0cd41cf40f5829e021c64280030fb21aec004819300fa011c0bd8285057e30e409882c30bde03d20c9c14f061e2fcc0438c85009a327c3e1828128ce475a0a7c051010e321464e84f911ae2024140814f00ea0c3c5f980f1023e032c35d88d1108e004c72582a505e20b141bd414f810e327427c88d710120a0409080f117e60c3c028406d810e0a047518f0b0b8e326c64f858f0dfa22d43b18590802b02240288449008e068c64b81930e52021c1408c9b1d4623544608a0714160054210852d0f3e1c3c3888e530bf219fc9f7401584022fcc354810f0976197400a9425055e02fc284809b1e55005622480470346325c0c980870502326c75188d51182234440e885d040230c410793710e264fcc43580ef01da0d5c1ac814f0d9604c40818015036e01b472340158cba112464d87cd140e282c043807500f611f43f5800d002a214c44a8c9f064e10bc30d94648347011c1008bf3010e0a0410e80f319261aa402885f30346197421a854d026230cc23e81cd043108769f99277186103269f987ef09ea032442142019936490c04341f3873e069e2d28102833f0f3c068839e82ef12ec044414791fe3a8c3cf82d8826b16cc0bc404d8dfa013400b874a809b112402640e38dfa080200bc135002e014205bc147174d005e37e821d09220f143e9806b000e07cc35d8005016e0a5488380e30586005c1348a80826b12442a983cb079e0f140a9813504f2197437e829b0aa61534224806b09a60c3c23b84690206268c0d38647005e41b42238aba826b04d400ac17709220f3c2db865d05f21c5c37e8875078a153422f8469011227bc0cf8849093200542bb920d1b8504d624883cb0aa60f3c0a983c50a9a1bf432b84d313f211dc23481352a6e0be418789ef1c961c5c38a842d134615ec527413593f201ac24883cb079e054c37e87d30f5a1e043b186d904760d4c09a41778dfa1f4c3c58177073500060f3800084af03443e68928849f0c5413c41fb9df207ea122c98321ed02b61d980ac84872e4c26b423f88c2241a11ec183258501ce354807281bb123c06e42358e120d22105c03509d101a613b806883f7066c0fd41e9875e14ea0dcc1e9124106d609f820b1299065635e8234826b3a9409a882d0c82143c6584143abea588209dc597268102c60b080b0826f19a430b89bc81f322ec02740f782c602ba022c045211900feacd803e81eb359474882691c25017e70c88d5122221643e4837103223acc02f81b528a90166071847c80630164018823e80b30204062823d074e37ca018c0c5047a0e9c43e803110fe0202018c3c9011a0ef409581db018a08f4061885d032a09dc01880fb051a21bc42583a7062a0c2c04f81170d8217dc1638533111a03e402c80a301ee3c04413816f01e900c6061881d10ba031411e943f03225114759827d037201541e48031028602341de812b03b64fcc07ac13b026e0c2c18a8117013e03d42fb8eb0847b030c1b78081047a08fe06183c9011a237468a80f6847b0ef409583c9011a076c18a809f074e08f41858116847b21bc42582c729c22232030c51121c63bc48c74015802a0182000c0010d4d04f600a813c8453000424f42238002100a10ec01506d9084e00a85d0841b00042ec420b80023fba0d2c0150349081e000862c840700045414201802a2b720fdc01509b502a600080a883ef005462841f3802a30b20f8c0150a1907ae0008ed683d3000422e41e7800233da0f2c0011c2907760008cbe83b3000463841d38002278a0e7c0011ad507260008a84838f00546eb41c5802a1da20e1c0010919070600a871c833f00543de41998002262a0c4c01510c105de00a864882e70054427417180022a1a0b3c00128c503a600a80e882c70054328415d80020c6a0a9c001052105360008a9082830004554413b8002257209bc00112b104be0008ac6825b0004561412b80022b22091c001152d04660008aa6822f000455b411380022aba086c001155504260008ae681ff000456740fb80022a5207cc00115bd03de0008aec81cb000456840dd80022b8a069c001156903160008ac08187000457940c180022a62053c001154502860008aee813f)))) (q (q (ReplayFast.packedGroup 6 0xbd43cc96190b42328200dc315001a001c00780ff01aa0c3c5fa80f12c4220144108013194e2e942d48eb72c32318c3e480db1949004e18a8007061e003c5fa80ff01e2003406a81670705003e18a800f001a006c40488d7061e0c5408680d5050203cc1c18bfd061e0c540868013092213e45fd4013879e0c3c18a810d05022de42d485c6801f006c40188a5108e0c5400680070d2e03f417a8e43276e0b1423f8a25005a003c0e980a3002500b600382a5144a202446b8315001a1aec140802d12420024161402d89d6298c2e3401b862a00340038a250a8a003c5e881d30012072c009809111a21f242e292170b26020403c806b0269003e18a800f0146004c46881bd010217343e485df0121004e1878315021a211c01f8e42801f0c5404c830f062a043407e86970d6e1af40078e1911a2211c452950905ea344c9db812d058a01e423f93531ada106c9ba8a33185202c47c5400f861e0c5408680fd0892002c356864311d6480c8f1800f11a2211c45295091c86344c9bd93b7025a01e43f68a0d08fe1dbc1ec400f862a1474072400780ca00b401e84d3000e1aec18786b7062a002c00280710036003c040804102222f4406080d70b52004c1148c5d08a255f47af82e700990106acd84d314ee0b4c16891730bca07fc00c8409017d00fe1528e4a801f0c5418786bb09a6001c01e802d00ca01c4002801b062a0c3c2698007007a00b4032800500e201ecacd800f0b1e298c01f8a7702221ec2007c28109a6001c18a86bb061e00f40168065000a01c403d80d50d6e1af42e388d311ae208440493ab023a047c03e80eb04922c34268800f16f23adca308be5074e1d941c08041165d01ee06a8bfd01e20a04b10880911ae171c2c78baf0b2a00fc0bc936500fa2d02038c06b000602045fe8a1f1975003e035830f0d7a060c142800f187205fc725819b0f02331a032c07100ca00f4327934b0aca234446e884710fa01ec03580031242030ca99836f01f6003c062407b874e021c17583a709a6001c18786b7001600141378f85165e392c22882c52b360a9417880eb00f5021e01e84d3061e045c091800500d901c63e8802d007a134c003830f0d6e002c06a8d5100e21144327934b1b5a0e9c07580f100ee3e14597959b00f713440c087e880ef01ac001892118462c641b7800f17c501c63e8838480db078407c406588a600b2026c4d3000a248400386bb061e1adc35e837b12be26444fa8a1d032a010629a80b680370dec00d8ebe805b00b41cf8315056e0032016c315061e134c003803d008200b40078e4b298e01b2020c00d008e193c9a583b5073e013c03f8e2d181d00f618a868b001a1f1401e81d3008e0b3c43d88d91c2d00f6345802d062a00342698007061e392c0368129001e4ddc1cf402d89a6001200dc1811f15004e7df83a725ce3aa41e2812c801700b4356801b007a004c725800b0d761034020959d009a27d2020c02d00161aec1338432805b1aec005840d0026392c06589fa8037006c005806f0099006e269800b0d76103490c86bb1575002e00580138026001c23b86bb00122484244401388920012005c01b0892289434e86bb062a0c3c00d80130082002c7268e91017e019417382d1078600b2005c0470892392c009812900e218bc22284cd0e4a06a40ca807700f6073c00583ff05c2122c0d989ba80f7112c50e8aba80ef054c49080af0cea0dea020c30f00360104036c69d0d76004c7488065030622bc26882df2b360b92032c92114e1010635d830f062a006c2248e4b002604a4038862f088a3ad40fa87252ada065402089ef01d10106093844a8037006c00986bb00823dac6ab8fc880830c54006830f0036392c00986bb1af200bc35d86fb054a1ab4174840f11022214171920511ea41dcacd90b30cca0104a7c868d0eae112c3e28a1d032a1c1417b96370225006e725830f062a01ac00681c31242001c26982a500261aec00186bd0d6e01b400d800d09a6004c35d806506e6003c023406d81ba3362032c2b911be176c9688183050a06d411b8917117d013649080090d761ab4026803d00ca10341338e2480cb1ab4026803d1242002418786bb15721034acd8e4c809b1aec490800905860c3c026840d0d7a134c0e187e71ce6375492f8195198e01242f6853906ba06e419f404d88fa099c206401d9aea3a0453d8f5b00563ecc30487f51ee21bb4341880f1f261b0c00e8d751f490076433823f106600747d3401f803e3c445808dc71451010625880aa803f01045808ee905ce007cac88a288083101c0208f111dd22c041738a29003e019417d948907123c341028a051e32013478b4065863a0b0a026cee905ce007c3c481331451005633581f6801b021c026800d09a6324c00a88d710124f54468884700ca0b8c5ae406588e2003200ac08709f201b464e400d9b7e0054006804d0aa632740518c9b010e02d41cf80f501a2037a00ac04d001a028c00a81d1030607ca00ac087009a326c3e682810b9a235c40488d310420034051808703a205940c191f7073d003664d87cd010e0a042e688d711ba20240328c9d002a09240908131001a1baa032c047010e0a0409886eb009e0194006c087001a01dc0cf849080ef021c00680cd009e011c03d807719361f341408a071416327470c814711aa18d431c89110192) (q (ReplayFast.packedGroup 6 0x66000920d00a6027c6da801903be4f42031c25d04aa098c031830480b74d944958a7b15763e1402d8dcd0122191a029c0011ae613042684005800a028404f83010192014c00080be80a70014029809f05760bec490822d1362036a029c0a1000b02cc02384290166001415d8921051201ec170848b008e2cd40d9802f115e08f4ad0858100a502ce04f82fb000a00ac15d8ceb0192000405f8da8800b02cc1a4807b013e0bec0028ab91b510016059834900f6027c17d82bd018a000400281511b5100161a4807b0f2608bc0c1848b1a5643fc46f8973000902ce15d82bd0002028404f80c9018a030415882fb124208b4119893b068a056411a87a301662ae41a286790c26494438380e48167074406d40a187922482043d23f124202e4aea40018012021c15d87f50002248453d80c70976016c262892a80b700ac9b28abb1b9a22543fe87bf04e90006000866f0c52131c0504001818e0aec043802b00020f240604001818e0e9c15d80870fea016c05e822d1276089c06a80c500021dfc065400180560004059878501ea0fd404a40b3888602cc07a873b143503d60fd80db805e19b416f824481ab0f24063405b80b6031c15d80870fea1614017833d05dd016e06382bb010e1fd411987890462087c11582ef005e26c4457829f1156016c21e85b5079215e406d80d4818f0aec043802b0fea2cd47c2848b017a48fc490804905c206cc6d4802f1c6222bc3aa8285258e0a7c0ce80c70016567c06d80c900020fd406ac0f50165031e7c2848b07f6248403d8047166a0a24170833f0366160468c802e810f021c3fa864714f60af455d82bb26ca031c49584ed11d6480c6e684bb0011031e2628008812348042764087817a0fec3f3923f1242366404380910092089c10d83c9013e031415e8ceb046a1e8ca918345292629142c484a4812302f491f80490691021e05e923f009230a41a4407b9242011c14483c9095e4aac3d1830b2912012491f822f017a001487f4047877a011a032c3ef08dd011e49081ed02361e8c1d1804700921bca023c921061607b408d87a307461cb46cf804717120d22028cb87009b490c02040478fae0f043b2878d1242081c1fe402f808e1a24089802f01ae1684026807b007a11240288491074e0242028c09d01ae168406a804d00f6019402880870f92037c0639618809b013c14c8cfb00990246344809d115a0134089802f01aa0f0404881db0222208a089c09d0d120a0406a81bf07060134088c0f10616022204ec09d0d12011a086c3e5013d0426945802b1425040e14093dd1c31040601c801e81430c0c050407d94c21e32006c00d0d1201f207fc985164e2dca07ec47701f611b401280e481f700e423b844901f611b407e872f230e1d6c1748d5708f2275c4f484a902b6468207dc03908ee112423680fb01fb34e43ad918481f751c49d894bd1a0e175415d883725e21b94875404b880e012c48084b31192422207cd4c7058503d6221872681e70204343808c81d32d9434380d681cb08e406b40dd85da027a001c483013d0006001800081b7000cae740d78006075a067c00304190336001832a8197000c34040c98006080a062c00303d5030600181e6817f000c0f240b78006077205ac00303b102c60018156815f000c6fc40ab80061582053c00318b1028600186aa813f000c0ae409d8006053204cc003025d025e0018b9a8123000c598408f80063202044c0031629021e0018b6e8103000c053407d800632da03dc003160501e60018c1e80ef000c05040718006027a037c003013901b60018bea80d7000c5c14065800625e202bc00317bd0146001897a809b000c59f404180062f5a01fc00317a900f60018050805f000c5b8402d800632e200dc0031a0900560018cec8027000c641400f80063082005c0030026022426484c500a200ac007800b0f1200540ae8e0706124abc40b82c30146026c049815313e100563c480150f0612bc1114015800601440078c768027000c3c482510112159c00784c90106000c955815c801f000c3c1877d02ea084c007820701121274615958d044a0052007c7890f061df40ba800b088604046a792cb12423e12005c003098e0222004c0030111001e0b18362800b107c9ac82428007004c007830f000a032c03580030c9e4d2c1db80071846139c03b400784ca343a002c007003611240028013001e002c35d86ad1f0a3e2c49583a708ee11a430b93650df600bc8368057271a242447588f301aa480c41d88fd084a11fca718dae800f001c00486af003611dc01640078036001c18786bd007a0ffca44872d1b8e24843f381c3032a07b42f681ab1c9614e466381b906ba100201ec00f0c9e006c0168469061e566c009800f000e00f407980f118121f449a58a6314e60e9c1db8b7f00da304a01ec00f002609fc132811f05d64d2a016c00f165e0e9c9a5401b800e2892002c007000a006c74d8e4a80370014003801b2ab6392a00dc005000e0c3c00d8e4b012e04141cb8194803701bc7c5400588c6001200bc0172709004e0078007061e004c46888dd108e21f41f5941b22920e9c1da801b0012392c152802d0212390c08b402d80d601b200dc08d011e048c03582dc80271594007c00f000e0c540098ca7061e2fd407f80f1001a0354b108803108e006c0888c63058e) (ReplayFast.packedGroup 6 0x2b413786671e3d016663b855e80a74aac4c6947e805f00b41a4800b00b900b619b83390082014c005802f005a016402d875a805b002c016405b985211e202cd2bb1e5d014e06080428083112401e402f805e00f422480bd008100be00580bf005d0106020875a805f074402992bb005d014e0058f2e8087002c00c404185d227a2005c00b014600f2005d431001600f4224847700820c2c03d8043008f37d47c540439aae0242020c03d01260aec005809f08c60024054810f016a3b9c68581f702a60362005d431007a028c01e809b012600bc160847701f61b8403a810108920aec231804300a6219c3ad8d571066480c00484bb00161f9c04386f11852011c02081a9011d002e8b9922d1056018400594a4808700f423182bb005e0b0423b80fb0dc201d40808449013e014c433875b1aae20cc9018009015212ec9068def00861054916882b0ae60182029d1850df601d4a38903722de4374029883d113e06c435885eb125d014ea3881251a7501063398061095248b40c49046802b0d242428da8801b00340fe841f007a02f400d80d100b201a40b28257002900b60e8802e802b006c006803d066a034400a8453005a02f41858003001e040c057805d1865006e03a800d01a209cc08e880911ae033401e80a3008200f400680bd0cba4c943ed872903fa09ec1858003001e1d34382801b1a82496c029890f00c9006e03a80d1023a200c423880711820cd405e844908da118c02d801b014e14b42448f670d923f1202dc07501a2000447792811002038416285a5026e41b2020c075001a034413980ab2711003601e80bd01a2017c02d8041074e01bc03a80a318660032034c1d100d101be00c804100b6027c01e8001001237bc4d2807280430004010958e80d707c4161406993b200ba02fc041074e1bf4015803d01a20004161807500b6028c006c11d1012235c43c802f1c32506c006405b8796010202cc1fd124101060fe89210081014e3578da8808300f405e8b2e80530c2c0014013801e33cc017400f805e00a4001800f017a1984473816500a6010406b85a5010201c400983af011901060208057807e035a029c0bd0cc201ec1de8b2e801f003c0018687014602f48898047248600c4597400f8d0e000c05180bd2226490c01884ce8007027c001800e8053197415f8553014603e402c400f80be027c00780530ee2367c06785ab007a09ec06385b9077602f48b2400f80be027c014800f0192367c70787cd022e2e1c58c80d1029216940b68928805300a402b4003877a000a02bc05b00ad017e001809e80af015c03740038006017c0358cf300d101b600080b680d333ec04e808915ea01a41d793410b1e038a035c00300d602fc06f80890d0e2c62035c00300d602740448b191a1a2bd2035c00100d600f4211806e80d71ca4014400380d606b402f8069001e01b41d38d9f00060ebc5c3400f801e1bf401e80bd186501b60d6806900da00f2034c02900d201ba036c65d002e01ac0d695450292032c5c3406b80be1a1c029803d017a30cc37086d72a8a01aa02fc06d00be2fb2036c06d0282034c5f784910dfa01e41d387632a6e163c2d9934116ed034e343806c816f108c01e407980f202dc5bb407989220e9c069814080df014c61140038922000c034405b813e01e4034806f01b6120c02d8b8480d3043403780d500be2c5c5fd8cfb170a0524068806881ab013c037814900be01e458b81051709017e014809e80af00a4037805317fa003c2738b190ada4d2c1b78be3076a2e1c0c180eb01a900a601480530292015c5c380bf01be2c641e4951900be1e943d18be3157e133a06fc8e70792113202bc06f00a600a4007953d11ae202446988211396273c06885a523ee050c06f934102de05b40b580ed01de0e9c58c80ad0fc900a6679802f079633ec037802906e200040a4805703be03fc267405796ea015c082c16d0b4a095a07fccf31c7d00a61e592ab04a633cc3e4806f037604e400080bd0052017c5ed40f5817a04e2069c06d02762fa2037c0d300a6045c05b8123013e33cc1e5809d0002052468a816d11aa2064138811903be39d42ac84ce80a7014c343806e81cb011c597405380a61a1c03c40db807a02fc473405380a6027a06ac183050a0674104884480a7035414080db0306014c343806d0eb20ec407240eb81d622bc03a95f681b7035434380da81cb50dc0a440db81120f2400080bf02720dc402b8217099d035619a80cf8d0e01aa056c4490899023e1a4951d067d023613b80d101e2084440f882103d2234c492808e8103035c01f940911a623dc19a8077015a026201fc097007e02043ac83b1114d0146028808c81971f342d292d3268200bc469812b02da22a2064c3c10921031e6b6959b2afd031692b83da818311d401e40bf807a02f60008c768173029400392670045019e033907a816702c402780a18d0e03fa048cdf1213d019e1748f9c800b0bac00240639b8e2cba02ec00100cd011602282e91f69016e1d3805d2681014e02386c68087010c010923e8033000416140058fd23ed2000c01900a6000417d809f078e0e2408294c7019e1334265891b06c20fc2000c0190012133400084cb017e00147c5405380320014338803c8033001400080090976483404f82bd0576016c02983bd0002483400c806309a1))) (q (ReplayFast.packedGroup 5 0xc01e8039003600f423b82bb0582001c06e81a1248e342c03c868e8007037415d82c1007a026c23b8039000e30cc00586f703f2014439480930892000c23686fb006e1c642a38439004607da01bc33b279601cc00e802f064a0112001c1d30dee4e14084800700ea037419f801100be058419781991b524a64001877924d2202446b803701ae018c0374037aa7a0662005d38500a21decb098241011a491c05d833b13fe29ac00840058892040402c8037000a2852001c00b00050236220800280a30314001404b85da0142009c2ed0025003e176800e804300840014005800a012a012c0050049022e17684ce8107020c0014089873a000a011c0230005021e002808a810b36140014079820e000a039c00519ad01be00295be80d700143364069800a4f9a033c0051b5d01960b9800280c3499c001405f8cf6000a02ec2ff0005016e166800280b300148404047800a3bca022c00520f5010600290ae806f00148314027800a4302004c005216d001e00c82bb000e009c1e18463016a0022013c2bb08ee1d2c19c833d2b9256f49c2809b013e0f4401389ad08c61162003c01901360aec051809f007201040038337067a184c05c801a800f001404d8477007203f419c801b06963b340d080a5000e0d8c1b2810b0596041c12987a50f6a509410984ef027e0f4401b95bf03fa41ec7ff8cd724f9006e0b8801b0166148a021c0a1016101062368018806705c40068522804f20444a180270872057a017c00520c900b6002909e803f00147b3401d800a42fa008c0052121002e231920c800b002c02e8011000a0d0472d83448023002c0218d75186a0af401581d5107a20cc8f1803d0022118400e4011807a1124002804300560d141a08d750022002c6ab875b063e125423a8231293a1cd200ec00b0022007c0028efd1e1e24c47944011808202fc00880331a0e20cc8f1802d000a002c000805d05d20b0c1a08e5b003a011c0338f7b05da00ba020c041017e00440168043057a016417680050066341c41991e31aae011202ccd57013e01ec6f840458272437488b802f80aa0d34153402d8016001402e8344800b0014008cd75008500160168043005600f405e8b2f00160d2432e801500f6193432a89b1005a00bc01e80bd06920554000800b002200ec0c38005066236140354005807a02f4224802d1c66524c2f68005045e13bc6968237091500ee00a8b2e802300b4017803d089202f41a48001065a0044011800500760124110821502e603da002c00503de1d6a017c02f005a016404f807b165d0016002804480b3010c15e802f067600b4005809f00f602140ea8059035a) (q (ReplayFast.packedGroup 4 0x4014874b2a8a093c370800501e60e9c0b68068800f001c0004003800202fc01480030002001c0009243001a00141e483bd00ae012a003c3cb000b0004072808a8007000400680bf00521d2c00b9545007a093c370800f009a490c69b8097077a0392000c0031aea02fc00081ad01ba00ac16082bd03aa07440c2817d000e00f432a864d000a00240058341131a4d8411b808724a20214a49400b801200040d68003057a02fc16081d11aea00ac0ea803d089206144d883c50016039c94c806714fa024450a802e8017000405f8003058226c44908f8a801300040d68003057a02fc16081d11aea00ac0ea803d000a193432a800702fa26c440980dd012a002419b83d125b2071402d8391046e01740e0894d010d002600080bf1362204c001801114d6069402d92a103e1001e001865d0079000e000803d01460062000c03d01ea001c01e800301ba000405f800b1aea195401580150ee2013c00d803300760cdc030836b06c6071c0448263095600840418009004e00b400f8d230081006e012806b013a003457f40158c9a195402180610036008c1a48b2f002a088410a804900ca03da00dc64d0caa35d403081f10046006c1b583370f5a174c1b1813d04b6016c1d2401b804a01ac074400b8002000c1614007807a000c32e80188007) (ReplayFast.packedGroup 3 0x405f800300560af400382c1005204e4002802f008e0f241de80550012002c04e806d222600c43438080801700046ba802d008e01ac03d801f0ab600f2004c0010582011c6ba802d006a0fdc15e802f00aa0a5c0148005077a0f241d3802b004e0754319800d01e200f402684490cba004c14092a3031e00fc3b9840b035e025c1eb888103c6558a003c00107961f5c0298d8900f9000e0008029017e001c00080bf000600a4004813900020074002872f07920ef4079800b00e21b5c04c400b8d121a1c03f4009800200a401e80130012030c34380768013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35364 : (runProg 6 (evenMask 217) (s35364,get4 s35364 0) p35364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h54 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R Z7049 u82 82),(R u1 Z3 1)⟩,⟨Z688,Z4510,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5466 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6306,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩⟩,⟨⟨Z163,Z3632,(R (R Z7228 u82 82) u92 92),Z163⟩,⟨(R u48 (R u15 Z767 15) 48),Z4730,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1873,Z5705,Z1873,Z1873⟩,⟨(R u54 Z2761 54),Z6592,(R u54 Z2761 54),(R u54 Z2761 54)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,Z7441,(R u79 Z331 79)⟩,⟨(R u88 Z1161 88),Z4916,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),(R Z5850 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3009 90),(R Z6781 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z496,Z4120,Z7758,Z496⟩,⟨Z1468,(R Z5095 u106 106),Z1468,Z1468⟩,⟨Z2340,Z6098,Z2340,Z2340⟩,⟨Z3213,Z6933,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R (R Z7113 u44 44) u92 92),(R u65 Z28 65)⟩,⟨Z708,(R Z4553 u102 102),Z708,Z708⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z6412,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3668,(R Z7253 u82 82),(R u84 Z186 84)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4761 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5725 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z6670,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3875,(R Z7640 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1256 u26 26),Z4983,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2159 u44 44),(R Z5964 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),Z6833,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4184,(R Z7811 u44 44),(R u79 Z550 79)⟩,⟨Z1496,Z5138,Z1496,Z1496⟩,⟨(R u48 Z2359 48),Z6148,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6970,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,Z7141,(R u1 Z45 1)⟩,⟨(R u15 Z726 15),(R Z4604 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,(R Z5610 u106 106),Z1813,Z1813⟩,⟨(R Z2671 u20 20),(R (R Z6474 u44 44) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R (R Z7286 u44 44) u82 82),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4837,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5758 u102 102),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u49 Z2920 49),Z6716,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4004,(R Z7675 u92 92),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5011,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2235,(R Z6010 u44 44),Z2235,Z2235⟩,⟨Z3109,Z6885,Z3109,Z3109⟩⟩,⟨⟨Z600,Z4352,Z600,Z600⟩,⟨Z1530,(R Z5162 u102 102),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6190 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z6992,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,(R Z7173 u82 82),(R u65 Z115 65)⟩,⟨(R u79 Z750 79),(R Z4656 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1850 104),(R Z5654 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2700,Z6546,Z2700,Z2700⟩⟩,⟨⟨(R Z295 u102 102),Z3767,(R Z7372 u44 44),(R Z295 u102 102)⟩,⟨(R u54 (R u22 Z1085 22) 54),(R (R Z4869 u102 102) u106 106),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z5800 u102 102) u106 106),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2965,(R Z6743 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z4052,Z7709,(R u65 Z452 65)⟩,⟨Z1387,(R Z5039 u106 106),Z1387,Z1387⟩,⟨Z2295,(R Z6056 u92 92),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6908 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4448,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5441,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6230 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7026,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3395,(R Z7063 u44 44),(R u1 Z12 1)⟩,⟨Z692,(R Z4518 u102 102),Z692,Z692⟩,⟨Z1723,(R Z5473 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2550 49),Z6316,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3639,(R (R Z7234 u82 82) u92 92),(R Z167 u20 20)⟩,⟨(R u79 Z787 79),Z4740,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1880,(R Z5710 u106 106),Z1880,Z1880⟩,⟨(R u54 (R u22 Z2769 22) 54),(R Z6612 u44 44),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨(R u79 Z341 79),Z3848,Z7458,(R u79 Z341 79)⟩,⟨Z1181,Z4953,Z1181,Z1181⟩,⟨Z2141,Z5872,Z2141,Z2141⟩,⟨(R u63 Z3023 63),(R Z6788 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4144,Z7763,(R Z507 u106 106)⟩,⟨Z1478,Z5115,Z1478,Z1478⟩,⟨Z2344,Z6110,Z2344,Z2344⟩,⟨Z3222,Z6937,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z7118,(R u65 Z32 65)⟩,⟨Z712,Z4568,Z712,Z712⟩,⟨Z1782,(R Z5591 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z6426,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R Z7262 u82 82),(R u1 Z200 1)⟩,⟨(R Z939 u20 20),Z4801,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u54 Z1930 54),(R Z5733 u106 106),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2852 127),(R Z6680 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3886,(R Z7646 u92 92),(R u104 Z383 104)⟩,⟨(R u90 Z1262 90),Z4991,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5980,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3071,Z6839,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4320,(R Z7834 u44 44),(R u79 Z557 79)⟩,⟨(R u22 Z1502 22),Z5143,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u48 Z2363 48),Z6156,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3251 127),(R Z6974 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,Z7148,(R u65 Z66 65)⟩,⟨(R u15 Z732 15),(R Z4618 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R (R Z5618 u102 102) u106 106),Z1818,Z1818⟩,⟨Z2681,(R Z6490 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z244,Z3738,Z7294,Z244⟩,⟨Z1037,Z4848,Z1037,Z1037⟩,⟨(R u104 Z2007 104),(R Z5769 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2930 49),Z6721,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4014 u102 102),(R (R Z7681 u44 44) u92 92),(R u1 Z421 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5019,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨(R Z3120 u92 92),Z6891,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z609,Z4364,Z609,Z609⟩,⟨(R u90 Z1538 90),(R Z5173 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6198 u82 82),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6998,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R (R Z7190 u82 82) u92 92),(R u65 Z126 65)⟩,⟨(R u79 Z754 79),(R Z4670 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1855 104),Z5662,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2712 49),Z6558,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3774,(R Z7389 u44 44),(R (R Z299 u86 86) u102 102)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R Z4886 u106 106),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z2086,(R Z5810 u102 102),Z2086,Z2086⟩,⟨Z2986,(R (R Z6752 u82 82) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z463,Z4076,Z7727,Z463⟩,⟨(R Z1392 u92 92),Z5044,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2304,Z6066,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z6913 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4468,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z5449,Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7031,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7077 u44 44),(R u65 Z20 65)⟩,⟨Z696,(R Z4526 u106 106),Z696,Z696⟩,⟨Z1736,(R Z5481 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2575 113),(R Z6332 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z176,Z3647,(R (R Z7243 u44 44) u82 82),Z176⟩,⟨(R Z810 u112 112),Z4748,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1892,Z5716,Z1892,Z1892⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3860,Z7485,Z349⟩,⟨(R u88 Z1218 88),(R Z4957 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,Z5922,Z2145,Z2145⟩,⟨(R u63 Z3035 63),(R Z6819 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4154 u102 102),Z7783,(R u15 Z518 15)⟩,⟨Z1482,(R Z5120 u106 106),Z1482,Z1482⟩,⟨(R u48 Z2349 48),(R Z6124 u92 92),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3227 u118 118),Z6945,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7127,(R u1 Z37 1)⟩,⟨Z716,Z4579,Z716,Z716⟩,⟨Z1789,(R Z5599 u102 102),Z1789,Z1789⟩,⟨Z2645,Z6438,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z211 1),Z3697,(R Z7268 u82 82),(R u1 Z211 1)⟩,⟨(R u84 Z950 84),(R Z4806 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u54 Z1934 54),Z5742,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2870 54),Z6692,(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R u104 Z392 104),Z3976,(R Z7651 u92 92),(R u104 Z392 104)⟩,⟨(R u90 Z1268 90),Z4999,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2218,Z5990,Z2218,Z2218⟩,⟨Z3089,Z6844,Z3089,Z3089⟩⟩,⟨⟨Z577,Z4328,Z7841,Z577⟩,⟨(R u22 Z1509 22),(R Z5148 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2368,(R Z6170 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3255 127),(R Z6979 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3559,Z7160,Z88⟩,⟨(R u79 Z742 79),Z4628,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,Z5630,Z1834,Z1834⟩,⟨Z2687,Z6500,Z2687,Z2687⟩⟩,⟨⟨(R u22 Z261 22),Z3758,(R Z7333 u92 92),(R u22 Z261 22)⟩,⟨(R Z1070 u86 86),(R Z4852 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,Z5786,Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z6727,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,Z7689,(R u65 Z434 65)⟩,⟨Z1349,(R Z5024 u102 102),Z1349,Z1349⟩,⟨Z2278,Z6032,Z2278,Z2278⟩,⟨Z3124,Z6897,Z3124,Z3124⟩⟩,⟨⟨(R Z615 u92 92),Z4368,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1550 u86 86),Z5185,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2511 49),(R Z6210 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7010,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R Z7196 u82 82),(R u65 Z130 65)⟩,⟨(R u15 Z759 15),Z4692,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1859,Z5670,Z1859,Z1859⟩,⟨(R u113 Z2739 113),Z6570,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3799,Z7414,(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),Z4902,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2102,(R Z5817 u106 106),Z2102,Z2102⟩,⟨(R Z2990 u26 26),(R Z6756 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4088 u102 102),Z7742,(R Z480 u26 26)⟩,⟨Z1404,Z5055,Z1404,Z1404⟩,⟨(R Z2319 u47 47),Z6078,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3177,(R Z6920 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),Z4476,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1647 88),Z5454,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z7038 u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z7107 u92 92),(R u65 Z24 65)⟩,⟨Z704,Z4544,Z704,Z704⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5491 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2598 49),Z6340,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3656,(R Z7248 u82 82),(R u84 Z181 84)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4757,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z5720 u102 102),Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6660,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3866,(R Z7600 u44 44),(R Z374 u24 24)⟩,⟨(R u88 Z1228 88),Z4965,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2155,Z5956,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z6828 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4164 u106 106),Z7793,(R u79 Z539 79)⟩,⟨Z1492,(R Z5129 u102 102),Z1492,Z1492⟩,⟨Z2353,Z6134,Z2353,Z2353⟩,⟨(R u63 Z3234 63),Z6962,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7133,(R u1 Z41 1)⟩,⟨Z720,(R Z4592 u102 102),Z720,Z720⟩,⟨Z1799,Z5605,Z1799,Z1799⟩,⟨Z2658,(R Z6458 u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z225 65),Z3706,(R Z7279 u82 82),(R u65 Z225 65)⟩,⟨Z969,Z4827,Z969,Z969⟩,⟨(R u54 Z1944 54),Z5751,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u88 Z2903 88),Z6708,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z397 104),Z3992,(R Z7659 u92 92),(R u104 Z397 104)⟩,⟨(R u90 Z1321 90),Z5004,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2225,Z5998,Z2225,Z2225⟩,⟨Z3099,(R Z6874 u44 44),Z3099,Z3099⟩⟩,⟨⟨(R Z588 u44 44),Z4340,Z7850,(R Z588 u44 44)⟩,⟨Z1516,Z5155,Z1516,Z1516⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6182 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),Z6986,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R Z7166 u44 44),(R u1 Z100 1)⟩,⟨(R u79 Z746 79),Z4648,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1846,Z5640,Z1846,Z1846⟩,⟨(R u84 Z2691 84),Z6524,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z269,Z3762,Z7350,Z269⟩,⟨Z1075,(R Z4859 u102 102),Z1075,Z1075⟩,⟨(R u104 Z2075 104),(R Z5794 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2955 113),(R Z6736 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4045,Z7694,(R u65 Z446 65)⟩,⟨Z1367,Z5030,Z1367,Z1367⟩,⟨(R (R Z2291 u106 106) u112 112),Z6040,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3128 63),(R Z6902 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4432,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5432,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6218 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7015,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z150,Z3617,(R Z7201 u82 82),Z150⟩,⟨(R u15 Z763 15),Z4708,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1863 104),(R Z5679 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2750 u118 118),(R Z6582 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3826,Z7434,(R u15 Z317 15)⟩,⟨Z1155,Z4910,Z1155,Z1155⟩,⟨Z2108,(R Z5840 u106 106),Z2108,Z2108⟩,⟨(R u90 Z2998 90),(R Z6763 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4109,Z7747,(R Z485 u26 26)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5091,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨(R u54 Z3197 54),Z6926,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u79 Z660 79),Z4492,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5461,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6280,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3355,(R Z7044 u82 82),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,(R Z7050 u82 82),(R u1 Z4 1)⟩,⟨Z689,Z4512,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5470,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6310,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩⟩,⟨⟨(R Z164 u20 20),Z3633,(R (R Z7229 u82 82) u92 92),(R Z164 u20 20)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4732,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1874,Z5706,Z1874,Z1874⟩,⟨(R u54 (R u22 Z2763 22) 54),Z6598,(R u54 (R u22 Z2763 22) 54),(R u54 (R u22 Z2763 22) 54)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,Z7444,(R u79 Z334 79)⟩,⟨(R u88 Z1162 88),Z4918,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),(R Z5851 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),Z6782,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u90 Z497 90),Z4130,(R Z7759 u44 44),(R u90 Z497 90)⟩,⟨Z1469,Z5099,Z1469,Z1469⟩,⟨Z2341,(R Z6102 u82 82),Z2341,Z2341⟩,⟨Z3215,(R Z6934 u92 92),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,(R Z7114 u92 92),(R u65 Z29 65)⟩,⟨Z709,(R Z4556 u102 102),Z709,Z709⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u113 Z2623 113),Z6414,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3670,(R Z7254 u82 82),(R u84 Z187 84)⟩,⟨(R (R Z888 u20 20) u26 26),Z4765,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1920 u102 102),Z5729,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),Z6672,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3880,(R Z7642 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1257 u26 26),(R Z4984 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2162 u44 44),Z5968,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6834 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4186,Z7812,(R u79 Z551 79)⟩,⟨Z1497,(R Z5139 u102 102),Z1497,Z1497⟩,⟨(R u48 Z2360 48),(R Z6150 u44 44),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3248 127),(R Z6971 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,Z7144,(R u65 Z62 65)⟩,⟨(R u15 Z727 15),(R Z4610 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,Z5614,Z1814,Z1814⟩,⟨(R Z2672 u20 20),(R (R Z6476 u44 44) u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R Z7287 u82 82),(R u65 Z237 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4838,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5759 u102 102),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2921 49),Z6718,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4006,(R Z7677 u92 92),(R u1 Z414 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5012 u102 102),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2236,(R Z6012 u44 44),Z2236,Z2236⟩,⟨Z3111,Z6886,Z3111,Z3111⟩⟩,⟨⟨Z602,Z4358,Z602,Z602⟩,⟨(R u90 Z1532 90),(R Z5163 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6192 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6993,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R (R Z7176 u82 82) u92 92),(R u65 Z116 65)⟩,⟨(R u79 Z751 79),(R Z4662 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1851 104),Z5655,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u54 (R u49 Z2705 49) 54),Z6548,(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3769,(R Z7383 u44 44),(R (R Z296 u86 86) u102 102)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R Z4874 u102 102),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R Z5801 u102 102) u106 106),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z2966,Z6744,Z2966,Z2966⟩⟩,⟨⟨Z455,Z4062,Z7720,Z455⟩,⟨(R Z1388 u92 92),(R Z5040 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2300,Z6058,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z6909 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4452,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5442,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6232 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7027 u44 44),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3397,Z7067,(R u1 Z15 1)⟩,⟨Z693,(R Z4519 u102 102),Z693,Z693⟩,⟨Z1733,(R (R Z5474 u102 102) u106 106),Z1733,Z1733⟩,⟨(R u49 Z2551 49),Z6318,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z172,Z3641,(R (R Z7235 u82 82) u92 92),Z172⟩,⟨(R u79 Z789 79),Z4741,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1885,Z5712,Z1885,Z1885⟩,⟨(R u54 (R u22 Z2773 22) 54),Z6616,(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨(R u79 Z343 79),Z3849,Z7475,(R u79 Z343 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4954,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2142,Z5882,Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z6790,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4146,Z7765,Z512⟩,⟨Z1479,Z5116,Z1479,Z1479⟩,⟨Z2345,Z6112,Z2345,Z2345⟩,⟨(R Z3224 u118 118),(R Z6941 u44 44),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7120,(R u65 Z34 65)⟩,⟨Z713,Z4572,Z713,Z713⟩,⟨Z1783,Z5596,Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z6428,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R Z7264 u82 82),(R u1 Z201 1)⟩,⟨(R Z940 u20 20),Z4802,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z5735 u106 106),Z1931,Z1931⟩,⟨Z2855,(R Z6686 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3895,(R (R Z7647 u44 44) u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1264 90),(R Z4993 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5982 u92 92),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3073,Z6840,Z3073,Z3073⟩⟩,⟨⟨Z562,Z4322,(R Z7836 u44 44),Z562⟩,⟨Z1503,Z5145,Z1503,Z1503⟩,⟨(R u48 Z2364 48),Z6160,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3252 127),(R Z6976 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,Z7151,(R u65 Z68 65)⟩,⟨(R u15 Z735 15),(R Z4620 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R Z5619 u102 102),Z1821,Z1821⟩,⟨(R u84 Z2682 84),(R Z6492 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z247,Z3739,(R Z7295 u92 92),Z247⟩,⟨Z1063,Z4849,Z1063,Z1063⟩,⟨(R u104 Z2009 104),(R Z5772 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),Z6722,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4016 u102 102),(R Z7684 u92 92),(R u1 Z423 1)⟩,⟨Z1341,Z5020,Z1341,Z1341⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨(R Z3121 u92 92),Z6893,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z612 u92 92),Z4365,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u90 Z1539 90),(R Z5175 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6200 u82 82),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 Z3271 63),Z7000,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7191 u82 82),(R u65 Z127 65)⟩,⟨(R u79 Z755 79),(R Z4672 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1856 104),(R Z5663 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2717 49),Z6560,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3793,(R Z7391 u44 44),Z300⟩,⟨(R u54 (R u22 Z1096 22) 54),(R Z4887 u106 106),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨Z2090,(R Z5814 u102 102),Z2090,Z2090⟩,⟨(R Z2987 u26 26),(R Z6753 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z466,Z4080,Z7731,Z466⟩,⟨Z1393,Z5048,Z1393,Z1393⟩,⟨Z2312,Z6068,Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R Z6914 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z5451,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6248 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z7033,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,Z7079,(R u65 Z21 65)⟩,⟨Z697,(R Z4528 u106 106),Z697,Z697⟩,⟨Z1737,Z5487,Z1737,Z1737⟩,⟨(R (R Z2593 u82 82) u118 118),Z6334,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u84 Z177 84),Z3649,(R Z7244 u82 82),(R u84 Z177 84)⟩,⟨Z811,Z4749,Z811,Z811⟩,⟨Z1894,(R Z5717 u102 102),Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R Z6654 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3861,(R (R Z7573 u44 44) u92 92),Z353⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4959 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2146,Z5930,Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z6823 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4156 u102 102),(R Z7787 u44 44),(R u15 Z519 15)⟩,⟨Z1483,Z5125,Z1483,Z1483⟩,⟨(R u48 Z2350 48),Z6126,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3228 u118 118),(R Z6959 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7129,(R u1 Z38 1)⟩,⟨Z717,Z4580,Z717,Z717⟩,⟨Z1791,Z5600,Z1791,Z1791⟩,⟨Z2647,Z6440,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z212 1),Z3701,(R Z7269 u82 82),(R u1 Z212 1)⟩,⟨(R u84 Z951 84),Z4810,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u54 Z1941 54),Z5744,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6698,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z393 88),Z3978,(R Z7654 u92 92),(R u88 Z393 88)⟩,⟨Z1280,Z5000,Z1280,Z1280⟩,⟨Z2219,Z5992,Z2219,Z2219⟩,⟨(R Z3092 u44 44),(R Z6851 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z579,Z4332,(R Z7843 u44 44),Z579⟩,⟨Z1510,(R Z5150 u106 106),Z1510,Z1510⟩,⟨Z2384,(R Z6172 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z6981 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,Z7162,(R u1 Z89 1)⟩,⟨(R u79 Z743 79),Z4632,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5635 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u84 Z2688 84),Z6510,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z262,Z3759,(R (R Z7338 u44 44) u92 92),Z262⟩,⟨(R Z1071 u86 86),Z4854,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2062 104),Z5787,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2947 113),Z6728,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4032,Z7691,(R u65 Z437 65)⟩,⟨Z1355,(R Z5026 u102 102),Z1355,Z1355⟩,⟨Z2288,(R Z6034 u82 82),Z2288,Z2288⟩,⟨(R u63 Z3125 63),Z6898,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z616 u92 92),Z4424,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R Z6212 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7011 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R (R Z7197 u44 44) u82 82),Z139⟩,⟨(R u15 Z760 15),Z4700,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1860,Z5671,Z1860,Z1860⟩,⟨(R u113 Z2743 113),Z6572,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3800,(R Z7423 u92 92),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),Z4903,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2104,(R Z5818 u106 106),Z2104,Z2104⟩,⟨(R Z2991 u26 26),(R (R Z6759 u44 44) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z481,Z4092,(R Z7743 u44 44),Z481⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨Z2326,Z6080,Z2326,Z2326⟩,⟨(R u54 Z3182 54),Z6921,(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4480 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u92 92),(R Z5455 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2538 113),Z6264,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R (R Z7041 u82 82) u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R Z7108 u92 92),(R u65 Z25 65)⟩,⟨Z705,Z4548,Z705,Z705⟩,⟨(R Z1761 u102 102),(R Z5492 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2606 49),Z6346,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3661,(R Z7249 u82 82),(R u84 Z183 84)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4758,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z5722 u102 102),Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6662,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3868,Z7629,(R Z375 u40 40)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4979,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2156,Z5958,Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z6829,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4168,Z7804,(R u79 Z543 79)⟩,⟨Z1493,Z5135,Z1493,Z1493⟩,⟨Z2355,Z6136,Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6965,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7134,(R u1 Z42 1)⟩,⟨Z721,(R (R Z4593 u102 102) u106 106),Z721,Z721⟩,⟨Z1808,Z5606,Z1808,Z1808⟩,⟨Z2664,(R Z6460 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z3710,(R Z7282 u82 82),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4828,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6713,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3998,(R (R Z7662 u44 44) u92 92),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1324 90),(R Z5005 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2229,Z6000,Z2229,Z2229⟩,⟨Z3100,(R Z6875 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R Z590 u44 44),(R Z4342 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u22 Z1520 22),Z5156,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6184 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),(R Z6987 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,Z7167,(R u1 Z101 1)⟩,⟨(R u79 Z747 79),(R Z4652 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1847,Z5650,Z1847,Z1847⟩,⟨(R u84 Z2692 84),Z6534,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z275,Z3763,Z7353,Z275⟩,⟨(R u22 Z1081 22),Z4865,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R Z5796 u102 102) u106 106),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u113 Z2956 113),Z6737,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R Z7700 u44 44),(R u65 Z447 65)⟩,⟨Z1381,Z5034,Z1381,Z1381⟩,⟨(R Z2292 u106 106),Z6042,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3138 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4436 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5433,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6220 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z7022 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z152,Z3618,(R (R Z7222 u44 44) u82 82),Z152⟩,⟨(R u15 Z764 15),Z4724,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1864,Z5686,Z1864,Z1864⟩,⟨(R u54 Z2755 54),(R Z6584 u44 44),(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R u15 Z318 15),Z3829,Z7438,(R u15 Z318 15)⟩,⟨(R u88 Z1156 88),Z4911,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,(R Z5842 u106 106),Z2109,Z2109⟩,⟨Z3002,Z6764,Z3002,Z3002⟩⟩,⟨⟨Z486,Z4111,(R Z7754 u44 44),Z486⟩,⟨(R (R Z1420 u20 20) u26 26),Z5092,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2330,Z6088,Z2330,Z2330⟩,⟨Z3200,(R Z6927 u44 44),Z3200,Z3200⟩⟩,⟨⟨Z669,Z4496,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R Z7045 u82 82),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3393,(R Z7052 u82 82),(R u1 Z5 1)⟩,⟨Z690,Z4516,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5471,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6312,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩⟩,⟨⟨(R Z165 u20 20),Z3635,(R (R Z7230 u82 82) u92 92),(R Z165 u20 20)⟩,⟨(R u79 Z785 79),Z4733,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1875,(R Z5708 u102 102),Z1875,Z1875⟩,⟨(R u54 Z2767 54),Z6600,(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨(R u79 Z335 79),Z3843,Z7449,(R u79 Z335 79)⟩,⟨Z1167,Z4919,Z1167,Z1167⟩,⟨(R Z2134 u106 106),Z5861,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6783,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z499 90),Z4132,(R Z7760 u44 44),(R u90 Z499 90)⟩,⟨Z1470,Z5100,Z1470,Z1470⟩,⟨Z2342,(R Z6104 u82 82),Z2342,Z2342⟩,⟨Z3216,Z6935,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R Z7115 u92 92),(R u65 Z30 65)⟩,⟨Z710,(R Z4561 u106 106),Z710,Z710⟩,⟨Z1773,Z5587,Z1773,Z1773⟩,⟨(R u113 Z2624 113),Z6416,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z189,Z3680,(R Z7256 u82 82),Z189⟩,⟨Z917,Z4767,Z917,Z917⟩,⟨(R Z1922 u102 102),Z5730,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6676 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z380,Z3881,(R Z7643 u92 92),Z380⟩,⟨(R Z1259 u26 26),Z4988,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6835,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4188,Z7814,(R u79 Z555 79)⟩,⟨Z1499,Z5140,Z1499,Z1499⟩,⟨(R u48 Z2361 48),(R Z6152 u44 44),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3249 127),(R Z6972 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,Z7146,(R u65 Z63 65)⟩,⟨(R u15 Z728 15),(R Z4612 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,Z5615,Z1815,Z1815⟩,⟨(R Z2673 u20 20),(R Z6482 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3733,(R Z7289 u82 82),(R u65 Z238 65)⟩,⟨Z1023,Z4839,Z1023,Z1023⟩,⟨(R u104 Z2004 104),(R Z5760 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2927 49),(R Z6719 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4008,(R (R Z7678 u44 44) u92 92),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5014 u106 106),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2237,Z6016,Z2237,Z2237⟩,⟨Z3114,(R Z6889 u92 92),Z3114,Z3114⟩⟩,⟨⟨Z604,Z4360,Z604,Z604⟩,⟨(R u90 Z1533 90),(R Z5164 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6194 u82 82),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 Z3268 63),(R Z6996 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3586,(R (R Z7183 u44 44) u82 82),(R u65 Z117 65)⟩,⟨(R u79 Z752 79),(R Z4664 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1852,Z5660,Z1852,Z1852⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6552 u44 44),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3771,Z7387,(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1093 22),(R Z4875 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2083,(R Z5802 u102 102),Z2083,Z2083⟩,⟨Z2968,Z6747,Z2968,Z2968⟩⟩,⟨⟨Z459,Z4064,(R Z7723 u44 44),Z459⟩,⟨(R Z1389 u92 92),(R Z5041 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2302,Z6062,Z2302,Z2302⟩,⟨(R u127 Z3154 127),(R Z6911 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4460,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6234,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R Z7028 u44 44),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R Z7070 u92 92),(R u1 Z18 1)⟩,⟨Z694,(R Z4520 u102 102),Z694,Z694⟩,⟨Z1734,(R Z5479 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2569 113),Z6326,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3642,(R Z7238 u82 82),(R u84 Z173 84)⟩,⟨(R u79 Z790 79),(R Z4742 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1886,Z5714,Z1886,Z1886⟩,⟨(R u54 Z2774 54),Z6618,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3854,(R Z7479 u44 44),(R u79 Z344 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4955,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2143,(R Z5886 u82 82),Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z6806 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4148,Z7767,(R u15 Z513 15)⟩,⟨Z1480,Z5117,Z1480,Z1480⟩,⟨Z2347,Z6120,Z2347,Z2347⟩,⟨(R Z3225 u118 118),Z6942,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R Z7123 u44 44),Z35⟩,⟨Z714,Z4577,Z714,Z714⟩,⟨Z1785,Z5597,Z1785,Z1785⟩,⟨(R u113 Z2635 113),(R Z6432 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R Z7266 u82 82),(R u1 Z206 1)⟩,⟨(R Z941 u20 20),Z4803,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u54 Z1932 54),(R Z5736 u106 106),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2859,(R Z6688 u44 44),Z2859,Z2859⟩⟩,⟨⟨Z390,Z3922,(R Z7648 u92 92),Z390⟩,⟨(R u90 Z1265 90),(R Z4995 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5984 u92 92),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3082,Z6842,Z3082,Z3082⟩⟩,⟨⟨Z565,Z4324,Z7837,Z565⟩,⟨Z1504,Z5146,Z1504,Z1504⟩,⟨Z2366,Z6166,Z2366,Z2366⟩,⟨(R u127 Z3253 127),(R (R Z6977 u44 44) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R Z7158 u44 44),(R u65 Z70 65)⟩,⟨(R u15 Z736 15),(R Z4621 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1822,(R Z5623 u102 102),Z1822,Z1822⟩,⟨(R u84 Z2683 84),Z6494,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u22 Z250 22),Z3741,Z7297,(R u22 Z250 22)⟩,⟨Z1064,(R Z4850 u102 102),Z1064,Z1064⟩,⟨(R u104 Z2010 104),(R Z5773 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2940 113),Z6723,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4020,(R Z7686 u92 92),(R u1 Z424 1)⟩,⟨Z1343,(R (R Z5022 u102 102) u106 106),Z1343,Z1343⟩,⟨Z2276,Z6028,Z2276,Z2276⟩,⟨(R Z3122 u92 92),Z6895,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z613,Z4366,Z613,Z613⟩,⟨Z1542,(R Z5176 u106 106),Z1542,Z1542⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6202 u82 82),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7004 u44 44),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R Z7192 u82 82),(R u65 Z128 65)⟩,⟨(R u79 Z757 79),Z4676,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1857 104),(R Z5665 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2719 49),Z6566,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3794,(R Z7411 u92 92),(R u15 Z302 15)⟩,⟨Z1129,(R Z4888 u106 106),Z1129,Z1129⟩,⟨Z2095,(R Z5815 u102 102),Z2095,Z2095⟩,⟨(R Z2988 u26 26),(R Z6754 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z472,Z4084,Z7735,Z472⟩,⟨Z1400,Z5050,Z1400,Z1400⟩,⟨Z2313,Z6070,Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R Z6916 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4472,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z5452,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z6252,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7035,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,Z7081,(R u65 Z22 65)⟩,⟨Z702,Z4532,Z702,Z702⟩,⟨Z1754,(R Z5488 u106 106),Z1754,Z1754⟩,⟨Z2594,Z6336,Z2594,Z2594⟩⟩,⟨⟨Z178,Z3651,(R Z7245 u82 82),Z178⟩,⟨(R u49 (R u1 Z821 1) 49),Z4750,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1896,(R (R Z5718 u102 102) u106 106),Z1896,Z1896⟩,⟨(R u63 Z2820 63),(R Z6656 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z354,Z3863,Z7585,Z354⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4963,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2153,Z5942,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z6824 u44 44) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4160,(R Z7788 u44 44),(R u15 Z524 15)⟩,⟨Z1490,Z5127,Z1490,Z1490⟩,⟨(R u48 Z2351 48),Z6130,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3229 u118 118),Z6960,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7131,(R u1 Z39 1)⟩,⟨Z718,Z4584,Z718,Z718⟩,⟨Z1796,(R Z5601 u106 106),Z1796,Z1796⟩,⟨Z2652,(R Z6454 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R Z7271 u82 82),(R u1 Z213 1)⟩,⟨(R u84 Z952 84),Z4811,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1942,Z5746,Z1942,Z1942⟩,⟨(R u88 Z2892 88),Z6700,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z394 104),Z3980,(R (R Z7655 u44 44) u92 92),(R u104 Z394 104)⟩,⟨Z1287,Z5002,Z1287,Z1287⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨(R Z3094 u44 44),(R Z6869 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z582,(R Z4334 u102 102),(R Z7845 u44 44),Z582⟩,⟨(R u22 Z1514 22),Z5152,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6174 u82 82),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3257 127),Z6982,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R Z7163 u44 44),(R u1 Z91 1)⟩,⟨(R u79 Z744 79),Z4640,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5636 u106 106),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u84 Z2689 84),Z6520,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u22 Z263 22),Z3760,(R Z7348 u44 44),(R u22 Z263 22)⟩,⟨(R Z1072 u86 86),Z4857,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2063 104),Z5788,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2952 113),Z6730,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7692 u44 44),(R u65 Z440 65)⟩,⟨Z1364,(R Z5027 u102 102),Z1364,Z1364⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6036 u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3126 63),Z6900,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4426,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5190,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7012,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7198 u82 82),Z141⟩,⟨(R u15 Z761 15),Z4704,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1861 104),(R (R Z5673 u102 102) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2744 113),Z6578,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3813,(R Z7424 u92 92),(R u15 Z314 15)⟩,⟨(R Z1153 u24 24),Z4906,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2105,(R Z5820 u106 106),Z2105,Z2105⟩,⟨Z2992,(R Z6760 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z483 u26 26),(R Z4096 u106 106),Z7744,(R Z483 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5089,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2327,(R Z6082 u44 44),Z2327,Z2327⟩,⟨(R u54 Z3194 54),Z6922,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u79 Z658 79),Z4484,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,Z5456,Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z6272,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z7042 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R Z7109 u92 92),(R u65 Z26 65)⟩,⟨Z706,Z4550,Z706,Z706⟩,⟨(R Z1762 u106 106),(R Z5493 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),(R Z6402 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3665,(R Z7251 u82 82),(R u84 Z184 84)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4759 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,(R Z5723 u102 102),Z1913,Z1913⟩,⟨(R u127 Z2840 127),Z6664,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3873,(R Z7633 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨Z1235,Z4981,Z1235,Z1235⟩,⟨(R Z2157 u44 44),Z5960,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3056 127),Z6830,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4172,Z7807,(R u79 Z544 79)⟩,⟨Z1494,Z5136,Z1494,Z1494⟩,⟨Z2357,Z6140,Z2357,Z2357⟩,⟨(R u63 Z3238 63),(R Z6966 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7136,(R u1 Z43 1)⟩,⟨Z722,(R (R Z4596 u102 102) u106 106),Z722,Z722⟩,⟨Z1809,Z5607,Z1809,Z1809⟩,⟨(R Z2669 u20 20),(R Z6470 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R (R Z7283 u44 44) u82 82),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4831 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1989,(R (R Z5754 u102 102) u106 106),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6714 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4000,(R (R Z7673 u44 44) u92 92),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1333 90),Z5007,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨Z3105,(R Z6877 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z593,(R Z4344 u106 106),Z593,Z593⟩,⟨(R u90 Z1527 90),(R (R Z5158 u102 102) u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6186 u82 82) u92 92),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),Z6989,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,Z7169,(R u1 Z103 1)⟩,⟨(R u79 Z748 79),(R Z4653 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1848,Z5652,Z1848,Z1848⟩,⟨(R u84 Z2693 84),Z6536,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z284,Z3764,(R Z7357 u44 44),Z284⟩,⟨(R u22 Z1082 22),Z4866,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R Z5797 u102 102) u106 106),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u113 Z2958 113),Z6738,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4047,Z7702,(R u65 Z449 65)⟩,⟨Z1382,(R Z5036 u106 106),Z1382,Z1382⟩,⟨(R Z2293 u112 112),Z6050,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u63 Z3140 63),(R Z6906 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4440,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5436 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6222 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z7023,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z159,Z3619,(R Z7226 u82 82),Z159⟩,⟨(R u48 (R u15 Z765 15) 48),Z4726,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1868,(R Z5690 u106 106),Z1868,Z1868⟩,⟨(R u54 Z2756 54),Z6588,(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R Z7439 u44 44),(R u15 Z320 15)⟩,⟨(R u88 Z1158 88),(R Z4912 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,(R Z5844 u106 106),Z2122,Z2122⟩,⟨(R u90 Z3004 90),Z6769,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4112,Z7755,(R u90 Z488 90)⟩,⟨Z1447,(R Z5093 u102 102),Z1447,Z1447⟩,⟨Z2338,Z6090,Z2338,Z2338⟩,⟨Z3209,Z6929,Z3209,Z3209⟩⟩,⟨⟨Z671,Z4504,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5463,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),Z6298,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R Z7047 u82 82),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3394,Z7057,(R u1 Z9 1)⟩,⟨Z691,(R Z4517 u102 102),Z691,Z691⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6314,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3637,(R (R (R Z7233 u44 44) u82 82) u92 92),(R Z166 u20 20)⟩,⟨(R u79 Z786 79),Z4738,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1879,Z5709,Z1879,Z1879⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6608,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨(R u79 Z340 79),Z3847,Z7450,(R u79 Z340 79)⟩,⟨Z1168,Z4920,Z1168,Z1168⟩,⟨Z2135,Z5866,Z2135,Z2135⟩,⟨(R u63 Z3019 63),Z6784,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4140,(R Z7762 u44 44),(R u90 Z502 90)⟩,⟨Z1471,Z5101,Z1471,Z1471⟩,⟨Z2343,Z6108,Z2343,Z2343⟩,⟨Z3219,Z6936,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R Z7117 u92 92),(R u65 Z31 65)⟩,⟨Z711,(R Z4564 u106 106),Z711,Z711⟩,⟨Z1774,(R Z5589 u102 102),Z1774,Z1774⟩,⟨(R u113 Z2632 113),Z6420,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3682,(R (R Z7260 u44 44) u82 82),Z194⟩,⟨(R Z938 u20 20),Z4800,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,Z5731,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6678 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,(R Z7644 u92 92),(R u88 Z382 88)⟩,⟨(R Z1260 u26 26),Z4990,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨Z3068,Z6836,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4318,(R Z7833 u44 44),(R u79 Z556 79)⟩,⟨Z1500,(R Z5141 u106 106),Z1500,Z1500⟩,⟨(R u48 Z2362 48),Z6154,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3250 127),(R Z6973 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R Z7147 u44 44),(R u65 Z65 65)⟩,⟨(R u15 Z731 15),(R Z4616 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z5616,Z1817,Z1817⟩,⟨Z2678,(R Z6484 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z7291 u82 82),(R u65 Z239 65)⟩,⟨(R u22 Z1025 22),Z4846,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2006 104),Z5763,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2929 49),Z6720,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4012,(R (R Z7679 u44 44) u92 92),(R u1 Z420 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5018,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2238,Z6018,Z2238,Z2238⟩,⟨(R Z3119 u92 92),Z6890,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z606,Z4362,Z606,Z606⟩,⟨Z1536,Z5166,Z1536,Z1536⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6196 u82 82),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 Z3269 63),Z6997,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3587,(R Z7187 u82 82),(R u65 Z118 65)⟩,⟨(R u79 Z753 79),(R Z4668 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1853,Z5661,Z1853,Z1853⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6556,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3773,(R Z7388 u44 44),(R (R Z298 u86 86) u102 102)⟩,⟨(R u54 (R u22 Z1094 22) 54),Z4882,(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨Z2084,(R Z5809 u102 102),Z2084,Z2084⟩,⟨Z2977,(R Z6749 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z460,Z4072,(R Z7724 u44 44),Z460⟩,⟨(R Z1390 u92 92),Z5042,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2303,Z6064,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4466,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R Z5447 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),Z6236,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7030 u44 44),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z7071,(R u65 Z19 65)⟩,⟨Z695,Z4524,Z695,Z695⟩,⟨Z1735,(R Z5480 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2570 113),(R Z6330 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3644,(R Z7242 u82 82),(R u84 Z175 84)⟩,⟨(R u79 Z792 79),(R Z4744 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1887,Z5715,Z1887,Z1887⟩,⟨Z2806,Z6620,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3858,Z7483,(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4956,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2144,Z5918,Z2144,Z2144⟩,⟨(R u63 Z3030 63),Z6808,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4152,(R Z7782 u44 44),(R u15 Z517 15)⟩,⟨Z1481,(R Z5118 u102 102),Z1481,Z1481⟩,⟨Z2348,(R Z6122 u92 92),Z2348,Z2348⟩,⟨Z3226,Z6943,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,Z7125,(R u1 Z36 1)⟩,⟨Z715,Z4578,Z715,Z715⟩,⟨Z1788,Z5598,Z1788,Z1788⟩,⟨(R u113 Z2636 113),Z6436,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3688,(R (R Z7267 u44 44) u82 82),(R u1 Z207 1)⟩,⟨(R u84 Z948 84),(R Z4804 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1933,(R Z5737 u106 106),Z1933,Z1933⟩,⟨(R u54 Z2860 54),Z6690,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u88 Z391 88),Z3926,(R Z7649 u92 92),(R u88 Z391 88)⟩,⟨(R u90 Z1267 90),Z4997,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2217,Z5988,Z2217,Z2217⟩,⟨Z3086,(R Z6843 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z573,Z4326,Z7839,Z573⟩,⟨(R u22 Z1508 22),Z5147,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2367,Z6168,Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z6978 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3555,Z7159,(R Z87 u82 82)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4624 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1828,(R Z5624 u102 102),Z1828,Z1828⟩,⟨Z2684,Z6496,Z2684,Z2684⟩⟩,⟨⟨Z256,Z3756,Z7298,Z256⟩,⟨Z1065,Z4851,Z1065,Z1065⟩,⟨Z2016,Z5776,Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z6726 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4024 u106 106),Z7688,(R u1 Z426 1)⟩,⟨Z1344,(R Z5023 u102 102),Z1344,Z1344⟩,⟨Z2277,Z6030,Z2277,Z2277⟩,⟨(R Z3123 u92 92),(R Z6896 u44 44),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z614 u92 92),Z4367,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u90 Z1545 90),(R Z5177 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2509 49),(R Z6204 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7006,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R Z7193 u82 82),(R u65 Z129 65)⟩,⟨Z758,Z4684,Z758,Z758⟩,⟨Z1858,Z5669,Z1858,Z1858⟩,⟨(R u113 Z2738 113),Z6568,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3797,Z7413,(R u15 Z305 15)⟩,⟨Z1141,Z4901,Z1141,Z1141⟩,⟨Z2096,(R Z5816 u102 102),Z2096,Z2096⟩,⟨(R Z2989 u26 26),(R Z6755 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z477,(R Z4086 u102 102),(R Z7736 u44 44),Z477⟩,⟨Z1401,Z5054,Z1401,Z1401⟩,⟨(R Z2318 u47 47),Z6072,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3166 127),Z6917,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4474,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1646 88),Z5453,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2535 113),Z6256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R Z7037 u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z7097,(R u65 Z23 65)⟩,⟨Z703,Z4536,Z703,Z703⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5489 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2597 49),Z6338,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3654,(R Z7247 u82 82),(R u84 Z179 84)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4753,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z5719 u102 102),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6658,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3864,(R Z7592 u44 44),Z364⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4964,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2154,Z5954,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z6825 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4162 u106 106),(R Z7790 u44 44),(R u15 Z531 15)⟩,⟨Z1491,Z5128,Z1491,Z1491⟩,⟨(R u48 Z2352 48),Z6132,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3232 63),Z6961,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R Z7132 u44 44),(R u1 Z40 1)⟩,⟨Z719,Z4588,Z719,Z719⟩,⟨Z1797,Z5602,Z1797,Z1797⟩,⟨Z2655,(R Z6456 u92 92),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z221 65),Z3704,(R (R Z7278 u44 44) u82 82),(R u65 Z221 65)⟩,⟨Z961,Z4812,Z961,Z961⟩,⟨(R u54 Z1943 54),Z5750,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6706,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3990,(R Z7657 u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1320 90),(R Z5003 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨(R Z3096 u44 44),Z6870,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4336 u102 102),(R Z7847 u44 44),(R Z587 u44 44)⟩,⟨(R u22 Z1515 22),Z5154,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6176 u82 82),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z6984,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R Z7164 u44 44),(R u1 Z92 1)⟩,⟨(R u79 Z745 79),Z4644,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1845 104),(R Z5637 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2690,Z6522,Z2690,Z2690⟩⟩,⟨⟨(R u22 Z267 22),Z3761,Z7349,(R u22 Z267 22)⟩,⟨(R Z1074 u86 86),Z4858,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2066 104),(R Z5791 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),(R Z6731 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,Z7693,(R u65 Z441 65)⟩,⟨Z1366,(R Z5028 u102 102),Z1366,Z1366⟩,⟨(R (R Z2290 u106 106) u112 112),Z6038,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u63 Z3127 63),(R Z6901 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,Z4428,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5191,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z7013,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z146,Z3616,(R Z7199 u82 82),Z146⟩,⟨(R u48 (R u15 Z762 15) 48),Z4706,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u104 Z1862 104),(R Z5678 u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2745 113),Z6580,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,(R (R Z7429 u44 44) u92 92),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),Z4908,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2107,(R Z5838 u106 106),Z2107,Z2107⟩,⟨(R u90 Z2995 90),(R Z6761 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4104,Z7745,(R Z484 u26 26)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5090,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2328,(R Z6084 u44 44),Z2328,Z2328⟩,⟨(R u54 Z3195 54),Z6923,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4488 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z6276 u44 44),Z2541,Z2541⟩,⟨Z3353,(R Z7043 u82 82),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7112 u92 92),(R u65 Z27 65)⟩,⟨Z707,Z4552,Z707,Z707⟩,⟨(R (R Z1763 u102 102) u106 106),Z5506,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2621 113),Z6410,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z185,Z3666,(R (R Z7252 u44 44) u82 82),Z185⟩,⟨(R u113 (R u65 Z856 65) 113),Z4760,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5724 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z6669,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3874,(R (R Z7638 u44 44) u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1247,(R Z4982 u102 102),Z1247,Z1247⟩,⟨(R Z2158 u44 44),(R Z5962 u82 82),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3057 127),Z6831,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4180,(R Z7809 u44 44),(R u79 Z545 79)⟩,⟨Z1495,Z5137,Z1495,Z1495⟩,⟨Z2358,Z6146,Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z6968,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z7140 u44 44),(R u1 Z44 1)⟩,⟨Z723,(R Z4600 u102 102),Z723,Z723⟩,⟨Z1812,(R Z5608 u102 102),Z1812,Z1812⟩,⟨(R Z2670 u20 20),(R Z6472 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R (R Z7284 u44 44) u82 82),(R u65 Z232 65)⟩,⟨(R u84 Z1006 84),Z4836,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1990,(R Z5756 u102 102),Z1990,Z1990⟩,⟨Z2912,Z6715,Z2912,Z2912⟩⟩,⟨⟨Z406,Z4002,(R Z7674 u92 92),Z406⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5009,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2231,Z6008,Z2231,Z2231⟩,⟨Z3108,(R Z6884 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z595,Z4348,Z595,Z595⟩,⟨Z1529,(R Z5160 u102 102),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6188 u82 82) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z6991,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,Z7171,(R u1 Z104 1)⟩,⟨(R u79 Z749 79),(R Z4654 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1849 104),Z5653,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2694,Z6540,Z2694,Z2694⟩⟩,⟨⟨(R Z294 u86 86),Z3765,(R Z7365 u44 44),(R Z294 u86 86)⟩,⟨(R u54 (R u22 Z1083 22) 54),Z4867,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z5799 u102 102) u106 106),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2961,Z6742,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z4048,Z7708,(R u65 Z450 65)⟩,⟨Z1383,(R Z5037 u106 106),Z1383,Z1383⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6054 u92 92),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R Z6907 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4444 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5440,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6224 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),Z7024,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3620,(R (R Z7227 u82 82) u92 92),(R Z162 u20 20)⟩,⟨(R u15 Z766 15),Z4728,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5691 u106 106),Z1871,Z1871⟩,⟨(R u54 (R u22 Z2757 22) 54),Z6590,(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,Z7440,(R u79 Z328 79)⟩,⟨(R u88 Z1159 88),(R Z4914 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3006 90),Z6780,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4116,Z7756,(R u90 Z491 90)⟩,⟨Z1452,Z5094,Z1452,Z1452⟩,⟨Z2339,Z6092,Z2339,Z2339⟩,⟨Z3210,Z6931,Z3210,Z3210⟩⟩,⟨⟨Z686,Z4508,Z686,Z686⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5464 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6302 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,(R (R Z7048 u44 44) u82 82),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35364 ok35364)
