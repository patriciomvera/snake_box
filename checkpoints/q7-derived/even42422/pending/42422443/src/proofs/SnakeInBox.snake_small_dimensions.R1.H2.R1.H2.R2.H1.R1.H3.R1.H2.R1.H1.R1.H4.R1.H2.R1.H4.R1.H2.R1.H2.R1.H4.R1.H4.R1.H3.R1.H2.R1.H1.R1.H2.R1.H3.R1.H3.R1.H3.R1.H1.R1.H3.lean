import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s30694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 7748542335944778924082) (lf 57349)) (node (lf 10847144907794660253702) (lf 9150512881256066826256) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132727140427) (lf 1135020364117164108) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781927) (lf 1044946171204460618) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342520453) (lf 3227987) (lf 8117504248913009967172) (lf 11342520453)) (node (lf 25841409253391) (lf 9298113862040845713436) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 882780300131205128) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584194641) (lf 74774038609928) (lf 7584194641) (lf 7584194641))) (node (node (lf 114909770817673) (lf 734172510832263184) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 9298023799943902789678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 189124053745748) (lf 107758515421204) (lf 189124053745748) (lf 189124053745748)) (node (lf 16577781975) (lf 9002920912068589207564) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 1008919577168183374) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 138551351017536) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 882810542673657912) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 111057922768916) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597575) (lf 3244337) (lf 7674692312553558081592) (lf 1597575)) (node (lf 335911) (lf 9298275985030361579536) (lf 335911) (lf 335911)) (node (lf 51132458639373) (lf 1117015860944044108) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 1099000918584492112) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624500363) (lf 3293533) (lf 8117504252211544850506) (lf 13624500363)) (node (lf 4362412049) (lf 7084387486198430908456) (lf 4362412049) (lf 4362412049)) (node (lf 1744981) (lf 74774039224328) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 891787500258377736) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 819747502097350696) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 8855392014166615818286) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 127556167467028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 1044926379994693652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990895282853224588) (lf 92368640737296) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 614467) (lf 8855446067257749012544) (lf 614467) (lf 614467)) (node (lf 876645) (lf 891820484734795844) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 9002812839971183280166) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 565253) (lf 3440961) (lf 8560199078488010473528) (lf 565253)) (node (lf 7046766601) (lf 9297942725255005323292) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125297862) (lf 8855401042256591503444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 1044957723861254236) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3260777) (lf 1044956067077619804) (lf 702640716170477700)) (node (lf 16308986035) (lf 119858042454056) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045637) (lf 909804096918732812) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 891789696731086860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1499287) (lf 1116988373153112110) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 116560447045686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 1004418176765280294) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 882806686598234132) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 6863008529720864587792) (lf 1826967) (lf 1826967)) (node (lf 1026937276495052932) (lf 119860592590926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925315) (lf 107764958199876) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 8560280133385698639910) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 8560172059089269456956) (lf 11208417415)) (node (lf 15772016811) (lf 116558702215196) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473473078771788) (lf 105012756471820) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16175194347) (lf 7305541231908302716936) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 3309943) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 7822239238048180518958) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667543) (lf 1099000914021089292) (lf 7986667543) (lf 7986667543)) (node (lf 16980549861) (lf 9002839847275296391180) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107144219) (lf 13825761358) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656265465914) (lf 12482871354) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103053766813) (lf 882810542271004722) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 103361341259796) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1581217) (lf 9150449830861283524624) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 1044943972181205062) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 7231952437086679138354) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 7748569357542543196210) (lf 90119)) (node (lf 127005338443943) (lf 8855391997673941401616) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710789) (lf 1080980466318344268) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 122609103372362) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885787659) (lf 3178841) (lf 945863681135755332) (lf 2885787659)) (node (lf 131403384971431) (lf 8265123215508996046876) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222074355730) (lf 909832137216704520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731804368) (lf 7231925392399170682888) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233928) (lf 837759150552727568) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558569) (lf 117659421818926) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961242) (lf 122608834625556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 8560235083095773691916) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 1008923977362178134) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1080969471202000960) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 1004418177973239864) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 114356457701396) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3506487) (lf 8117450199120411656248) (lf 1335443)) (node (lf 3825541159) (lf 92369446043676) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 7896161339924160348238) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992019110461608) (lf 1044950575089516626) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42333143932939) (lf 3408225) (lf 945866979670638666) (lf 42333143932939)) (node (lf 1369129474180055056) (lf 9150422822457658785832) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 5704933397) (lf 105012755857420) (lf 5704933397) (lf 5704933397)) (node (lf 16846332147) (lf 9002920909869565952008) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243008891726479364) (lf 13087604776) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515689) (lf 8855446057362144362542) (lf 1515689) (lf 1515689)) (node (lf 53332555817045) (lf 7248535572) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 936842186350477332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86441664369572614215221262) (lf 9150341744470226436112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 9298239982621621616704) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1004413780731969604) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 8560118003799113007142) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 107761535877253) (lf 3178821) (lf 936849884811231288) (lf 107761535877253)) (node (lf 128105521160329) (lf 9150404801462079504412) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 9298167936022699835476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792478797) (lf 1098999263142862940) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301985295) (lf 3195245) (lf 5301985295) (lf 5301985295)) (node (lf 12685090995) (lf 138549740404776) (lf 12685090995) (lf 12685090995)) (node (lf 121510330785989) (lf 945832893937762316) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936101522781798484) (lf 1098955282677137420) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 12886237248) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 136351656640566) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556749) (lf 1098983323579875366) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315707) (lf 945857082320945172) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 102264245534736) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 138552290541646) (lf 56630687883271) (lf 56630687883271)) (node (lf 8929278100447367282850) (lf 1098986069003329604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 9002812842170206535722) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3359055) (lf 936852083834486844) (lf 1122313)) (node (lf 8633913991695749628042) (lf 131951865233436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 120959097626716) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 630578721870413832) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 7822257252446690033710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 122606955347988) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147507) (lf 7748515293456293724172) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361547) (lf 14362632278) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 138550948364346) (lf 12685107357) (lf 12685107357)) (node (lf 139103053717661) (lf 1004411580500721714) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 936856480001851412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15101075617) (lf 116557896908816) (lf 15101075617) (lf 15101075617)) (node (lf 99739700883462732043010058) (lf 131956428636256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 122608834936902) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 7453367409167124955186) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 8117513246216660074546) (lf 1106053)) (node (lf 127005875364007) (lf 8855401004873196158992) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1080981565829988428) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282196222757368004648) (lf 1004418179583852624) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9597722763) (lf 3293529) (lf 9003002007648207601732) (lf 9597722763)) (node (lf 1071961176664227982) (lf 783718699239850024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 945830694914506760) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731804368) (lf 9002812823478508863496) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1812111379) (lf 1008895936393117712) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262908968) (lf 136351119769646) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 138003542139091) (lf 114355585286164) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034805) (lf 1044912086612508684) (lf 8658034805) (lf 8658034805))) (node (node (lf 121508719730843) (lf 85771570872336) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362575929) (lf 8265069192104676802624) (lf 4362575929) (lf 4362575929)) (node (lf 123709890896033) (lf 1098979471933562936) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023663) (lf 1098993765584617492) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 7453376419664914595896) (lf 1409359877)) (node (lf 466985) (lf 9297915703657241051164) (lf 466985) (lf 466985)) (node (lf 114912858300615) (lf 8043744299713359953998) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 115455969452114) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474035109892) (lf 3539297) (lf 1044946171472969802) (lf 9887797112474035109892)) (node (lf 1466419) (lf 7822284270745919422504) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 860285394758287372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 8560280116893024223240) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 1080971124227833896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 9298239972726016966702) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294605) (lf 134155384815636) (lf 51133398294605) (lf 51133398294605)) (node (lf 1121531563521933496) (lf 891810587452260372) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1564833) (lf 95667175669776) (lf 1564833) (lf 1564833)) (node (lf 11953868503918561476612) (lf 14362001484) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990885) (lf 945863680263340100) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 8560172046994641551398) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 945857084065988664) (lf 2617434119)) (node (lf 127555698237576) (lf 7822284264148849655836) (lf 127555698237576) (lf 127555698237576)) (node (lf 44535523155985) (lf 8855446079352376918102) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148749317144652) (lf 127558314983528) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 12617973938) (lf 8855392010868080934952) (lf 12617973938) (lf 12617973938)) (node (lf 1098999269653364932) (lf 1044940126306500620) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114419) (lf 7748434228663000907788) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416458889) (lf 1008913531800387648) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029082) (lf 1135007169977614390) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983244) (lf 882798991828877354) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9298289549712696230074) (lf 1098979471933243412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346513) (lf 9150422809263519252496) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 131955623329876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 936857580520210502) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 8117396148228301717546) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188972292462395396) (lf 3178833) (lf 8560181070686570725444) (lf 1188972292462395396)) (node (lf 1392780) (lf 981870486714155036) (lf 1392780) (lf 1392780)) (node (lf 131956429430990) (lf 74773166194696) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040714415) (lf 846751500763037704) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669491) (lf 9297996778346138517550) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 122607492284436) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 9002893890470824935436) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 15033983072) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 12885524544) (lf 16980123837) (lf 16980123837)) (node (lf 1135030266232520860) (lf 1004423675128807474) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606779068) (lf 107759387836436) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 19596115972) (lf 131951059927056) (lf 19596115972) (lf 19596115972)) (node (lf 129207314800843) (lf 138554572243056) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 936859779543466058) (lf 6912794663) (lf 6912794663)) (node (lf 3293463) (lf 8560172053591711318066) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 9003001997752602951730) (lf 1597573)) (node (lf 8486285992611741450374) (lf 9150593946049359642640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625501773) (lf 1080983764853276748) (lf 59929625501773) (lf 59929625501773)) (node (lf 132506789404841) (lf 1044957723055947856) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3490139) (lf 7674755370644922777670) (lf 11476787339)) (node (lf 7583686697) (lf 100066832859176) (lf 7583686697) (lf 7583686697)) (node (lf 8043744303020015894674) (lf 1004423672310235144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255348851) (lf 7748515291257270468616) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 1116999919636250640) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719529) (lf 1080959575597350958) (lf 106115288719529) (lf 106115288719529)) (node (lf 138003407855819) (lf 122609640030228) (lf 138003407855819) (lf 138003407855819)) (node (lf 8121032761) (lf 846767993437601812) (lf 8121032761) (lf 8121032761))) (node (node (lf 846764701413228684) (lf 9150287701274697891856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620231151776) (lf 8855392024062220468288) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153045214564941984) (lf 990895278490615868) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 1099005860212703252) (lf 1958079) (lf 1958079)))) (node (node (node (lf 106501) (lf 3277117) (lf 9002902921859335503928) (lf 106501)) (node (lf 7046897705) (lf 7822203199355556839452) (lf 7046897705) (lf 7046897705)) (node (lf 114912858267791) (lf 9298122896727891165262) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 3342691) (lf 8560280156475442823248) (lf 86321394720901)) (node (lf 12550856883) (lf 11274911784) (lf 12550856883) (lf 12550856883)) (node (lf 6241820693) (lf 1004410478438940684) (lf 6241820693) (lf 6241820693)) (node (lf 9224480056519836713138) (lf 801717702841499660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 11677491246) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 105565330604086) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398229021) (lf 882796792805621798) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615707) (lf 990889780730806292) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 8264925050528321617936) (lf 1564827) (lf 1564827)) (node (lf 125908377182341) (lf 16643981388) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 1044942872669356095) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 8560199068592405823526) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 9003002001051137835064) (lf 11208302727)) (node (lf 1342130966160039946) (lf 9150449837458353291292) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62128917192781) (lf 9298239994716249522262) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 134148204101727) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3277173) (lf 13892706439) (lf 13892706439)) (node (lf 16376103096) (lf 9150666016837537234984) (lf 16376103096) (lf 16376103096)) (node (lf 134155184283844) (lf 76973062479884) (lf 134155184283844) (lf 134155184283844)) (node (lf 16980582645) (lf 7674674273965792755724) (lf 16980582645) (lf 16980582645))) (node (node (lf 12349259912) (lf 1116998268757762112) (lf 12349259912) (lf 12349259912)) (node (lf 35738222026781) (lf 864793388137316410) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 1004418177033715754) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 936852081955274772) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805813393) (lf 7822284257551779889168) (lf 10805813393) (lf 10805813393)) (node (lf 963883583311200390) (lf 123159664394326) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 893029) (lf 1004418178912763974) (lf 893029) (lf 893029)) (node (lf 3178765) (lf 8560199070791429079082) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454791) (lf 3293521) (lf 8117477227315245695044) (lf 92918464454791)) (node (lf 3154468903) (lf 7896134290838605381660) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430928) (lf 860280996443275272) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584211053) (lf 936823494652624904) (lf 7584211053) (lf 7584211053))) (node (node (lf 114908697059465) (lf 3408255) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 7896071250339426730030) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967255) (lf 105015977410580) (lf 8120967255) (lf 8120967255)) (node (lf 16712130775) (lf 7748542315054057996300) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 16644595832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 119859653066816) (lf 16980091037) (lf 16980091037)) (node (lf 794719) (lf 1098976173398417458) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 1098987168514752532) (lf 1007735) (lf 1007735))) (node (node (lf 19596607492) (lf 1080943082922934288) (lf 19596607492) (lf 19596607492)) (node (lf 1053955576127045770) (lf 981897974504865868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257831) (lf 1004418179181199434) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 8117459203021131530290) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 8117477217419641045042) (lf 90117)) (node (lf 10847144912192706764806) (lf 9298086833846011674640) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59928820162635) (lf 963886874261880908) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 1044957722653294666) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342585993) (lf 3277139) (lf 8560226106682844512324) (lf 11342585993)) (node (lf 61026049810471) (lf 8043744272225569259548) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 891817738707189768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584161873) (lf 1098953083653881864) (lf 7584161873) (lf 7584161873))) (node (node (lf 720655664502898824) (lf 756694357259911184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 11677564974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 189124053827670) (lf 122608700391444) (lf 189124053827670) (lf 189124053827670)) (node (lf 16577781943) (lf 8117504218126684389388) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 1080977171206242382) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 927847081589702720) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 882806688410271800) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 1098989367538040852) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3162419) (lf 7453367412465659838520) (lf 1204363)) (node (lf 3825541159) (lf 6715371533333206204444) (lf 3825541159) (lf 3825541159)) (node (lf 59928551661581) (lf 1135030259721961548) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 990907379560972370) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7453250302387237781643) (lf 3342685) (lf 8560226109981379395658) (lf 7453250302387237781643)) (node (lf 7583834153) (lf 102265856147496) (lf 7583834153) (lf 7583834153)) (node (lf 6241820755) (lf 1098983321566609416) (lf 6241820755) (lf 6241820755)) (node (lf 7718199347) (lf 9002902895471056437256) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 864783498371137576) (lf 14161240211) (lf 14161240211)) (node (lf 12953526441) (lf 9298113871936450363438) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029609626) (lf 127550328922132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 1098969576328445972) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778273) (lf 756683907336044560) (lf 778273) (lf 778273)) (node (lf 680003) (lf 9150593972437638709312) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1004411581708681284) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 7231952430489609371686) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 909828287046959160) (lf 9463472261)) (node (lf 101716168335497) (lf 7084369465202851627036) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 9150548947436481200212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1126030764498567338) (lf 120959097733212) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1171471) (lf 3309929) (lf 9003056064037875679324) (lf 1171471)) (node (lf 16308920467) (lf 123156577386536) (lf 16308920467) (lf 16308920467)) (node (lf 51132995510293) (lf 1004413776973873164) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 909804095509004300) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1761431) (lf 1116999921649516590) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 117659958689846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057741) (lf 990883183862710310) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599003) (lf 891813885987192852) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 100065222246416) (lf 1564815) (lf 1564815)) (node (lf 1026937276495052932) (lf 123159127523406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 107759388057668) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 1044926380263669798) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 9002893916859104002108) (lf 13355901063)) (node (lf 12550758539) (lf 117658213859356) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632502292496) (lf 12818571284) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175194343) (lf 7453115184498247565320) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973577) (lf 3424633) (lf 1140973577) (lf 1140973577)) (node (lf 65424633258023) (lf 8264961095818015064110) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 105014500835348) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549845) (lf 7305793435686459179020) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959644179) (lf 13826023502) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656064114716) (lf 123157785346106) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103322218709) (lf 882803389875388466) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067245789) (lf 1098981670956531732) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1843361) (lf 9298023783451228373008) (lf 1843361) (lf 1843361)) (node (lf 50033081294923) (lf 131956025983066) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241477) (lf 1044957722384859206) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 9002839868166017318962) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 8117504239017405317170) (lf 155655)) (node (lf 100616656707719) (lf 9298113855443775946768) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336231399437) (lf 1135023662652096588) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860044900) (lf 1098989367538212938) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033271307) (lf 3211609) (lf 9002956971651933814852) (lf 5033271307)) (node (lf 855780147877691534) (lf 9298140883638609985564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953392339) (lf 909801897895477256) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541480) (lf 7453286321284087955464) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 936836693155217544) (lf 864780748316999696) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524816023607) (lf 119858445107246) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 111063492804628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147509) (lf 945832894810177548) (lf 8121147509) (lf 8121147509))) (node (node (lf 85837127663781805736280076) (lf 1080987066810892384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1116998268757835840) (lf 1564855) (lf 1564855)) (node (lf 6510321745) (lf 990893079265796152) (lf 6510321745) (lf 6510321745)) (node (lf 2056431) (lf 1098992666072973332) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 8560172056890246201400) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 7822176177757792567324) (lf 2751782921) (lf 2751782921)) (node (lf 61028331806791) (lf 8043735292514105196622) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117020816129425576) (lf 1044950569250971730) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42333143965709) (lf 3473761) (lf 9002956974950468698186) (lf 42333143965709)) (node (lf 1369155863667130408) (lf 9297996775047603634216) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 51132995625029) (lf 76972189450252) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 9002947931467330224136) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 92369916100648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622825) (lf 9150593962542034059310) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817037) (lf 14966161428) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410315284712) (lf 1044928579017981972) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319067) (lf 9297915697060171284496) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 9298276011418640646208) (lf 1728707) (lf 1728707)) (node (lf 13060808272824844976194) (lf 936856487451033668) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034753) (lf 828753598149492774) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3195205) (lf 9002947957855609290808) (lf 1105927)) (node (lf 101166412513416) (lf 102265050841116) (lf 101166412513416) (lf 101166412513416)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 1099000919389798492) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 3244397) (lf 9731956875) (lf 9731956875)) (node (lf 16443187379) (lf 954855485617045544) (lf 16443187379) (lf 16443187379)) (node (lf 134705007206611) (lf 1004418175020449804) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250566740) (lf 6567788564747913576460) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642887) (lf 12885450816) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 138550679928886) (lf 138001394393259) (lf 138001394393259)) (node (lf 51132995575837) (lf 1098969576328912934) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250203) (lf 990893079265738772) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830097) (lf 7600896307069098344464) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 117661971955796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876069) (lf 1099000917779185732) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7231952432688632627242) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 3408207) (lf 8560280145480326545468) (lf 9740061023700435124228)) (node (lf 12684976269) (lf 136349911810076) (lf 12684976269) (lf 12684976269)) (node (lf 123709085573265) (lf 12818677855) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943791) (lf 9002641686692668473352) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 3375485) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 8264979110216524578862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 97860763140116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 8117450174931155845132) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 14362894422) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 1008908577555447866) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520916) (lf 1004417078058942514) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606975708) (lf 945863679390810132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368227) (lf 117657408552976) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 136354475212896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 1098987173548294214) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 7674728338052042227762) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 8560235103986494619698) (lf 1138821)) (node (lf 127005338427527) (lf 9150548910053085855760) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132727140421) (lf 1117010363385823308) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282196226605860044840) (lf 990906273606893648) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10403029131) (lf 3342681) (lf 1044942872938086468) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 7822203205952626606120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 1004418174752014344) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663492304) (lf 8560117987306438590472) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 3422724115) (lf 1008913528579162128) (lf 3422724115) (lf 3422724115)) (node (lf 12416639145) (lf 138550143057966) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 122609505796116) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121131113) (lf 9003056020057410568204) (lf 8121131113) (lf 8121131113))) (node (node (lf 103914654638221) (lf 702640711807500304) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 9150512907644345892928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345474209) (lf 882810542942093372) (lf 141302345474209) (lf 141302345474209)) (node (lf 2023647) (lf 1044956066809085972) (lf 2023647) (lf 2023647)))) (node (node (node (lf 73733) (lf 3473723) (lf 7674737348549831868472) (lf 73733)) (node (lf 335881) (lf 7084333436405832597532) (lf 335881) (lf 335881)) (node (lf 131405666967755) (lf 8265105228598277226574) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742795) (lf 122609640243282) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3162467) (lf 9003056054142271029322) (lf 86321394720907)) (node (lf 1378133375436873746) (lf 8855301938875533361192) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 64327135158293) (lf 860288693293219852) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 9003056017858387312648) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039678521843716) (lf 1134999476013858856) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16711622825) (lf 9298276001523035996206) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 860285396503117862) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315186360) (lf 909824986230177812) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1826977) (lf 783705505100316688) (lf 1826977) (lf 1826977)) (node (lf 11953940561512599404548) (lf 14630469708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876163) (lf 1004418178778546244) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 9002893904764476096550) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 9002956965054864048184) (lf 4765048839)) (node (lf 1400875) (lf 8043645193033766928412) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 9150593984532266614870) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314408012) (lf 1099005865245966440) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11745222795) (lf 3424627) (lf 11745222795) (lf 11745222795)) (node (lf 134153036562610) (lf 9298113868637915480104) (lf 134153036562610) (lf 134153036562610)) (node (lf 120960574963908) (lf 1044912086343999500) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980549875) (lf 9002812825677532119052) (lf 16980549875) (lf 16980549875))) (node (node (lf 101165808402568) (lf 1080969474624847936) (lf 101165808402568) (lf 101165808402568)) (node (lf 9224227824150619963546) (lf 7896134305132256542774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105180088500219139439820828) (lf 891817740988891178) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2072701) (lf 882808885621522452) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 9297996761853464100880) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 136353669906516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 860261) (lf 1004417079401119814) (lf 860261) (lf 860261)) (node (lf 3211529) (lf 7674692304856976687146) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972292932182022) (lf 3211601) (lf 891820485607211076) (lf 1188972292932182022)) (node (lf 12617859212) (lf 1008892084881031196) (lf 12617859212) (lf 12617859212)) (node (lf 123159329751184) (lf 122604673466376) (lf 123159329751184) (lf 123159329751184)) (node (lf 8855513644349823500462) (lf 882780298318872584) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107859607) (lf 105564793733166) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 105015708942356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 7453376395475658784780) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12550627467) (lf 16107462768) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 113262583201856) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135028616763703452) (lf 1044940128856637490) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054572732) (lf 1098986069003108372) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 19596607528) (lf 136349106503696) (lf 19596607528) (lf 19596607528)) (node (lf 120410416439435) (lf 138555109113976) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040927463) (lf 1004417079669555274) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 882803390747803698) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 9003056040948131495986) (lf 1138823)) (node (lf 8486322021408760414342) (lf 9298167898639304491024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140365) (lf 1117012562409111628) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835915945) (lf 114356457824336) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624270987) (lf 3178845) (lf 909835983628353606) (lf 13624270987)) (node (lf 4362461201) (lf 819747496258879528) (lf 4362461201) (lf 4362461201)) (node (lf 8929188018558074372242) (lf 1044940126038065160) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 8560172030501967134728) (lf 7852679251) (lf 7852679251))) (node (node (lf 82814444134824463330082835) (lf 1134996725959720976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526455) (lf 1135002771931103278) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 120959097602068) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 882796790993436692) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990879889489084556) (lf 9297861653864642740240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 9298113881832055013440) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005126304) (lf 1044938474623066172) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445859000902036996286) (lf 134148204101652) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 7674755362948341383224) (lf 4630618117)) (node (lf 7046766601) (lf 8264925057125391384604) (lf 7046766601) (lf 7046766601)) (node (lf 131405532717255) (lf 9150593980134220103758) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 1044956066809086015) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 3178857) (lf 990906274479308880) (lf 9731940485)) (node (lf 12282388627) (lf 113260972589096) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 891789698409218060) (lf 7852433477) (lf 7852433477)) (node (lf 2007157) (lf 828739301008375820) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 1008913530592428078) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 67623924949035) (lf 864791189114060854) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 1004410480183771174) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 1044932977064558612) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 8855220860888101011472) (lf 1826971) (lf 1826971)) (node (lf 125358554259650) (lf 16912449612) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892547) (lf 1044942878508122180) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 909818391442309158) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 1044936275868319800) (lf 13355786375)) (node (lf 1342130966965346314) (lf 9298023790048298139676) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 53331750395921) (lf 9298276023513268551766) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211023) (lf 134155384815724) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3309941) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 122604942622732) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 7748461250260765179916) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101165808402568) (lf 1116999922857476160) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723839311931) (lf 8855301948771138011194) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977949) (lf 1004423674591936554) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 945859281344233492) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329821) (lf 7896071233846752313360) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177349128326) (lf 131955757547606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564549) (lf 990900776048754758) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 909820590465564714) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520455) (lf 3342673) (lf 8560199085085080240196) (lf 11342520455)) (node (lf 3154468879) (lf 7896161312436369653788) (lf 3154468879) (lf 3154468879)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 945830694041583624) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 88520417976457) (lf 3441023) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968320663) (lf 8265006131814288850990) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967253) (lf 103360468844564) (lf 8120967253) (lf 8120967253)) (node (lf 16712130743) (lf 8117477196528920117260) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 123158187999296) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 1098983324385181746) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 936859778536783892) (lf 1007711) (lf 1007711))) (node (node (lf 1368103) (lf 1116971880478769168) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1008919572671742028) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911047) (lf 990902975072010314) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 8560181060790966075442) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 8560199075189475590194) (lf 155653)) (node (lf 100617059377319) (lf 7896161305839299887120) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921869) (lf 981901273039798348) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 111063493083210) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756683911430455428) (lf 3293523) (lf 936856481880997956) (lf 756683911430455428)) (node (lf 91277957943849737030778894) (lf 8265105201110486532124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438002440724053245970) (lf 891787499385962504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192074449) (lf 6789149491433807593480) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936828446616682632) (lf 878297594512916496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 113261375242286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 108864469516308) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 8560226075896518934540) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 1117009268907638868) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 954868679756578880) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 1004410481391730744) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 990906273405468692) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3408183) (lf 7674728341350577111096) (lf 1335435)) (node (lf 2751782921) (lf 6862945485923151052828) (lf 2751782921) (lf 2751782921)) (node (lf 59929625468941) (lf 1117024657037197388) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117024664621465828) (lf 990907373118521426) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 3318163) (lf 936859780415881290) (lf 1155085)) (node (lf 7583637521) (lf 7822257249148155150376) (lf 7583637521) (lf 7583637521)) (node (lf 5704933445) (lf 1098953083654496264) (lf 5704933445) (lf 5704933445)) (node (lf 111830139851395719213236274) (lf 8560199052099731406856) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161436819) (lf 878307491728326696) (lf 14161436819) (lf 14161436819)) (node (lf 1581241) (lf 8855401021365870575662) (lf 1581241) (lf 1581241)) (node (lf 9224371956382669815962) (lf 127558314950676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 801734195516096532) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221207) (lf 7822176171160722800656) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 909834889686761540) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 7674674288259443916838) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 9002920936257845018680) (lf 13221568645)) (node (lf 128105521160359) (lf 100066027552796) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 9298122900026426048596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930667) (lf 120953527591004) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154255887) (lf 3342697) (lf 1099005860212736104) (lf 3154255887)) (node (lf 133602945163411) (lf 131952670539816) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045589) (lf 936825694683004940) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681428) (lf 1044912086343385100) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282159251) (lf 12215148598) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 123157516910646) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555702301) (lf 1004423674323501094) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980598971) (lf 909828284765110292) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 9297978747454954586128) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 122608700719172) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 9003056034351061729318) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 8560199080687033729084) (lf 13356032135)) (node (lf 15772115115) (lf 119857237147676) (lf 15772115115) (lf 15772115115)) (node (lf 12396716465226540220432) (lf 122608700391487) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194319) (lf 8117197971152999383048) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 3449251) (lf 5435957263) (lf 5435957263)) (node (lf 65424633159703) (lf 7084387489496965791790) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 122606686879764) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 7453367388276404027404) (lf 16443547861) (lf 16443547861))) (node (node (lf 6107389979) (lf 14228414548) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656265465884) (lf 131953878499386) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 123709890928797) (lf 1004410480989077554) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 891820483057057812) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953329809) (lf 9664299024) (lf 12953329809) (lf 12953329809)) (node (lf 58829174317131) (lf 136354072559706) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443547845) (lf 108864469827654) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 7674692309255023198258) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 8560226096787239862322) (lf 155659)) (node (lf 127005875314855) (lf 8043744265628499492880) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625469003) (lf 981902372551442508) (lf 59929625469003) (lf 59929625469003)) (node (lf 108807751488355205487820840) (lf 1099000918181838922) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885902347) (lf 3227993) (lf 8560280149878373056580) (lf 2885902347)) (node (lf 1071961176664260774) (lf 7084333443002902364200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092925651) (lf 936823495659749384) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124957392) (lf 7748434226463977652232) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1204243) (lf 878307490117713936) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 123156980039726) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825607806998102042) (lf 111057050353684) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528440393785) (lf 8560280119092047478796) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 103914386186381) (lf 6862891436130552741904) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 1135012667535753280) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 1044940129259290680) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 1044950569250865172) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3359035) (lf 882806689282687032) (lf 1089541)) (node (lf 7046766631) (lf 8855193845887406506012) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 8265096221399022469198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621465768) (lf 1044957723190165586) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 8560280153176907939914) (lf 81000833945388945089052676)) (node (lf 1369155862459121680) (lf 105564391079976) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 51132995624981) (lf 122604941901836) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 8560235080896750436360) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678521843730) (lf 1008898686447255592) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 2039993) (lf 9298167915131978907694) (lf 2039993) (lf 2039993)) (node (lf 68725987057755) (lf 134153237331988) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 1098971775351734292) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319063) (lf 6862972500923845558288) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 13825065036) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 936856481008582724) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 7674692302657953431590) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 8117513249515194957880) (lf 2617319431)) (node (lf 127555698237606) (lf 105563585773596) (lf 127555698237606) (lf 127555698237606)) (node (lf 53331750412365) (lf 8855419057754612645974) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 127556167499880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956871) (lf 3342701) (lf 9731956871) (lf 9731956871)) (node (lf 16443220147) (lf 1080956277062467624) (lf 16443220147) (lf 16443220147)) (node (lf 134704470319301) (lf 990868890211549196) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 8560036924712169029644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 13087801408) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 1008906378532192310) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 1099000915765919782) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 1044936275599491092) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346525) (lf 7822257235954015617040) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 119860995244116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315726437) (lf 909835982755938374) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 7453313361573549899818) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188959098322862084) (lf 3457359) (lf 1044938474891575356) (lf 1188959098322862084)) (node (lf 12617859212) (lf 138548935098396) (lf 12617859212) (lf 12617859212)) (node (lf 132505178595473) (lf 630578720997998600) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 801715503818244104) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 8855274920576303972398) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 105015306240020) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 8560172032700990390284) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 14631329882) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 1116994970222952506) (lf 16980091067) (lf 16980091067)) (node (lf 1008927827197329564) (lf 1004418177570586674) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609606975676) (lf 990899676335603732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1400995) (lf 119856431841296) (lf 1400995) (lf 1400995)) (node (lf 99740291233316286277107722) (lf 138553498501216) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047274535) (lf 1098987168514957382) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 7748515314347014651954) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 9002956961756329164850) (lf 1204357)) (node (lf 6715398561535624495238) (lf 9298122862643030704144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162629) (lf 1135024762163740748) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860028456) (lf 1004423677142073424) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476770955) (lf 3359067) (lf 9003056050843736145988) (lf 11476770955)) (node (lf 4362461225) (lf 8855220874082240544808) (lf 4362461225) (lf 4362461225)) (node (lf 120410953375891) (lf 990896930509520904) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 9002839845076273135624) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 5570207763) (lf 5570207763)) (node (lf 1515703) (lf 927837185985052718) (lf 1515703) (lf 1515703)) (node (lf 138003542139083) (lf 115461539381268) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 1098955282677858316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506840682637) (lf 7895909104260166680592) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305118368) (lf 8043735284817523802176) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153045214564942032) (lf 882808887433527356) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023615) (lf 1098999263142838292) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7748524324844804292664) (lf 4630585349)) (node (lf 860201) (lf 95667980976156) (lf 860201) (lf 860201)) (node (lf 114912858300559) (lf 8855401038958056620110) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 1098993770618060882) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 3195235) (lf 1098989367538319434) (lf 9731940491)) (node (lf 1378164161762451474) (lf 9150449844055423057960) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 6241820741) (lf 882810539720867852) (lf 6241820741) (lf 6241820741)) (node (lf 16846315699) (lf 1098953083654602760) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 878307492130979886) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 1004400584578973734) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410180968632) (lf 936846584397053972) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1269911) (lf 7822203192758487072784) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 15033172044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876131) (lf 990899676537126980) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 7674737338654227218470) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 8560280143281303289912) (lf 9597689991)) (node (lf 1342104577880973322) (lf 8265006121918684200988) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 53331750412305) (lf 9298167937122211463254) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788191944845590604) (lf 1099005860212703327) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706443) (lf 3178869) (lf 13892706443) (lf 13892706443)) (node (lf 16376070322) (lf 8265105207707556298792) (lf 16376070322) (lf 16376070322)) (node (lf 134155184283858) (lf 1044957718492545036) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443662549) (lf 7231952416195958210572) (lf 16443662549) (lf 16443662549))) (node (node (lf 10738647176) (lf 1080969471201927232) (lf 10738647176) (lf 10738647176)) (node (lf 9224227823600260169882) (lf 8265105215404137693238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105181121531399715726983196) (lf 1004411579963850794) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727732084845) (lf 891816085010481172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6510092321) (lf 105562780467216) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 138552693194836) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 945864786217418822) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 8560172049193664806954) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972292932182020) (lf 3244369) (lf 7674755369545411149892) (lf 1188972292932182020)) (node (lf 1540236) (lf 1116978477548535836) (lf 1540236) (lf 1540236)) (node (lf 131955422773392) (lf 860278797419986952) (lf 131955422773392) (lf 131955422773392)) (node (lf 1974385) (lf 891787497707831304) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 3359103) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 864786791067549742) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 101161445556244) (lf 6510272597) (lf 6510272597)) (node (lf 16712130803) (lf 891789699281633292) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 16107724912) (lf 14698111115) (lf 14698111115)) (node (lf 1548445) (lf 116561118134336) (lf 1548445) (lf 1548445)) (node (lf 1135030266232471708) (lf 1044957721042681906) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609204125884) (lf 1044943972181000212) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160535408869380) (lf 138548129792016) (lf 160535408869380) (lf 160535408869380)) (node (lf 1053962173398212802) (lf 954876376337989708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577798375) (lf 945866985240674378) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 9002893911361545863218) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1098976173398786098) (lf 1204359)) (node (lf 8486322024707295297670) (lf 9150666003643397701648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 1135026961187029068) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 122609506025552) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476885643) (lf 3244381) (lf 8560280150977884684358) (lf 11476885643)) (node (lf 7583834159) (lf 8855256902879259574312) (lf 7583834159) (lf 7583834159)) (node (lf 8929206032956583854226) (lf 1044909887320743944) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 882780301003620360) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 13087506460) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 8265069182209072152622) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 120952655151124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 936839987327189012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990895282853224602) (lf 6420223621556246741008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 565315) (lf 8265105220901695832128) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 1098981670956818492) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105473) (lf 7231925408891845099558) (lf 2105473) (lf 2105473)))) (node (node (node (lf 172037) (lf 3375425) (lf 7748542339243313807416) (lf 172037)) (node (lf 3825541129) (lf 8855220867485170778140) (lf 3825541129) (lf 3825541129)) (node (lf 113813078204559) (lf 9150666037728258162766) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 1044956072647655516) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537279629) (lf 3211625) (lf 9003056057440805912656) (lf 10537279629)) (node (lf 16308953267) (lf 116559507521576) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 1004411577950584844) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867123) (lf 846753699786293260) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237139) (lf 1080959575597277230) (lf 1237139) (lf 1237139)) (node (lf 94902964506261946789871642) (lf 8265006136212335362102) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555767885) (lf 1004411579695415334) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255135803) (lf 1098976173398310932) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 9150368766067990708240) (lf 1237135) (lf 1237135)) (node (lf 116561454579844) (lf 116562057658446) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892515) (lf 1044942872669577284) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 8560226090190170095654) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 9003056044246666379320) (lf 11208351879)) (node (lf 12550791339) (lf 10469605404) (lf 12550791339) (lf 12550791339)) (node (lf 62127843418129) (lf 9150593986731289870426) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 630578715964833800) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 9298275998224501112872) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151175) (lf 1098983321835044876) (lf 5839151175) (lf 5839151175)) (node (lf 16712114405) (lf 8560117989505461846028) (lf 16712114405) (lf 16712114405))) (node (node (lf 12349341832) (lf 1335372) (lf 12349341832) (lf 12349341832)) (node (lf 68723570860061) (lf 9150449853951027707962) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 1099000916034355242) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419804) (lf 990895278289027092) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15100813469) (lf 8265006115321614434320) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575395639430) (lf 136353804124246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958565) (lf 1004423676470984774) (lf 958565) (lf 958565)) (node (lf 3260685) (lf 8560235099588448108586) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9731907717) (lf 3162451) (lf 909834884116725828) (lf 9731907717)) (node (lf 7449468971) (lf 8043735265026314502172) (lf 7449468971) (lf 7449468971)) (node (lf 50033618231379) (lf 860288693024784392) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 990866690986377224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697043081) (lf 3473791) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 8855301942174068244526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956272724) (lf 122608163454996) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577880279) (lf 8560199054298754662412) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537051025429) (lf 123156241842252) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1098976173398679602) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 945866977925742612) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 30239724216359) (lf 8265069165716397735952) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1080977167783411788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 1004423676739420234) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 9002902918560800620594) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 9002920932959310135346) (lf 548869)) (node (lf 96218610196615) (lf 8265096187314162008080) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458688581) (lf 1008922871206674508) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908841) (lf 111057922941002) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3342675) (lf 8560235113882099269700) (lf 1138699)) (node (lf 96218744414351) (lf 8855401011470265925660) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020455122562727954) (lf 1004411577682149384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419314385) (lf 8560036922513145774088) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 936836693155233932) (lf 819744752043212816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515577) (lf 116559910174766) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 108858027065364) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 936825695555420172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 1008923975214694486) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 1008911876090331200) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 945860937456959544) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 1044949469739221012) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3424567) (lf 7748515317645549535288) (lf 1597579)) (node (lf 7046766631) (lf 7084306414808068325404) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 1135043453861691468) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 1004423677276291154) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 15944059559947) (lf 3375457) (lf 8560235117180634153034) (lf 15944059559947)) (node (lf 7583834129) (lf 8855274917277769089064) (lf 7583834129) (lf 7583834129)) (node (lf 7852433491) (lf 1099000913752653832) (lf 7852433491) (lf 7852433491)) (node (lf 16577896691) (lf 909801898767892488) (lf 16577896691) (lf 16577896691))) (node (node (lf 945853788618670227) (lf 11275624488) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711688377) (lf 8265123225404600696878) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 12818677780) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 846770192460890132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778267) (lf 8855193839290336739344) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 9150666030031676768320) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 909834883244310596) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 8117396146029278461990) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 8560226100085774745656) (lf 13221601413)) (node (lf 128104447402121) (lf 819740899189112860) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 8265123246295321624660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722712141) (lf 122610311331932) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301739535) (lf 3178861) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 136350717116456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 945860934504169484) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 76973061865484) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 13087752250) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 131953610063926) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 91266713640998) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 936849882931986452) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 7084387473004291375120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 136353267253326) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 7231925411090868355114) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 8560226102284798001212) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 123155772080156) (lf 15771984011) (lf 15771984011)) (node (lf 12396716473473078771728) (lf 107764958093380) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194287) (lf 8559919828922833928200) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143082815497) (lf 3187075) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855654) (lf 102266258800686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 105014769303572) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618513108) (lf 7674728317161321299980) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537361555) (lf 14228676692) (lf 10537361555) (lf 10537361555)) (node (lf 1548475) (lf 136351925076026) (lf 1548475) (lf 1548475)) (node (lf 139103322218653) (lf 891817741525762098) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 909834881834975252) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15100813457) (lf 113259361976336) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918146) (lf 138553095848026) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 134155989721284) (lf 108858899685446) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391763) (lf 7305793456577180106802) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 9518817189505810874372) (lf 3211559) (lf 9002947954557074407474) (lf 9518817189505810874372)) (node (lf 100617059360903) (lf 8265105194513416765456) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 1008923970718318668) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282160193960349040680) (lf 945870277333106768) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3277145) (lf 990899677409542212) (lf 5033517067)) (node (lf 1071961176664260750) (lf 95668786282536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211795902611) (lf 945860934235734024) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541456) (lf 8117369107938839773192) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1543675923) (lf 927831143100301328) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 131953073193006) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 122609103093780) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147497) (lf 990868891083964428) (lf 8121147497) (lf 8121147497))) (node (node (lf 121506572230797) (lf 7084252365015470014480) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 7896134310629814681664) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 105015709368376) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056383) (lf 115455969345556) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3391803) (lf 9002893914660080746552) (lf 872488965)) (node (lf 57727112241161) (lf 9150341751067296202780) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 9298113889528636407886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621449384) (lf 115461539594322) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 990902975944425546) (lf 9887797105876965343236)) (node (lf 1369155863667081232) (lf 864783492532666408) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 64327135158341) (lf 860280996711710732) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 9002956938666584981512) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039678052057092) (lf 1080956277062393896) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526441) (lf 9150666020136072118318) (lf 12953526441) (lf 12953526441)) (node (lf 53332555816989) (lf 134148203995156) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 882803388063301652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319055) (lf 7084333429808762830864) (lf 1319055) (lf 1319055)) (node (lf 11953940565911115702338) (lf 14227767372) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925349) (lf 945863686705791044) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 7748515307749944885286) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 8560235107285029503032) (lf 4764803079)) (node (lf 127554691580040) (lf 864776895462899740) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843434573) (lf 9298140915524447191126) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314408036) (lf 127550597431391) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745239183) (lf 3285391) (lf 11745239183) (lf 11745239183)) (node (lf 16443220153) (lf 1116985074618302504) (lf 16443220153) (lf 16443220153)) (node (lf 134705007206597) (lf 1004423672578670604) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 7231925394598193938444) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416376969) (lf 1008911880586788928) (lf 12416376969) (lf 12416376969)) (node (lf 138001260109995) (lf 1116992771199696950) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 882810541734133802) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 101162317971476) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830173) (lf 8264979093723850162192) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 123159530176596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852597349) (lf 1004413780866187334) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 7674674290458467172394) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061023700435124228) (lf 3490127) (lf 7453376426261984362564) (lf 9740061023700435124228)) (node (lf 1540266) (lf 954848888547278876) (lf 1540266) (lf 1540266)) (node (lf 132506252353681) (lf 105012487421960) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 828737101985120264) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 9150422825756193669166) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 97862910623764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 882782500026875916) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 15033720928) (lf 12550627475) (lf 12550627475)) (node (lf 1581245) (lf 8265105217603160948794) (lf 1581245) (lf 1581245)) (node (lf 9298167940976811344028) (lf 990896933328093234) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345000124) (lf 1044942872669356052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 136355548954736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798631) (lf 1099000917913403462) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 8117450195821876772914) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 8560280139982768406578) (lf 1335429)) (node (lf 8486322024707362447522) (lf 8855446040869469945872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388872717) (lf 1008926169741606988) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 1044949469739343952) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3391835) (lf 1098986069003436100) (lf 13624254603)) (node (lf 3154452497) (lf 6863008542915004121128) (lf 3154452497) (lf 3154452497)) (node (lf 8929206034056162730178) (lf 990866691188293640) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986913395) (lf 7453367386077380771848) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570256915) (lf 1080971122617221136) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 1008901980485681198) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 115455096930324) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121131065) (lf 828753594659684372) (lf 8121131065) (lf 8121131065))) (node (node (lf 121508719730829) (lf 8264843985735028801552) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 8265096213702441074752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1013431976714698912) (lf 945860937725395004) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1958111) (lf 127550597431316) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 891813888537444408) (lf 1409392645)) (node (lf 3825541129) (lf 783712102170083356) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967751) (lf 9150548944137946316878) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 1098993765584724050) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246859) (lf 3260771) (lf 8560235120479169036368) (lf 10537246859)) (node (lf 1378164162030886930) (lf 9298023796645367906344) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 7852499029) (lf 882782499154460684) (lf 7852499029) (lf 7852499029)) (node (lf 16309182643) (lf 765688905285664780) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 11678277678) (lf 5838659603) (lf 5838659603)) (node (lf 33539064487979) (lf 837769591349788726) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605901) (lf 882810541465698342) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615731) (lf 945853783786012692) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269903) (lf 7895990169053459496976) (lf 1269903) (lf 1269903)) (node (lf 97926681115943859833552900) (lf 16107044940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1004423676336767044) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 7674755353052736733222) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 990893080339775544) (lf 10134560903)) (node (lf 1342130966965370923) (lf 8855301932278463594524) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62127843434513) (lf 9150666042126304673878) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314358860) (lf 1099005867393450088) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11745222791) (lf 3195253) (lf 11745222791) (lf 11745222791)) (node (lf 16376103090) (lf 8855446054063609479208) (lf 16376103090) (lf 16376103090)) (node (lf 134154714497220) (lf 105012756578316) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104933028069) (lf 7453313345080875483148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12349341846) (lf 1080971125838446656) (lf 12349341846) (lf 12349341846)) (node (lf 1548349) (lf 105565599039546) (lf 1548349) (lf 1548349)) (node (lf 123709890978005) (lf 945860936517435434) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 909830483788398612) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319069) (lf 864770298393133072) (lf 1319069) (lf 1319069)) (node (lf 1035945575865442498) (lf 119861129461846) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693637) (lf 945864779774967878) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 7674755355251759988778) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9731907719) (lf 3260753) (lf 7748542345840383574084) (lf 9731907719)) (node (lf 1433647) (lf 1134992876326453276) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 1004393985495842824) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946281) (lf 909801896485748744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 7822284274044454305838) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885333) (lf 122607894986772) (lf 8120885333) (lf 8120885333)) (node (lf 16712130791) (lf 7674755338759085572108) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 16644333688) (lf 14698373275) (lf 14698373275)) (node (lf 2072765) (lf 117660629778496) (lf 2072765) (lf 2072765)) (node (lf 1826911) (lf 105015306715186) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 108858899480596) (lf 1056863) (lf 1056863))) (node (node (lf 160535408869380) (lf 1008885487811264528) (lf 160535408869380) (lf 160535408869380)) (node (lf 981897982089117834) (lf 963883575726948428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257863) (lf 945866978798223434) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 7748524321546269409330) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 7305757431078695960632) (lf 1335431)) (node (lf 1384489) (lf 9298239956233342550032) (lf 1384489) (lf 1384489)) (node (lf 59929625468997) (lf 1080987063388209228) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789388457) (lf 1098992666073096272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624369291) (lf 3277149) (lf 9003056051943247773766) (lf 13624369291)) (node (lf 7583686673) (lf 9297978760649094119464) (lf 7583686673) (lf 7583686673)) (node (lf 8929206034056095482002) (lf 105012488142856) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 9002893888271801679880) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 878297596123529256) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 9150512897748741242926) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191345281055680184474) (lf 122610311200788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 945847186716147732) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990895282651873420) (lf 7084306408210998558736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 8855401031261475225664) (lf 581699) (lf 581699)) (node (lf 843877) (lf 891820491177246788) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 801732000385220646) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 8117477220718175928376) (lf 4630683653)) (node (lf 7046897705) (lf 9150368772665060474908) (lf 7046897705) (lf 7046897705)) (node (lf 131405532684431) (lf 8265105231896812109908) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 1044956066809110620) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246853) (lf 3228009) (lf 9003056058540317540434) (lf 10537246853)) (node (lf 12550824083) (lf 117659019165736) (lf 12550824083) (lf 12550824083)) (node (lf 7852433429) (lf 909832137485139980) (lf 7852433429) (lf 7852433429)) (node (lf 66528306159701) (lf 882782497342128140) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237127) (lf 1080971124630487086) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665770) (lf 9150449851752004452406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057749) (lf 945860936248999974) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599027) (lf 846777889042399252) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 9297942718657935556624) (lf 1564823) (lf 1564823)) (node (lf 125357547602052) (lf 117661569302606) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990891) (lf 1044957722250641476) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 9002956955159259398182) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 1098979471933669432) (lf 13355835527)) (node (lf 11745452171) (lf 113260167282716) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 9150666047623862812768) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 7231754255613330292744) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 100067235512366) (lf 31339772796951) (lf 31339772796951)) (node (lf 7986667591) (lf 1098955282677751820) (lf 7986667591) (lf 7986667591)) (node (lf 16712114389) (lf 828739304498331660) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959660571) (lf 1597516) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 9298023806540972556346) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 860290894866645042) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 1044938474622779412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319057) (lf 8855301925681393827856) (lf 1319057) (lf 1319057)) (node (lf 8486466157489704943750) (lf 138552827412566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827461) (lf 1044943978019749958) (lf 827461) (lf 827461)) (node (lf 3293453) (lf 8560280135584721895466) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92918464454789) (lf 3195219) (lf 9002920942854914785348) (lf 92918464454789)) (node (lf 7449468967) (lf 8265096193911231774748) (lf 7449468967) (lf 7449468967)) (node (lf 50033618214931) (lf 882810539452432392) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584194665) (lf 1044909887320129544) (lf 7584194665) (lf 7584194665))) (node (node (lf 114909770817677) (lf 3506559) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 9150449847353957941294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 189122443133012) (lf 107764957872148) (lf 189122443133012) (lf 189122443133012)) (node (lf 16577880247) (lf 909804097791148044) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477269) (lf 136347495530563) (lf 33537319477269) (lf 33537319477269)) (node (lf 532543) (lf 136352327729216) (lf 532543) (lf 532543)) (node (lf 778319) (lf 1099000916571226162) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 1044946171204288532) (lf 2105595) (lf 2105595))) (node (node (lf 10846928735012546469894) (lf 8855364976076177129488) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535388921925) (lf 1117005965339246668) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 1044946177043005514) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 7674755359649806499890) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p30694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfee1d483fa893b0eac24e44eb8b0a13aa276c58509d90e5e1c38396872b0e1c1ca45998b021662292c5830a4914862c185208a3f160c28f45238b06148a86bc3a921ad165e2c085968b2b16042ca459b8b02166a8f8c3a723e147b619091eca3930eac8e4437383b60dca88cc5852231449e1c59126a3ff011c87542f383d60bca147c215043617f414747fd8ffa06a28fec03f0769209e4728826a3f701740e351f98cce1a2a8fbc1df021147d636383b510a2236a7dfc113232d3c7e78f8fbea3e71fb446d51f180ca180c1ef51ef81ae034c01543b5873a0ed28f6c38b0df6050418051eb8ac616627b5c4a7097e12ec7b5449b8756126a7d7c4bf09763c6a78fd1eb1e3e131c7d751eb896612bc78d51e9871a033c88551e782ea032c0e347f9908e1fe21e0c045078147962fc862aa3c7198c33085c8a3c30e2c0a082fc91c7239447151df8bf2189a780c40908463c028eecf730952422a8cbc39d007e04bc8cb83b489371adc24d51db82d202dc0cc51d98f6a1db28ebc5851dee472c38084f09f7f3c8c7df84b11f6547560f181568937049424d51d3875219042e4435187120d428e8c1e30b31473e8e291cd83ae06d40ce51cb80b2086a8e4c5830b0a125a8e3c6010bfa1e6a8e2c1d702a5470e14f8afea3831d141a851658f6a45928dfc3ab093546f646187d5914a1f528ddc1eb0bf2085a1a9c38906a546e60ec80bd020d0a461c68290a36f174430851b5851a46ce337866b0b910ec61ce83b0a35f022412d439b8f8a0e6a77dcefb235e3bac2048f0ea35f3bec8d784071ddd46c62e883b4a35f103477dceff1df6107c7724b1196222dfc14d89f2a35b1e243bf8732a357050c27751a9881e102c84751a7807646828d2c1ab036a05528d1c08f04b546862eb83b690a32294428519f835606d40ad519d822a00f4259919ba236466688a812e8fdb22943f6519790a61fbe41d87ee9def180c77b44458b0211ac0688444a32b1f140f48398a327033c083437386e61ee63dc8398a3231e941c9518f83ca0e628c6c39d082a175c1d9518b8baa462601981f8a30f204c40050e183ce43822cec7c50b391c8639087290f35461625f812e9047023c12c410b91ce208a082c10b035e04128c1c299054626ba2cec58103d216720aec5dd0bb2425a0acc159035a05728c0c125093d0ba61c182e88fa71f4c425517f806a0eca176c2ed1ded0b1601590e5058a0c028bec09707ed45ee2c290e70056059c0e3481991ee20628bcc8a90feb23bc3fa51778286056a8bac7410e7e1722870c0cf021108660f582189e0f025c1fc4ef783d64382773cef7210a3b9c83a4ef79dee102c2048f069def42942118ef6a2e70e1c1cd51718e8615843b8516f82c2142a773c41108123b9a87fc58701b643fa8b6c09707f545ae1bd8772a2d345a484284211e0d45a620f84251dcd3c0e78190bb084642028b3c843115b22bc45651658cc21e6a8b1c5810aca16628b0c58307121d3c3cd41a183d20e6a0cfc19f035606820fbc5d303ed457e2f8805307a145760ef815aa2b702742de85bb0b6e09a40b7802aa2b308948abc1f522ab01bc8a9c8030fa723a43e9515181fa02128a7c6670d1d453607e80c0a29705ec2b94735900207da398c7350f021cc28a4c7b50ed5451620e9144a28f232c402514581d619f42325143805e107407580aea2831f24424513f846a07d289ec5b30b5a0f6a89dc757098a1b2289cc4a1025d44de01c81f8a26b18cc328513382f604c2898c6350ca144be0eb8156a25b2034463512b909a232e46f88caa2531d6436451278e0a0534180486190c2239c42451258cea11d2891c86111ce20021dfc02700260efa890c5db007e131c1db511f8b8a16c41e1511d89660454098511b8bba07e288cc705029a13ba88bc131222b201c3f5c8cf0fd5444e43088e70fb11c8e38e87230f35444602383bea21f1994347510d835e06b414887910605442e3338290a21306cc0d684ef0f36123431f85c8a20b16042ce46938806001a32bc3a922090bce2fc824505e6018410d46538cae1684329468d8d1a1e0c34951078c66103432a51058c8202841fc51038b9219cc354879aa203169430750ff8ce2111287ec3a508620efc2d783f8a1f70e3414747758b0e19c422447738ee61dfc3ba50ef80c600aa003c007000643ba87cc141062a054a87bc58708892176452885c90ab239c43047c98f922152409c8e7102543d642b88629107050c0e347cd8f9a220a879c007000222f62f583ce8f971f2c45e50f18c22169c36148578f96215a877c63307d543b63898610901f23a440750eb874a178c1df428b871a0a2a874c3a5077d22ae40788e910292036473880c8fc722ac46887e2a1cf051c0a5802aa1cb05240a2802aa1c704fc09e802a87330e1c1cc50e180ca086a86fc82d11ee23aa03fc07900fe00aa86ec7870f06097c14750db8d061a0482d50d782d205b41fd4917922e410c2119022922f1044205902c804307ac01085bb043924363c3877f02d60d42482c90512ae243414f8934920b241449f829b122d41b6340868320d9434e86b90d321b32ed422f89e4a1af2edc86acbe908b627c2869c459089e2f0a482c29d054e2412868c05d00c2071a867c29d054e26f2866c0470785432e1ce84bd07614326019803d00723972863c1d50725) (ReplayFast.packedGroup 6 0x13ba948c67125214a8614581bd06094a7e3e28598a53b1ce43b0529b8c96489294cc14505f94a5e0a684f0a3231e8c8c85295a3de0a42949c3ab0752147a948c0db05214a3e2488126a51b056404090e302ad4a2e09c86f111694a260b881c6a50f06dc87b52858ff2062a941c7f71069206e417881aa44b057c39d922503154a0612f90faa4ff1f2c3fd527d840a0a341458791037a0c0a8dac0db236949ee3e5884aa4ab0e2492a5279836e042293bc045077949d62ff83dca4e7032c083527182ee0d42937c1e70f6e4412936c18b24d71fdc4215269a46a0ed2933c7c1220949963da914ea31f1f0c8c745678f6e159a931c2532483057c920526182ce05a4015525f828613c2920c35d24811ee60f287b890d7225c435525d8162195492dc7e11199496637e879aa4af0f8c216c65f085949563a483510d631ac43cd52538c2249463e58802a49f18fc134524d8e9a0d4a925c7430ab21dc2924c15f06b2062a923c1cb248a19761ae865ca48b151c3d1858ca48709743bf878306a606dc91452418e760d0a441c585110548fe467883ea47b02040ac523b8f8a44ea91cc48b235548de02383bca46b202c42952338ab21662285c73d07c6142a217c0c9085d48c63a78524a2770784197c32f22e51bbe05d80b50055197639d815f0702151c3d181cf0af2229c454882d0fea233c1a183410312062c3b0875f2276022431a869d022602ac32888c71026042c3f88259056a1bbc32e87fea45f020c916c1df020548ae0a08300a453097487d483b8c961e842a781610e720f8c3b0883b0a15225644a87f2a44f1fd43fe52258ec21fe63fc88f2a447059439e8342a4430594285521f84d209c290ec1af037a055290dc1410605486602c8218a32346442c652178bf2086290ac1dd2209484e0b68522a423180c1ee483b907623c2907d1470ca948360eb819a8acf159c8f3520b819e475a8b3d1670b1948260a08156a40f062c8bc858ca3eb079c2cc51eb83ce44128f3c1dd0b3147768c28084a3af199c87d51b58ce243ea8d8c5f9239546a62f183baa34f1f3442745098e7214228d0c1bd02b546463b088cf11510e6e1c3839a83b7076c8b9518580aa015c0e3518383c245ca45ac1a9116945fe3328446a2df176c8fa51698cca1a228b2c73911a54566333828c906f20dc458513b8ebe17543b0510983da442288dc5db0e690b161c582c4a1e3173c878428f83d60a3a886c38d2369432e0199158a18f07ac8eb4f039ed6477247fc031230923f62ea913a91f7177489448f9a2d23c0a47bc58123d523d62c191e691df10448d448ed8846469a474c0352361239e3a0916491cb0a948c148e186fe464246fc39d234123661ce917e904718dc41148d38af645ba468c1b1221906863e081a0917b0e7c45e48af807a446a452c04322a10fbe1d083ee8b1b15e42c643cb873e0f2a1e8c39f07a10bae1c182ea87d70e841f542e787060b9a19fc381067d0a161c2828491330dfc863439386fe0e4a1d9c39d0765211e01f90ca875f0e741d743b7873a0eda242c3a309090f361cf83cc879f0e7c1e743d3873e0f4a240c3a3090112261d1848889070e8c241450b8af6142a216c57f085921164238844906f211c41b41a9915e06a23fbc8af0fed21be457886e907722bc44c47e5915e1f92007c83b001d202e41d880a8fc320ec3f047d790761f5a09dc8a502751f3e45287ce914322944504891914a224243cc8a510f11f7e45287de910b2294442486d91a221b240ec8d110391a9647286a4823723bc08d48cf91de23b244bc8ef112d20be477882e8fff23dc3ff47d191ee1f4244ac8f7112921a647b8868905b23dc41648b9919e236244fc8cf113d223e467888e9073233c41c482b919e20aa44ec8df113921d646f887490cb237c432482191be20823edc8df0fb5222e474888a90e723a4439481f91d2207a3f8c8e70fe11f1e47387c690fb239c43e477d91fa1df245bc8f90ef922d647f877c916723ec3be47ff91ea1df2379c8e10de51a9646986a48b5722dc2d547fb916a16aa3f8c8b30b551f9e45c85aa83531ffc0d447d18ff606a209dc7f10275046e3f3811a801f1f4400747cf8f9e003a3e3c7c7001d48162ea81f8867b0e0419e434187020d021a1c381068514362bd850c8a1315ec284442f8afe10ba1f4c3a107d10fb61d083ec87cf0e841f344878746121a1e0c3a507810e6e0f4839aa3a316048e851cb83d6472a866c3a5219946ae2c291aaa3a707b48e951c187124702176c60305d9468e31b91a2a2fb0ea48be51818d6e46028b6c3a922d944861ce9120a407176489b516383ba458a89ec05b22793c1e1d48f06a2bf0e7c8af511f808e447a888c3a52221442e1c6910a851b0e341464293871a0a4a224c587089148061d490cc8a3b160c28e43bd874a0ef21e1c3a507850eee1d283ba87fb0ea41fe43f787520fda1fac3a907e9110e2c384428883161c22044478b0e111a17fc38b05fd0c0e1c58302860b0e2c18244978756125a1aac38906a9086e0f5821a842f07ac10b421d83d6087224fc3ab093d12661d58498842b07ac10a43dd874e0f72279c58509e513c62c284f089df161427742fd87160bf2180c38b0601437606990dc858f07bc163426983da09a21efc3a707bd0f6e1d383da87af0e9c1eb43d9874e0f621fcc3a907f1)) (q (ReplayFast.packedGroup 6 0x1afe1c4838b071a085410b801d26a9191e02085eb073a07d488d8809100621443e583b5076646dc30786bf0c8e1fc2641d33f07120e2c1c68c83193631ec682801d00b20b1c2dc86ad042e371c6f58ca3043e4dc2682cc7b07160e3410a821d043e17a468293931b8134161c5838d042a087c98e933f26ea35dc6ea936f1a094dd67178d2726df01040fb84b124d135de1c5838d042a087c02081f727024e4263dd33f07160e346b08d671aee010463d8215043e07dc10f85eb26e931ee020805918f6393611d936e9bff09a41374cd1a6f609ba64dc389071636ec7298d7300824c7435682c71c52043469084b1264d320e1588c831b7600860108cd11935377e04a826899a34cfc6ef804f008239341c5838d046607d440088090f921f54428806f11b2037c074841f0812334471e8dff012e4dec9ca821d002203049cbc19704dd4e562db85e91e0e109c1e74021808239341c5838d004207ac0df81b925ea016410f821d0b6e07d440488510766107c21184091c7a33446ff8043012e45b4015850f024d4dfe04480ae99074dfc9c68c8318fe370497a821f272719fc64ad36b03e5320e99f80411906327c6f292f50486087c6c781f710061f2c38c91b6990701049c6938b19124dec6418635192a31e2641d38b19121f9c3518c82991301049c68c89192b4bd410f9376990701041c5838d2722087c10a821725ea320c00d85b7191e1f241fd88490a1e0ecc20f8c94a72301049c693768fcf4e2c020839d271a1fec3f388571016320c10f81f699074cfc1c5838d042a085c97a804b003616dc6418c89271f0fe421388bca71b4cfc1c5838d0bd217ac10e805919054e2e2048041271307e49c3c80910a20eca9c2c40922694dfe11d933f26fe367c6f29383808207d440488030faa1f2c33f838b071a183c2f4821d009601c29c0c03526914dfe0279368a6c300cc9b05349809e4d229bec033100207da9bdc389071a4de632080a104d14dde0fa937590061f2c9b9c67f0c1d4dc6020936ea6c34d84429536f809e4b529b6c88509094d0e2018650a4ff31d49a185cb0bc617941c6838b0b5a085c10e8059071216bc00d85b1003a0b1c0258389071a09a410f933f26da328c64f8c83193631e463d8635073e17ac389869d24fe18429b6c21f26d14dae928860ea6d300cc96a5349a69220229b3c6350fe14d9638986c725fe07da9b1c71317714d8640581f6a6bf00541e1535d93ae26cc14e89f8a6b716dc1fc5359802243a29abc23b03ed4d562dc82c6a6874d0c87453458b9e4d129a9c6311e0d4d46089812ea69f1f3442d52538ba6494c0fb534d806607da9a5c57f019206a29a4c7d500e14d0e0229342a68f174c0899306a24b109c06f9124a68b1a749925343837e06c40aa4885910a2022952d2a5178611444f75341858e0b5299fc38b071a4cf6301806504394cee1c5838d07ea0fdc2db801b04394ce600d80c0a66f01042ef83b710a64cd640581f8a66701042ef8ce2a663022c40487df01613526218865699c749a40fc4c7598ea338a69bc5eb079531d663a8d371a914cbe287916ca65b016c1ee4d3798ea128425e8d371a6717941dd4c759a6600f48cc8c74a6571fb40974c75807a07e42e585df1a6e4bf463a823325d14ca62f292fca64f46640fc4d49897e3522992c713097e1b1a991c4c7076934fe2f28d3ea6431aac3734d3f899e4332699c115022634fc98e8d32a63f00f4097531d87120e2c98dc1250d6e0b1a98cc5e325f94c5e38b86c6a62b232c32753138fb602ba988c5cd261f19fc32851af8c6a46ba3edc7db10094c36097911503ed4c2e2f5804f07a14c2601e9307825e44540fa51b78bd646da982c5f707b94c0e351811909094c060fc86c725ff22e440352fd808a43a297dc5e507814be62f183c0a5ef0cb40ab52f587160e34979c0590429499e2349266a2ff11b48bf47ff87021cec3ff52f180820ebc91a81f4a5df07b40f5828ca5db1f0c89d46b58f76188c34546b18d6a1ac23b0c73b0ec14bae16181270d560b52940c02b23de4a02974c03d03e14b9e05581cb03154b962f29110a5c743ec148826104121722970c1e3028616643c084f0a5bf079c2379266a5bb06d4292442d819210b296dc14302a94b668d592d78f021e44345439583c20e5296ac07125a7454c0fa50ef838e4ac487752d18f7a1cba967c0cb019a00aa966c16902ce4b2e03e807700554b260af92c78e760d02962c70306094b0e23a910485d71bc409c82eaa583151c0c54831904e20c2912c54f24494afe40587e6a54f079495352bd8bbe0ed295dc3270f7e45ca912c35d24493a4e11982351d25463e1b7918ea5370d7494d52b9a1ca00ac15d8300a56f0afc1a852b5a1ce13c2959c5af0c490c8e0f28323254f0dbc1ca50af82be0d7439d92a6a0f33bec4779079084642ba958c123023e071a545c5430a8a14ac54552af891613aa540c5430a8a14f4540439986de0e623dcc3230f0645ca1b8c3710f714ab60ee85650b2d317e1c4816b038d30966128c5ea55719c406d8446a55320bc41f52a7905a0d0a910c73d24414a96226845b13cd30f69528c25984a113461e52a588b22ee2317c62f1432287422c89fa8c5f18bc22d845f184918be62f845d184118b631685ad0c5d20a609c86f1035220a4174420f81ae083c14852a38916) (ReplayFast.packedGroup 6 0x841c4838d19a2339c19b827915d133462ef804126f6342c69381f90812202442883b6998f12f46764c898b5e16fc3734c83910e0e463f7812e855320341004117a63a008408b85df0bba36bc6e382cb1b0233fc111803d19124ba440487ed03ff12a40974117a63a0084641839100820aa408b8cc71952045425881ff19ba0b2c7df8cb283ff0e4464182a9022e32a498e8cc7008246dc6d54117a63a008408b81ff1c52334411080411b55334698e8e290962045402080211ca60b2c7df8d8c83ff00840ff870919a2088425e8d1499a301041c4838b098e46dc0fa8809100e1fb445c86c70d2a0b1c0869133191d07fe020931d004207fc25084b10986131c71a8e230bc21ab416586e71b0e1d4c3b4822303ea38bc40288cb19a2195431886351bd6355a668ce2f081233446fa41ff808207fc8db8d970d7607d440488512242390c87ac37505b1390e98e802103f60e241c58c8f058e16e42d8862b0496010c0608097233a37d42048e2e9b2f46dc68ac04119124c1a647c01500460302637c3b7225619420ffc04103fe322499341ff80824c741c4838b03fe1a5434d82c7002a043400e8c6f043e4c1a637c041004204bc3f58085100e323c414c22503e907fe020931d004207fc16482211051318e47d92ff240920a61c4838703ea36ac40488071b2e1fb445c81330d920d741af8aa083ff010410f8d04822f010498e83890716348468a8e4319e60b2c69684af0d36045c1638015003a0b2467c81ff043e07d440388b911f6349a0ffc1bf036202140aa4117a63a34547218cf3059634b434d84af056200841c683870b7e37ac673811709ae088413c8a9315ee26d431182a71641045e2df8deb19ce16c42dc8cf318c60104010837d044209e40fa8801100a204c406887d1042208c685916d0c4a18ac28286750492121c24090f5055a31bc005811703a2038c41481fe9c870c1c651c1bf0362055a63ec00903fd0aa61c88041263a008406f8c7d0446328c68a8ca9055234b4257869b03ea2024403880510a222e441083b70d92390c1358ce71a4e09e432582ac9c870c1c16c42a9a63a3454010822301be010416681f519f220244028851104212941db82a919ce4dec68584091a4d328e0108c7d0446037c1c88041190607d440488070fda1f5445c92691946390c25e8c89004201047dfc223260d32260868c889c874c742638e4318f6323a721c4c7263a3efc34a86c70e12390c63d8e289f7f131c1c4838b1f7d390e07e87990f0e020c347862c99470084020822303ea20243f6931d1c8531f61c88c83236e037c020931d26764cfc63e8ca3098e3412651c2cb01be4c740108e352646328a63ec0211b0e31f4991c4b126454cfe99d8041263a4cfc6c384b11a094cfe020931d05964cfc7148dab1ca54cfe12484d7267d36ae6d581f4a67f12f455e533ba63a348468a8cf3059634b4257933b18de092426b8abca6774c7468a82cb1a5a12bc06f8021264701343e951b7844200821c8d31d004232d46d78cff007a46dc1c88dab24ff08840fa4dab896604548cc439181be00f40108dc705960b346c08d93044607d440488050faa20849348c7f01fa36ac1c88dc10d020aba934c04d00d546de01e931d1b5e04540108389071608840fa88090fda46dc6a780951bd616fc1638015018205ec2548130a25312cc34d9128a36f4c746d78253233a371c88dc2cd04dd0aa613c8391055143d613c82aa9bd70e241c68dde990737ac98e8c831a2a12940208021044e43b693481f6990737ac0208021044e07dc40488512646320a721ce43198d3efe87682c699070104010822703ee20243f68fbf190612f4876c10d025d3efe40487ed1c870454258812e9bd7008411381f3100e200c45c87cb1b8219fc6e080210bda089c30381fb0f321e1c1c3860d1bd6371c16682cb1b263604345824d07222aca6f5d31d1b5e1c5434d8d810592364c67f84b311f537960f98dd5a28e19426c7c5eb1aef19f43074d738bd632fe341860e8d2710a434990f521e532be657937b197d359e33f860c9aa717ac30749ff8d22041c34180ed13fd327e14f865099371aac8df4c7b822a04ba63ad38703e9008663a8c7b0041322608a8c8387120e2c98e82c70d5a38d263dc38b071a46ec122824718f51f4e01a83b50fa601ba63dc1bf0362056a054c0a90f8d008693f80210ba6177c6dd4021a4fe008463a4c798bd643b2474c7cb0c191f9e153829f15ed1afe2638fbe8c8f013c03843e5807a08dc96a402199064cfc0108d9f1b7637042f583e518fe08ec019937687cb4cfc6cf85eb25ea090c10f8d810cfe1c540f992510c190086641933f0d7e1a7401083e51bca191c11d93828c8f4cfc6f2938b0fce322431a937b1aa50f96010864700820f9464f92f50486087c6c781f50e2a200c3e591b687cb01042f5869d073a013c11d937d26c21f243f883b507660f3c26084af084e0f947218e2f1c0a143c99d464780421a741c4838b071a191c10f823b042a085c97a87e7003616dc31a826918f1008615880208d7f320c4748d7300824c7435f8e29043e35da474c39d267e31ec6b38de500824c7435f8dd5043e1a6c25781f5100220244038851117223a446f86c9271a192632487f098f731ec98e86bf043e326c71780411aef12bc682d26903e9326e35f821f0c8d))) (q (q (ReplayFast.packedGroup 6 0x1d3c0bb83529cbb167c1da4c6f8c66175c637433183c20cc48b94e4383d6093271ac065242138be1b591c09c471eec3994df5863a0c0a6e3d27b0c1d36ae12093729b27173c9924d8d805a364c6c68d610942466c6d54daf80a608026d5cd931b1a177434d8d6109420114016801103f22004403887d1172121436384db09ba1c4c73a93051cfd365e314862b0cca1c826c9cd8d1ac2011408a85dd0d36128401681f9100e22e43648d930eb23a026c9c4a10d3617740168045022a07e440388b90d8e364c38b8e6e9b27011408a81191cda0b247384d8d808a00b474181151ac2128463e8eb49b0f17dc1ed47dd8fd61f726c0d1172405359e00583d09a9f11ec2938d4e9ac319541dd4d5f8e2613f26abc7430a39353e28e8507081e3012693c6c31a2b192c3054d0b8e26182a67fc64107f533e62e68d8f19e749440fa4ced9016480a32ac047008a00b400980110bca0ee42f1871509521952673c37b04e9331e3198411194628e48928650995309c413a836704d128e60458411015d195651c8655094e3a0a32ac5af0b9616b46548655198e129c7c1823b07f207d4213880110121f2443c8cdd1ef210c48a28f8a99c715ac2ba8cd782da1492663cf9b1f021a6c11d8cb307f60fe440088090a0a109c3e4887d0faa33747bb83dd0862136c7c4848901d6002c03746558caa129c7cd4cb384764d3232ac4110c66022c11d81f51002202440288550fbe232c65183ed228602bc05886510caa109c282853301be05ec33a875308ea15cc7c24ca9894e3b22591c6330cfa4d0a38ac5b10b5e172c2d6802d002a004c00883a308f62c8c663871519523b1c764869b26ae200440388130f9221f445c88fb1d7a335c76186330fe217ac76083dd09b632cc75c8ce31d6e468c88c8335058d338e2d88015068a44641634cd787f60fe428284270902337426d83dd1d8132a62e58ca919ae3e6a659c23b0d3604649b6934c995316bc2e58ca9047607d440087c919ae3e2c6598f8307f210c42138cdd1ef1335e34d823b26c9328e045863319451c562d785cb1d023a0c72e869b24062004404880710fa1f7c45c86c90d8e23ec3a987570e2a39c473e8e6f059239b412b850507f615cc73b817b011610440584cc78b5e172c2d6802d002600446638cd70d3604541d18ce31cd22214242848709b614141ee83fb1cc2398c2f586330a0e16ac73288b90fd61b2488e87532295338e4428ce30d36045424284db07ba13747504ce38d36480c40388b92649335e2e58cd699bb17ac02783ce99af1a6c66b88db2649335e08a87ed11fd331e2e5802d198e39ac08a8cd6998f04542e5802d198e3ad466bc23b260d331e0098cc7022a16bc5d78411083a3aa475583fb07f20df428284271d4632be2f584dd195e0f2a663c1150b9600b411d81f510121fb43ea8baf00ea02ac0954cb388222eba658c8bd195f4d3c2414ca9883a2eba651c41107d531863258bd09647172c2d6802d00222c8c7cb8f991d8a318426d83dd09ba3dd2630c69b24062004403887d1172121436388fb02321c5c7af8f3b05923d32591cb2307ba136c6548ca318c24312654cc611e25328e08a8c7da332480a630c1150d36320c2424b239646467484f4885910a22ba591c4dd08f62f2c570c14309d928e625484a71f311a8621183b28d3f1b843b6437d8b5e16b421883db066f006c1fc425580824af208bc255022e01042ef84a119c50ace0aa824902ad045e12a811719fe00f415981f90bb23702159cd6119fe044c01e84a12331095612a82b3196a09ac6a781171ac233fc089835700420e341c3869f06fa328c3508af7059e371c1ba8377115e370451c8b23100207343ab810b066d1a861358d571a9d0df667f81bf036212fc1be469f837e06c434e837d9b8e0d8616781568567095408b8361195212f408b8cb1056632bc2ef8041004249fc4048851076e102466b42b3897a0df465982cf056633721bec02107160e3416e827915c10d869998cc726660d8425e837d097634b21bec5df0082008416781f919e6349c40082dd044618d413c8813101a31f412c436184d612f46734337856a0adc16e8339031649ac47042b38082334445742578232095a141c5df050301040fc42578d46121a12ac11704aa364c67c80410bbe357c089828104ae2022140d27f0041095e25e932a84ab045c12a8cb5196232a402085df03f220044048807100a1fb442888cb05a2335c085881318c2095c6578409097a0eda12ac11704aa33fc01e8d6118ce008416882d7050637042ec81f91002202440388051006204c08587ed11961f2c12b8d4f1bd616bc2df86e704421c243938dbb0bda359a12bc8390226008419b863505020acc12b81fd1a290a0e67f87530dc21b646e0803d18ce17640fc8801100e2014409810b1072232c1408d4f1bd618c42db864f0cfe19d43128dba8503044c010837d066e18d412b825b056e0d841b182b30c9e0a0c140808d0d3e1a843d7817f05c222d212ac0410bbe0b4416b81f91012214412a8ced15d312f41da42558082177c0fc880511962004085881315d212f412a8ce726f637ac6858d270c6216bc2df84090caa4c3c3a98d210e4e1b9a12ac3371aae095c12a85a9001a0ada6abc279004134561c4838702520d7c1948aa095d3177c0208ae903f23346089919895d3) (ReplayFast.packedGroup 6 0x329e8658115192b00f42e983c1046a4c1a649c001076931de2f284cf078512b6457918710450f061e084ad097a12fc6e544ad89520f042508e77097a36ca1e0c47f078212842d891c90bca12b472b927719250f0625083c1094211fc2c2858318ee4334649935f0931324e64a8c93096634946534c95a192174c72644ad895a392c2598e26895b13142568e38990f21744044c77894231dc73b84b9097e392a63bc4b90952389a2b7c1990eda15ba23fc60707fa325423f8c770476321c019930ca197181c1fe4d198bca4332643c1150226432c64386b71a3134f688a931e992b128425f84a91a7911fe8628c951ba6181c23f4d55a6fe355264ac6831a56174c11a8c94a1db00f40fc50cb8b0a160c0868115093e321a728c043012a4532716c1f5101235a63f68d67822a07fa68cc5850b0e346269ece2d1cee321a695c5eb0bda34ac2f481c1036605541948315218a472c69e4d35808243b2695c1c10366055a68ccd6923e234d2643c5850b0e35048f88dd898ef16142c38c8723e231da685c243239534160208d0499d31f246b34cbf809a4b521fec3fd1a5531ce2e98235197d0ff60568cad0b06161c88e8ce907fa34c468c83911ca2174c1d087fb0f9602b46568d0b1a2631cc1c885d31ca216042c384770e2619d43054d0b99d239446988d1907421fec3e5867d1a150ff61c885d3015a32b488b85af0bca340c02083fd2196343a1fec5830b0e025c1fe4ce98c6618d46878fbf19d131ce72880fd1b5631ca88bc0ad195a0e4488b91111a05445e2c18587222e44768be8d0ea22f174c02090cb88120ecc429880b227d34662c285830d361a74678cd191cd633c2621c4a718853dde2e693669c331d5c6134d75899639da322c6450c15342602690ca815b02b47df8ae5814a09c24ffc42919a919365ad829f15c9141e42a8ca2845f17b4026822f040102b62838d0f1a1202b468984291a2602941c88797038a1e140d9858713fd02b66ba8d0300760e442e8840b0766213446588530fc2022c2c085830b0e3ddc2b6856b02f61d4c69580ad0c6638643264f779aea340c1c8840b011616147bb87131a62132c68c84dd17613dde681803b072217441d9884b0f96214c3f08e510b02161c305867508ee037c0574d7588fe3dda692c5810b06133c6928d7488ff1e5c3c285810b0e11fa7bbcd13080a10a42c085850b0e2fdc5fd84dd1a3213d42648bf49d6b16142c3935907b139d60e081b302a934266848c1b838206cc88b4507814a06cc0dd85071a3e343c0cd8c1a9ca316142c385ed0bd633948f88d089837103c69883910f0a16043c9872b0e26306c53a852f1841306e2c18c1a9c83089c0fb4e2d8b0a161c6a691f11bdd386606f867508ed33f66a291f11bb9141e67e85069bc739dc2528e269a9f16042c185351bc5141e73b80a5036606ec2c18d1f1a1e066c68c85071a9e128c53e4d4f9a1e347c73b8d190a0e103c3c68d4f0b02160c6f1c541182d33f61c88d1f1a1e022c20784a11c3221f42e980391c0620243ef885101620edc0c38d0319fa13341668d191bc633c270cc8011c07174c89b4de38a0e095a6dfc5830b0e45f26bacd3f0b0206cc0dd85831ce934963b4856a99ab014c2f883ce98231a6c75a911c895703f4239447f8d1611c21e3c5af25f90e4669283c71b7e11fc7208c111c5a12ac7bb8e031ca2102401f81150721304623f8e411ca23ddc70183c71b7e10242c28583075646046ba8d25007e130c08983918722237a23fc1c10366349423f8e2d1822055223fc3c71b7e00fc66a88530fde11fc25085850b060eac8c093511ae930466f18c1099ab11fc2508e51078e36fc2eb8f771c0630d620483ae88ff39447bb8e03078e36fc2048c110f1a1e142c085830ad615b40bd8e1919aa065c692876d007e30d473b88df180a38b4429847f0fde04aa70cc5830b0215b42b58e51078e36fc2eb8f771c0618cc045803b1c31395e3c687850b02160c2b5856d032e1db21e3c3c7224238b26f1c4dd218a378a1e3ce51224a395c2ea83a51eee380c31983a1182207042c281b30b0646046ba8d250d3a044c89984a1099239040aa840d11fa431446a88db1bc621543f887ed078e001c09751338b06161424c91c90b624d7a892d1211c5a133473b5121982207040d984dd1bc6445e0aa90c58b0a161c73243b1822a04bc3f5884f07613dde7bb8e2d213f16142c1858707ee0fd401185bf093d0e461c888529c331d4c728817b1c3249727dfc5830b0e028432083fc9eef304426e8f771bc53e5e1bc876c9c3316042c1856b0ada39443c687851c3236fc7cb8e03082233540cb8d3f0ed93e5e2c1858707ee0fd400985af0785386670c84091c053e162c285831cd53dde2c285830b0e0f5c1ec85b700360ff2760c12f1d6b47cc3644eab8ee20b3c3b5420d86020c0c15e820d0b913a8e7518eab1d693ae627f8eb79116212a608cc111d531e5c3c2868a9c33160c2c3917d19aa108c7284c11982216042c285871d5230cc607844f1c313aa660885850b0e3aa42c085871c3130d626384b11cae39dc7164c118b0216142c38c51186a30442268e1988e2386275ac58517b53aae2c285871d53114c5df4ea38b0216145ec4ea1805e03a4740d2d300e939f613c82009cef1aac8e44e75833215b2735c3ab2301399602d83d89cc3)) (q (ReplayFast.packedGroup 6 0x5062a14c08327d119ce2de85c30ce5509e3d58392a0d30e9ca13476f8dc61dba525c35b1495419e834867f20cd3dc62058f70a323192c8c85427875216ec0688442a84b033403354238f1609ac1a89418a84317ac6d5541f8066455aa0ec03322ab45540f8541b80c24f8295bc78b04de4adca0c52b982924ae2a0cc63b04d14d7e2f093dc83b3076405e8102a3eb47d42384f89835a4d7a7bdc01f0036004410590e500cd3da67bd8f8908123da2a0bc3770da6476295ad3d325694fbe0d693eea6871ab49a1541583da09c2a09c97912e213e44b5541186520942a07c32902b550365bb8b7f09ee2dd2a05c4f91611502627c8b768b83153c29d8c168b7716ec2e054058f321e2c3cb878328094f863cc878b0f2e1e0c9f054078c720fe2a02c251049e0c749f054038f321e5ca00c0930122071a9ffc05f07b54dbe992936ea7c3471c10e51cf8dd64f820b4c1d70652473c0ce808100f6059c0b4802b03de0b429fed1f7037a457293cc1ab24f14fae0da8300a6874f4426b444d96f611345b850df835a4faa40dd0df0ec10da60fd82b1050a206c19e42c186d20b049a152a183da07ac0f792a0a6db17ec9b653fb8be618a29fcc6630cca1e44246814327a613c48f193f7803e0f6a9fac08302820c748ae53f3862a4f2a9f8c57f0a161cf49ef5271858249c29f7c1bd02114fb61108f22a7d706f408341898a9a06229f4c32902b14f9e36c872e8b83170433953e58aae16629f1c2b906a10bfe0f581ef05fd3e5e3c587831f2d4f863ff873b06ba23ac3af53df912e22da9eec5f30c4944de3369136a7b71ab439753d985820d429ebd3d30b913e3e7c784a51ee14b5692f932525a94f560b58e2e829713bc275814b07b54f4e1d583a709d54f460f783ab0d6e17229e7c31524550af615e8300a79b0cb439753cb857a48aa9e4c2211e414f1e0f681eb267d123624691aaa78b0ccc71153c382da066a9e0c6c10ebd4efe06e81c6a77b073c4c753bb8a1621ae43592568ff314940da84f283131d7c3fc8188889b11345b94e87846a088474353b9a6da4c941274b17846a2c5a7dec821117d2c5e1108fbc88a34ee458b845116394ee622a845b16294ede239868ca76b0ae48935183864a460a408c8111b5d4ece0d58520a7630c4c12653af84663a6a9d6c5230a3a05c48df51678f62459c44c51bda37a354a9d5c46b23d54ea637285e69d0300cc7404ed78242071a48bc9171dbe3b542048ed6a74f09dc156881f100607ca9d2c5f107a5237e20488dea747045424253a1806632cc0279154a73f33cc6a9539d917620346d7539b829a0c0a9ccc04103e90aa61548800a72b1b842f34c75808231d298ad31510091f8e3f180f29b5f17c46d7539389ee457a9bbc81f100607d294ec1cd06be2382942c10326ee041241fc897107d1f6e01c937f0fb607d2891c161250a4a721f6d12307d94e4622591048d3f1e2c3c1869ea71b131c99b40d787b6035c145538ba6c2019433891a2a70f00041d950db868a0b5254ecab306162a72823d0db209219fc823538380c2086a9b0c0650431034e069936089a3122c26853818cfe42129becf6f22963e629bbc1e708e14dd616685e6a6e31e0c3c8873291b3102446c48ab88d61672100c8ab04012046408885d22bd4dbe0a784f0a6db10dc03283daa6cf210441382eaa6cb078c88247d381e21f4a9b0c09505154d7e0de8102a37b46f4037535983ca45ca9abc7830f221caa9aac2051be94d462198656a69b1f7c51c534b82ee14929a3c05b1b0d4d0e0b58350a67f033c145533b835606dc0814f15a12e42d42058f14a65707640cc532788663c1a992c05b07b5371e6e383b2a647059c0934de58bb237926c0c0391b0131f601c8c7ca5034bbc94052e3a3664b8a162c5c5058934d62e88d349d4308cc7504d778b9a35da350c03b0d4131be2048c6e9b5717346d5530f807a4d1a960c1cf25814c3625d9296986b175c61a5307807207d2982c03d03e94bfe2e891fc9b1f17346c74b238b9a2c8a969c3852695495e06492568a17059428551878bbe4b4a0a4c149230d39de2508e769a9f152c6a74df5828237d2964c35d259149160e79244a5ab078c8bb48ed873a23b20d0c387034122663d88898a2ff03448bf52d380820eca95ec1ab036e041a7dac5eb0bda3ed2608c4b318213a4e1188e92a53f022431a8258a52f176c1da52898a1e0fea93dc705252d49ae2f985f50f3549a604a809121f51c2e385875ea4bb008c00a80ff032a0302924c16d0a4148460ee8596a3e7075c0aa51c980c60f628e0c1b5035a066a8d1c5fb07b5466602f81c6a30f082c181518188b6117c5db514b8982131c7c951458bda08028a1c58701a2071a89fc5790afa314a89bc6690b9144ce3c590f683d307a494f5125813e145c1fd512183be23d4965858325110cc63df8330a23b1b7c3984e77895212fc25e8dcb1cee36ca88bc1cf0311432e0e7818aa19307349244bfd880610a45fe4c11807a30426aece0d1f7e357264acc951b13179497e8e749adb21f42424d2589ba4c0a64ac60707fa32542e883c1007e0ed4429880b1a4a3e146b6811503ee08e41658d889adb0f042e891969a4b32541e085d1232e04346928115022635b2726c31b02ad34962c28583194f1aac24f4c95a19616142c18ca71b661aac24f810d1929) (ReplayFast.packedGroup 6 0x2d413846f384ba0db4137464d84ba0d9c13745ef86ee1e2c3c1876d0ee217bc37183ab288117be1bb84e18f161e0c3b691030da646ca228d245106e4902216d2a30ae10e069a082d885cb0dec8b84285891a4f5a0d2c63908660fd20a4c1a5068104ee8e182a7160101460a487990f2e1e0c194827504e20d9c31d82692856008c04c805103c6071c0a093e1220a1a149af93dd05aa16c41634051829209c413a836728564de41298357285e0ca4a168783227650a432c879100a20b9409d842d0cea1994270879f08a20e0439d85ef14aa2cac57d8b91248215fc419882f103a22dc14286ed03f637d457145ef8f3e19943c1913b0f1615e42f788a70c9a149c2a3852d0a46294a326c1d3162a16322f7c73b0f3e19643c8882d0ffe490419f86ed056248ac52144518f0644ec5ab442d964a28cc2a3864d2482057c41a88ad0fee491407690ca82771e0c89d94290f1619641bf829b03a20a9c3d2842d0cca138409d8a3b15d62c74920873b0afe20b4417883d11d622dca13870d0ebe149c29d8b268277199432c8ae703a2114409d8547146d04ee39d85790f4a04ea270ca19120a28fa216c2a705362c9449e8a3d15da1974920815f0a8e49141b4c83501da1fdc86542e58f0644eca14894312261ea41728b0114b62d7c332815f128203245c642e58f520a6c1538b3114822bc4332815f12822c6c064c1d312b101460a4827104a609d41b38357285e0ca4a168783227650a432c94430cca0da4028898f13ba26bc4f089c72482151c2bc87a3070a1cec416882f11d61c2c45b4051829250b4194942f04ea0d5c1b3827104a6510c33283690f0644eca14865900a219943c1913b0cb24a9406482e5085a2e0c4cb442d8a8e150c4c942e58f4a0b944cb89b913fa490441a882d0fee21bc47590c9085a1d8420889f685cb1cec3d28579287e04ee2c688a7115222c43ff88cf108a1d7c3868898819319643c8898d139e272c4d692450192229c4588819108a0a1444c81fb061637d44e040518f4a0dfc50c899912a226f4a1989d10af250fc920815f01921cec41a8833105a20bc3fb92d3103a23ac45b9117021e0a143af85ef05ca1384028869702761bca1b4c783227650a432c87911336250c50d89e3137e280c4e981cf02be15e41bf80c9144220f444c830b138a37d41b4922a944319643c88819105a1f44142833d03f60b846fa89c491df3bec83c88ef084a108483e4a018ab6479a4acc0ab0a8a481a4a8ca01163e0a6c5c94943966628824a0c45b08aa3002101c0530405244e5d2829b165924164828bab24892416482829b12821974577490592b219745ae481b905a498a331c81b24810526a1487970f2224143308665122602dc0eb8663063a05040a480dd23f6317c0c689199bbe09ba331c913120a4faca14866312324f82331c90527d6244c05b942903ae4f84137866302d6506248cc1d7016e06343314913a8524fac4a181e3120a24643c1913b1225250e9f594291c86009c5d149139226250a49dc55b2425244e489893b05362542595c0c7018a2c72571cb3d05362b8a50ccb2b14314ee602180c0964f148c59351fb8f321e5ca0193be9c874ce472180c0920b4faca1487832276241448c8b2503c62e8a721c08128092e8e3c883292822390c9f080430282500c95c47e78fce2e8c5cc51c396020a6c5984ba385362c825c1c54f13ed26d64ec8a09053a26d21a9c36706a524663c1913b28862464a148ba30cca1624a0d91c2962b116c22a8b1505362e0a331c31d0cca198c3cc879723f6093c03d814f277d28de2a18a3697474faca2189192852162427c86650cc61e445d189eb28624ee492f54438f0644eca1490ce95f32be44f153e184a2093402c93e08ebb233c3ae4ed79dae00aa9e5c251049a01ec10e4919a8524fac2c4878322762cbc48c89438f220ca4a08824d1c8601ec9f093cb288524664a18918a88719948f1941b88e650c28fdc7990f2e506c8fd821ca88314942b64bab88b611545ff4a3f94b20a6c51f47e38fc61632599cb3305362eaaa1ec78b282e440c8f1543ba1c6056aa1cc12509394fe62ac876aa54b4a944f253eb8f0644ec9f586850f064d949fc53eb86521e449f58df5286b091c0ac53eb86524d7c2f98625285243d42d89339191e0874125804301820254137934186ce4d02519ca57053e28ca9d2c2b927d60d42580cba9053e2c02881c3770d3d256e02993a49287256c14d894296531e643c587970f061e441bb826f0eda07b436991370c76440a57cc9bf053a287a4edc279095926de57c89db136d2c96592943495f32be414f829b173d2c9659482a728812be657c82a7164950d6a1e8a1693b7276c14e8a10a7f350a4867861f16222e8c8e18b7b05362c328e1c4fb23860a6ca0493f916e9470e27d940b27f22c1a5d1c9ef09f213ec4f593f913d12cae595829b1745433e867943928692ca65d0829b1651433e4f889d5053a26c2597d43b219e2e9c14d8b2ea19f433c8e1543ba8762872a20c29f15f550fe0ea93bca87b26e414e89dca877433c4f05439854e0a7c5794025802e00940605437961a0a6c4f7533980224ce2a1acb0f05362df2a19ca191442151c4cc47f98f161e443fc512386be448aa18c61f0d1950be1bb82749daf1e643cb811d1dad50b61ba8274a15f42bc41e542b813a)))) (q (q (q (ReplayFast.packedGroup 6 0x41f63de91d0a0f31d642ea864ea0d307548b3502387161bec3cd4cff814233fa7d3c143224247da7b5c46d019e442c773c0651dcd3c0e0f185969dff187430b85c88b371f04332859b035e111a77dd0d104393b9e30183da9dcb1c042784ed98b6e16bc31548d38e720f8c0b088d3112a4b9a76bc15f24824a0c9734ed58bba4c02357c6b30d5e1e6a74cd1871d321182757c2211b5d3aae6c385f727fe019488542aba6ee0aaa74fc5f904353a6643a884c9d0f1aa4353879a9cf709148f24b6f98aa0d6c5b74e738f8211bc8a743278dee1bd42e441db8f7e0c9c0ed4e578282078c19081569c870cb4194862c9beb0c8490d4d978ac6165256cca392226328a199c33304992ace33287c10d212a563df9358951b0fcc224476b8f661daa4dac06307b901d637c84f080e701d40008072853b0a7454a89a705362aca3f3c7e71369267e1d3805b010245ea4cec5ff0f350a764cf82a7053a26724cfca8d053e267a55ad2ef005647bc02c829093532ad44d482a715b1329e11082311f510a4e0f58292992b005c00f8084988f136465384d298770dd40cf4c11807a07d4600d11502512eae2e285c725d600aa24bc6ab092d2e962dc8624974716f49fb4b938b724ffa5c8c08500aa016c2234b8b80b602125c1c1b716bf02f49954b5d8c7a0fd20a4c841107a209c416814905d12d3e2b4877296931e2c3bf868a967b1dfc3c4872a96670ddc3b94b318f161dfc3474b2d8c3a185c8ba4b2b8c32187c8ba4b29992a0e42593c1e316431ef48824b1f822a4c22099c0e922a904b60998005025928962fb8628926b08cc5874837809e19fc2e682412379206631993108ce704540898fec8be70d6c51244e1944e2adc1ae8aa086e3131c99942ffa85e1e0c3c583770eda1b8c3b888370be60dc403e91030f3203d440e80bd016a03f48f5856d05fe41a449a867321c6448217fc83710320ddc2f982ff0f060dc407e8b1f23d61e4492f941309c12c7e41b83770be60dc440e9103074e2884270893495d300c45744b1d8bba3042350c5d70d412c6e2ea912893ef098c4fb473f8e7e505a15ec6ff05792c663a7927091ef078c47b442f8cbe10ba58ac03526192c3e2ec9306960334fc72b4afb8dfe4fca160c7490581123637e848c95e31c149cd4aef8c064d82576c639264d2bae0d89108959f0e9c8774a418b0e365a2f9c78b0f0617cc2f7876c92b329044ac8beb09ea2f724dcc9b915d62b3c5c54aeb86120c3c5a74acf861a2cea2f7c6e10bdd27064e08acf061a0c3c59c4ae38bfa4e2a567cb4906122dfa54ec43723452a6e151829d15212a4e91a920294773b9c51d8415083a100c7724a5b94b62a4c20a841d1da92a4e76c84232049296e824902d082e3b7a52ac403204524167d3822720a920661b8883710320ddc4828a3d0d19207607e868c90330dc43c58783103a0ddc3b68a3d0dc61b640a788190f0628f48f587911442497c3cc826f04ea07b407a80bd0ada504c8904959948213ec4ac4a538be6178c3144a41979e2f4c27c8bca947f144c0bc4a3d81fa09d251dca3b080a105c83e4a3b9dde0ffc77f4a37958a2b0c22c8ab8946704840bc4a2180b6468a50dcf031ed612f42528f909287250c50d8b0f052a2df250dc29905462bca50cc2951631280e02c892893fb14e42a28c4693ef05cc1a949d38d363d6a4e8c29505462c821b8c371285d273e1bb91d88ca721cc46486529397033c08144e186ee13824e2c5fd042d27065568ac706162a624dfc40b18e926f631986351f9926e65678aaf06162a6a227c44f187526be7c4915c935b077c4cdcf8902a926661198e86932f2a4c558829d15a1264e7a08f51095e3d224c6c1df02a9255e08a84b1232d25461419235230d2506019806d22a607e2270d3c709c124fe2e985d90bbe424a494c5fd0431247e48f84c70962414a48fd02f0966409a364c6c91ce639ec2578e828d931b2426384b11d5d1b2674f84b31d3116ee34d86c886e320dc2dd8371120b17cc3c58377220647642f7c6d90c5516ee41b878b0f060dc433086670d1a11bc1bb80bd23b21dc4371856d128209bc7498ddf059605dc7174371a2060dc441b878b0f060ddc3b686d30b7619ac33793c7120a172449482a3129916ee2f780ff106e0dc4881891f0b7624d63368b288bdf49e440c80b5017a501c49a93c721c217ba49ac935103219cc83480b522060ddc9f792790f321e2c3cb878316524adc8e394250ddd2066338866d20d2206249ac7990bf6077c4a84931a8122dfa492c94312e60a8c4a4491f923e24944ab8299126924961518295127d247e498891f053a24924acc4f717b125469f792790212450c9ff4943951e2ab414e8ac48b7702d405d85bb0ce6438c0aa4941924e24a434fc78b0f061db434f86d323c524f654e8ad892272b1c56184f9157d24164b989752365233e27d896491632b1c55e84fb158522b60f78ed691331adca1c486f8bb207d241bc78b0f0620dc33086650cce4b7c1bb942f016a02f4137876d0ee23c1c0f682690dc650f42b683ab269520de19480830f061e449f3941122064f72419c67d176d1ffe3c587830eda1a7c3ff481d8f161e0c7554819a2062ca23ffc6d3226d1ea62978c048ec32fbc1858b468e5b177c63a470d84864cfa17fc7830f221b64396420d86260bfc106470b84be) (ReplayFast.packedGroup 6 0x4b7427183d50e8e17241f890f7038603443cd89ef25d62fa422e8bb4a5d715dc2bc88e70f762fb43608beaa5bb44dc220844707e206f477285c8a56f1eec311879b192a1d1a952c57d0af24a945ec5133836a06f48998524a54b48c42259283254a1e443c5843b25ba13ba952c14308964a0c1ea83a72462118c2bc84ef0f121bf494390f707e225bc2e45287836e10f4292528389da13ac0de8791088d49fe2bd85790afa312c3c891aaa4e315ec2be8bd6a4c71edc9b24d978f6e365a918d1fb246208e4231857f0af615f422592350f061ef43e087b717ae2f045f18be71766111c32583d50c4a393a91ad1fb2462112c2ce857b23d6484c2bf857b17822de44f6866521ee33fc14d91b51615484e5f19213176548c622581af220a1f04903c57f0af6481c5e08bb301a2484e22e89eca40f15ec5f151fb8af615e45f051d1897636f228fc51d0a3e1e2c94351a782ee48c2620c57f0afa469a601ca0508ba31025e4cc13182a1b0460147f9978e1b045e4474b8ff211023a3c7470e9617228e1c64b1c8946f60688446a34f30a461b86c11871459e9a783cca22f15f42bc8bd89b3728543608a129b0717d437e85c887d3106420e83c3008e333211cc23907d131ee023809701810fa603783e9186712fc2538d1687d301bc38983e90cfa173c329888f1116230446b860b0b4e1b1a11cc3e90cfa08e4303844b0aa108e61f4806f186608e41f4841d0832118c63d8ccd1a6f13241dd4c7b88c64442619c5cf22cd000e2bf857b0005307e25b8db4983312fc6384b1d897e3472233c41b19b10fa61f4846308ce4bf4650446780de15f42bc84671c8a12dc38984fd1127432c449446787d2118c037857d0af234a438984bf09fa222443e846707750fa658e806f0b9e34a401f83e88c6f00ec8a988610765023e2bf857b011e18dc1f74b1d80de08e668085cf097e00f432988891126222c3e4880b11ae294c11c81f5268a36846c1821f044e34da44dc877113608f2438c57f0af2100c43b846110e6218a231c06f08c6172c34182350e2621c430a8ab3911e2302438c7130afa15e428146538afa15e46af45518afe15e455944678942132474c8e3088c7194c2f1806f08ce334c2f184631c7e393c20e87570af615e49018809114212dc2a844638bc6393c90185e31c9e10742bf857b0af2202443c846301d632740228bb51766155c1de44678ca6178c72785af00de119c4388e4f0af615e4225868d0d02306460f887b8ab64842438c17b0832100c71f8e01265e065c7158d231b361d6458e44678ca6011c2f18e4f00de15fc2bc844b0d1a1a0443880c101be119c43d880b115e348a58dc681176d21c604b8e0108062eda329c5af00de15fc2bc91170ca621c46e1841d080632dc6d3932f1b6230cc443887f10fa1fbc43988d516361a0423348718ca6445c037857f0af2370c8d391bd10e21a042304b1b81be16bc04b932f1b622c6c63d80c0a37b16bc42a887d10ee369c9978c331b61469e88b8cb7222e370c2bf857901da118c676887a8ca7445c0378dc31b6a10643ab857f0af21a043298460918715fc2bd85790d061184438887910aa230c1f385a518e5459e20a91669d6f104c72243e98afa15e425d87131d6e0ed2001c8590f92219442483e900060eca8b3c57d0af212ec38983af1d6f3adc27e51538afe15ec8b3511780de445c20a85cb09760ebc427888f0afa15e427f423d8af615e411e51178b9601048a99117230e213c447857d0af212ec27f51178826445a8a9c4af22a545c68d383b4a22f105c1ff9116a2a70ed48d38e98a22f16bc7228cd91c0e4cbc7184e998af615f434d84809637065c6808b1b1b2931ee0168d01096631ea619c69b0af615f46194d91843e07ca69bcd6305da34e2697c097005530ce2538480847f0254015423d8eae1542037c06f047a3a646e4423d9a5e2e4471b823f222208f466f423f847e01ba5c8c57d0af212a443ac4ff22aa21f4444423f8b5e396420e84190806337c724932f1c1508f688b806f80de364411e8e55047e21d211ed1bd1b9208f498c8ca4944b223c42d48759a5e15fc2bc8e590cfa1734230887b10164c1211ec57f0af22e440378d9110f61f5c078823d00e501be43a806e90ef15fc2bd863307cd01be03791531ca921d60378e55144a3294865887a80df34bc5128ca5006215fc2bc8875043e09146a580f1009a118c03787d710f521d65128ca50afe15e443b885910ea2e46078846290ef46f46e485e30afe15f42bc8b910cea118443b888f186639ec3158d4b0bee457c6f64c338afa15e43848502972345c431485f71bd928965128877111e46f46e4857d0af213fc250927694a715fc2be8d36944b46f46e480450afe15f42bc844b08c2118c33a80df22a639542f182490c5218b45298a25029e2c9c7728b91186508e611c9304a37b34bc2be8579097a3ae4423517b911e13fa8b8c57f0afa0f2c1e6915f0bd2013c6a58629048e32928b3c08b07d1457625083bca2af060c2a951558af615f408a84829137215444d51538afe15e43418460a2771be48d54ab3976e2eb45598bb4a253013c1e65117883a396274cc4151cb1058e2bf85791d310236409808d04b6058c3e3511380ee4572884c5df24fd440e017806ea1df00cc06080df22ad43864008cb2a1a3217c865c80b1965)) (q (ReplayFast.packedGroup 6 0x46aa0b1c06f089628441f481630d561a9c21d84a3226613ba251c06f0d5615dc93f84a2887701bc0b186ab07d215dc22584a308764a0a0b1c06f0e9628440b185790dcb1b945e7474b88960fa491a874b142215dc2bc896f11851d2e1d583a9074e1d2a461d137132a4b743a385c907e243dc0e18a150f351ffe2458bce8a3f1d1c2e483f10a4510fe974803d19a10fa6508911683b71fe4268416388964d940ed8709087e1284037857b0afa15e42258c4b07d2058c28f8a850aa21b9c2f28871181d154635486ab2491147e2be857918aa12842bb854d18d2147c3328e870aa21b9a28fc57d0af2315462891c3181d058e21f857d0af20fa462a857b189601bc22581630bca17848b48c51181e119e233823882c710fc2be8579181e01bc25083e903b61c2437385270aea0eec2bd85790afa10fc625806f0d561aa466b86a707d231540ed87090942230c0b1866518a2119e32584d087d315ec2bc857d087e312c250806f0aee112c3a183e908ce1584607851f04721ffc87b8441038603449438e87237e005464783c314751ffe2be857909420fa44c389890ffd147e037851f0bca17849ca451f8af615e42be843f18960fc403784a107d2303c3a1898713121b4c3ff85c91a6615ec2bc857d189615dc22588c312fa49ac2ff8689088e3144068845d141d119e2bd85790afa312c3a1877087d315ec2bc857d18961d0c037844b0ed2147c60788710bca48041f484671c89147e9d686ab0a3d0d460bb874f06a1076e508857d087e15e40ed8a85227e01bc36c832d18aa153456a8bc906be0e5c5ce4bc9887e284489f85790afa076c542806f0db231542a68ad5094215d46cc4ad58afa15e403786d918aa1aec3bd81a703461ddc1ab82cd0ebe47b447888f316aa1fdc422818b15aa0dbc5ce4ad5814a068c3bb857d0af20e4c0768309141e2b54068922e83b728442bc843f0afa44fc4c3898900de1b6436e86d103b644dc5ce8bc906ea075c2bd85790afa312c0b6819d033233ec69f84bd1b292f5671884b11b8515263af8549181d2f262be8579130e26242bd8c4b06ae2dbc7308265064e4582222c5f7265910fe21f857b0af211145f045518bc21a22222c445035e4e4221fc445035e112c882843e89e3105c66c443f888a070c2bb806f087e3a1c2bc844b09e2285422083a912de154496e4b1d976a27bc22e8be8942b1e24271928689e3070c0de857708961e6c27883a707aa10f42bc896f0e8e13ce11c8bb489e313cc28c8440887f11140de8791087e13c24aec5b50b8e1b9a438c87112b925f62bb887111861e6c28a895d9b6a105472248c398ce10546354871882610646e1416380de15dc74386e70f36178428a8e3f1b6a391433e841502c51bf62f086e68b5719b41ea8446888b11142bd844b23f647ac88792128927370c25e8d28888b1284225849321ee15441dd844509a1128e74386ab0df91116249844b21ee1544222806f082a128a222c44b088e0f5487b83f1075201bc2bb85790b5625742e484450dfb1a9c0df84ee8bdf078c93345ab87521aac28785c90b2a25f2251d0f7088e12841dd83d5075215dc6338e87088a474c0f581ef1aa234e46b186350bb2128c6d884e30a321e6a251c57718ce3a1c250857b0afa0e8c25186a3023236d42448515110e1f343cd880b0b561be42f686e71b7a36442f7455180de15e422585e50bc21a2426885511b7a19f49b28be88aa301bc2f284d10bc215e422584150aa22ed433e85950a1e129471544d19b86129425a8e310a1e3912249c06f0af2112c33284d1092617942f086fd0a1e16545f48bb50ff23adc6e147f9882a19f46de449380de112c26886ab0f224f4c334866d0926172237ec06f0bca178411c86fd0ff2369c6de867d10e11fe63fc88771c0219f40b147f990aa21248c346fd847201bc2f08e071186393a11cc06f0bca08e470383ff1b8513463c8928309de10ec89944938f221284225801712ba0f0c24991eb242a441401281ad09e210ec51d44938af225ba222c7470f3643dc37e83f10b9101be249844b00de4d9211cc403082a369a037c44b2462124c222878108c608e43db87bd00de15fc3fc8bbc88c7155c95181ad0b2d08e622284932462118c11c83bb0aae122c26a4239888a124c91882390aae134211cc44b08c648c4222878127a6265424987c10f7a189411c49958b7216f41ea92dc8473118c24987c124621edc225806f047211143c187bd132a393c509cbd518c22eba4cac4a1163a11041ea83bb0c4a4742222c493246201bc2bf857d0896265450a87830f7a1f043db8c3718b6315c609845d0c96284c0f384450b2e143c2ab8c431c6128562498a1188964d924cac493246201bc2bf857d08962f244ca86c1142216548828559035e30e458e90f6942301bc4ca86c11792124c918857f0afa1f043db8c39182a366c58e8444932b124c918857d0896300c2ab8d970b2a48442cb87c103ce2ec42be899508ba2f6a4cac57d142a28444ca864b0a9e3912601c57d17952f263848493246201bc2be844b0f0616548f585590aae2f2462086651806366e38486c11b36117462c5301897e348a58ec4b7163a143c61952eb82e200aa952c4b71639124e2bf8579254a2f0a0a5c4930dfa052a952d23108c601bc2bb857908964a941d591170916124c4b78bcf226e) (ReplayFast.packedGroup 6 0x1b6439847db923e264a20dc41b08323bba3e2cc8719a91dee30d86210b911dde3bb8aaf15ea0a645c44777953628645664413882a104a313c5bd0b6a189a3a5c5ad07b91b962db92b2852707b414946db8c461eec18f87328d9f1bec180469385760bf22d5d261033116768f1868a89a3045c2688ae48a4310c49a344d189a232d429080e918fe46dc2ce838d07124de46d28dc1082218cc0108b0f0b2a200433f880d10aa36ec6d78ca31b3e109c9a34521a36e14822cec38d07124de46d28dc109a232d4208802107160e1c2ce829503fa2cea2cec38d07124de46d28dc109a232d420886330a420a7c2cac5d91baa2c3a290c4d1196a0e341c493791b4a3704587803909e74d3440444d1814a045a257c03300d512ae2f6860e88270eb447c841708263c3a24ccf8f097a12a484443e994de302c2a38c06878f03a441b439d8b02161c24c84d1078e0e441ce8ddd218a326423f85d30a4216042c384ab1a12117c22b83e8873b0f1c290839109320e746df8dfd0b02161c72384af09a311c470a44af8d2633e2255cd2b0c1e231440581f5007a347a24ccea9078f0f1c6db91ff07390f1e1ce85df078e326424c85830b0e45f46fe84091c8d12661198c74880b16042c380fd08ed0f1e1ce85810b0e12ac2c3839d0b060f1c8be8dfc878f38541e0c5df00820ffc9c4439d999e0e746db84991c8e108c99b439d873a32641e093190a410f061ce8c990b06161c2028db7078237f41e383f487830e7464c84051b6e0f042e9931907210f06667808b073a32642028db7218a37741cf803903ea202426884f30f9e014c25784a107824be41c844d1a63202b2257c4f32611101666780390bbe07d44048851080a126625084bb1bc6392a202c8ed1c8d0e7666780390b0a160c2ce84051c9617742688dfd1f7e356c044823303ea200440488510b2a36dc1ce83b50f8e1284257810d0932389a2cac5830b0e0fd41fb85af077d13462028e4b0bba333c119808b0742167401c81f50b562002202c069199e00e40e285810366161c081823301d213446ee839f0b2a37f404586cf015e10142398e148d9f16743ec85ab8f8e13cc68f45959f7e16546ad87db0bb2391a268c2330b3a00e42c2858723e235142d58dfd1f7e356c13c84d08b5708cc2d58db70bbe26fa2d5c5e51d6916762c28587009a013c67e45958b06161c1fa83f71c8e16bc009842321d236da2c9c4dd261515262c08587095513ce08a811309e5148611a839089e735c47c28e2689e3045425984878d36121a268c08908cd05c60b8812688cf119c2d0859f0403080412c446783ea0aa440085a510260962154c2a903e9118e3e1868a888f2bbc06d8ee6847305b40ee855b0339076e37c84ea834f1b6c36785c883470e34337879a829713442f285970b2a06ac3de84670d561334373406f829601bc0d18163899e34ca0a5c1630afe15ec0a58bc08347112c78181da8297052c0b1857f175a16bc0b182391e0e069a0a5c44b03b601bc0a585b908c5052e22581db10f613442ce816300de1dec2bf81a30eee15f427886a90d56052c5c78a7909e6155c22344f3987230a435d854d06be2c9c61b8afb08760c2c5a9414b82c6052a278c44b03b6118c03744d18f6e15642ca446383c6118a233c5210efe1652231d1050b2e2c843b385570dcd0fa622e8bfa834f069c2788dc282eb05d497542c1808634ba0edc5790afe058c5e141a7883a105465b4189828647ca0b1c06f0896058c2f0868d02c601bc2f085e503120fa42bc8be9034e2ed43fc84d10dc9069e0b181890af213ca0b1c1630f02069c9e9844b03120fa416087830af226540ed896f0b920fc487b80d11639076e0b18781034e0fa4160806f24721eec3da86e6834f445c0c4c57d08c62ec41f481630efe01bc22581890aae165c0d58521099a21c20c4c46307d2058c3e287b70f821ef4160806f0afa1b9c2f285e1047221c42ad8189188a076c62c418980de21c428786bb0ef6069c0d187770afa300c268864b082a2a1c5cf8db106be12a40c4446387d2058c3db87c10f7a0b043c0806f0896118c3738d330a922f4c5f78bb908ce2fca2a4c54900de0b040b187b70f7a112c1f4878108c61b9c3e286bb0ef6068c3bb8f032356149c2ad850f047229745b88bbb06be10ea2a4c3070945124e123862c87d315ec2bc8be124e2058c3e0857b17c60fa403785490bca17843408dc30926393c3048d348a9301bc16081630f6e0fa438486e7094215ec2258be70f822ecc90392130c9616ac0f386250b2e393c26786091a6a370a251c14323a90fa68fd81630af61ef45f242c185820fa4938443b8ebe48fca1342c180de1aac0b1877f0f0215f42bc82c10a4249240da843b094615242778c3f150a152c71284a91a39152625181630efe01bc35582c10a4206d43c0857d0af213bc60744a382c6112c3bf806f0d560b04223c5210356165a21dc6d500dd0b0603786d502c601bc3b3877b03461ddc2be857907d2111c2ba843b18aa30fc35d87bb0f86314c5ce82c116de15244798845284e0c2c57d8b54887715f42bc8c5118aa30fc3558c0f0c9610ea223c3e902c61e0c2be844b0f821f1425192ab088e03444db44a382c601bc2c983e90d5616e43c387830efe15dc225928721ee145c4da81c6887738c42548d2887d3058c03786ab0f02))) (q (q (ReplayFast.packedGroup 6 0x23603684231e5e00dc20e8feb084a3fbc2088fe9011a026c21a83c907f2195c28785b71f8e19cc7f693ff01120e8c7f380530f9e205c4c3408d884601b409b8fe700a602342338fc708223fa42128fef0c8202849448fed084e17c41108b0f10021f2426e83d288cf108c20e806d1fd610447f4808d0866109c09b8fe700a617c41cf8f2f006e3fc42688d65084a3fbc04486450d0e261c40b885d0f9e0f4c086867309b6143c23346458112108c20e806d1fd610447f4808d0866109c09b8fe700a617c41cf8f2f006e3fc42688d65084a3fbc4c38279102e205442e87cf101e0f4c08686731b5e136c287821f0452127c3168fe10e521aba233c6af093d06968bd885a811b108c20e806d1fd604dc7f3846708ea10447f486571f8e0224029839f1e5e00dc7f884d11aca10947f780a5250a261c13c808d102e205431687cf101e19cc6d7850f045206945ae87211fc1119e036842308223fa432b8fc70112014c1cf8f2f006e3fc420e8feb09a235942128fef0d0a261c13c8817102a1f3c40786731b5e143c10f822907ea2d747f087211db104de03684231fe210747f584d11aca10947f784111fd210c46c3801b00c60fdc28b81c70b2204da1e4c09b086a0fda1bec65704e104de211841d00da3fac2088fe90cae11c42398fc70cea037c13c8987102a207c11082ac823714545ae40e7a6a209c2070c64104e10236044821f048e3e7402982790072119a036c06d011a03841be82330c89038679d93191cd902361be806d0822109404686550b9a3ce426784c91e7a051c79b408d882201b4799837d011a0f2479b408d86fa013c017806d084a3ce46778ceb073e11ec2878cff1e4a022431a899321c243443e380e701c20234985813702361ff2322c03926922c3a1e4d0d10b25051e26e85eb073e1c4c253869b028e002c1e8885b0f92215c45c88bb0ff61914361437d80da10742088f331e623cd4053c37d086243a4008801326b60f6a036c41d082201b400980a7079243a42f18ffb201a0df480243c9884a104420e871500da004c05383c9094200dc87485e50c9219dc1be8a9b201d19de2508a9b171d192601b8ad4879343a41e484c91fee40241be900087932b9480541478d3617ac2ea84dd0e26121443f887d0f96235469340a7828e1c5405384c9073e01b400984a1115e2004403880310fa22e43e586770cf6045434d80a90c920f24242467ba1d6404a33bc5d5150d19262ea869b0c9216ea0a3c715014e1324267806d0942104421290071af24054050811509ba003c7e48e9126324bf480d85cb0bd6051c11a8b0f1aa61844400867b0cee1c3c40987c910fa46bc1e593f10905051e462812b9016380a053c06d0026109405390190bca43a2053c4250e2a12842ea80a71356178c80b88af0bd6201c40188b90f961c4c4f140a78e2a1284095406d8e2a128420e8411084a051c2db8b5300da13242669003201640640538b3a8257013c2ea8b1c814f2dbc87e406d96a6285438a842514f24042007c115074600dc02784dd1422169c1e8885f0fde1f5c007812b014e01b25c7cff9099e3ff2508c115006e013c26e84851422221a5b7c01116ab10c41ed4b538e2a10940a385af1356132426792fd1d1a363487449aba5fa3a3a0a3c715084a051c50a92fd13563a3c2648e8c9357285438a89ab099229e626790150baa3a824d5c4250822107450a8a790e2a1284801901107f213344d58431167717547fc804f163b22bc4a0880901561fb409643b9809e13741dc44879906121a50ac715022a128463e43b9a2ce120a0a3c71509420e9420e8411084a16d42f285e30772051c015804b142a401c807901b13560fec1fc837d202a14142138ffd022a13746584a15874a1c541dc85b5028e00ac02585e3083a10442128a1514f222bc40087c9163a13248019017271e2b9258ec5e32002404c1fc837d084e22f47fb4ae5a0060df47fc4a15874a1c541dc85b5028e00ac02584a1015304541d18037115e36040548800828f1c542f185e50b9616b425080370822109450a81472002401456ad00715371a6c3898ed4828f007408683fb07f214140b88427028e0f7454d9015203632bc7fe4a9b915e2004403880310fa22e43e5848720263fdc543c7130bd6278a50ac4c909220fec80149aba00e4a2480c47158e2a00541de4715953626ac38a4a118fde1f5c09580ab00d91c565088069014a46a41dd8d33077a1c5450a9012935726ac54d8a87142210444db91a9142a40124d5ca11084a2b544578807117226ac8d4901695372a1c2088425097e12a454d8ad5136e34cc8034ad59a66406254dcd3320292a1e2d883ba94f3402c7ff9289201128662138cdc942b173401b8cb30476202474087ed0faa02ac038800b0255284620884250ca9278e68a86ca937f1aac4dbc50f093919561dd9277077a16bc7478e8b002619549448e8c936b17842f18ff4935708ec01e87131b26169c929481b8df637d23f9c54f03161fcc40d826e8317057c1ae818a932b004c021921e932708ec9d04989931226ac1538ab693130a8c15289e2930f09e494f497d8b0a496248fc5b90b6218aa479c46d0cad0da62a3924502be0da496448c38d620b1a19ec15f067921ee26c928909ad21c63bc8340908b1d249ec40c988b603220f2c1e5257520de3e193588ff3) (ReplayFast.packedGroup 6 0x13ec5f449958dba1cc2387c2a505461c3c0ef89d48e1f0d2c71a8ef7029a14f618a8156869707941c690c500b64a448d18291036e06bc06791dd0086011442e872908ea275a0f2c1e50a7a0d2c33d86c286970d2c3878a2108c51c3e57781e500b60214021853d06960114394870f0cea0d9c4ca49d794822c5a4cac0450e52010c42e8817127e09c44ca842326f218c42db86cf0ca24c940458a91118d0a5e14b82a115e51c3e42e826d14822c5c6a486cf08161c3c57a829713ad2906076841713c90d2e02d81e5010a010c1a58ed9150d0d2e0f28a79069617dc99681431442016c0428043002a43141d38a9b0c3a44ec3dd92b70d5e12740ab8aeb04e10d2e0f28a7900b602142fb93470086004c13a8271069629042d78ad094f346dc29ec05b03ca02140218013218a14f454d8331053a1eec510827504e20d2c3cd81b1037e4bda4d1c7c3230514f602d81e5010a010c53d853c90d32ab414d8a8e8a7b19ec0f2805b010a0114021853d04e24de44778a79134514f60f2867b00b6021429e8869053a28844ca8a7d0b6e1e043da932d0ae248e42ba4a7d932a3b64345453d8cf6079414e8c95074e078c3e0853d0b5a16e42fb859c90d3079402d8085008650b2382c7c123cd14f6933932488df17fc382932c885f07f47d441e58cf6250c0f2805b074e29f4236913d17460f6c21785b90f861672217c05b14fa11b41ed85b91cca2e8c89e846f01f2112c29e807d03be07941e283a716f62dcc579842f10d2229c2ce87870f6a220c5c09261248a293253ec1e50d1914f653e853d144207943454a7d871e250a29ec38f15aa250a295c52b0a8a14f453e4ae581a211b40834ad583ca20743c3807d03be016c34680f908da39941ed888322b609c20f2c1e5074e18b42fb93471db22884996862b01a20fc423685b50d1e1e1c56a8fa722d92b5606881df020d2b461b38994955f045c2688423081638120f2c1e50662250a54dc5ff0df24cb21a5c63f069609a2548c855084e0faa42ec221046a3b320f2c05b03ca11b49a3885d065a388a0f2ca9103ca250a548c7bb0d1e28863328a20950f265453dc36704e929e6557829b1521287e33a8715054e268a50eca1f05422ea250bc78122e5276615189d8942b285c1508ba08e671ecc3994a118f46151c33149e1a522501c4f04a098546281615089f88e2b275c38a8aae93c7102481d49e18cae0a324e8c7bd24291b5e355849c8d9b1b3436b85c8937f0dbc13a49bb93761a0c9c049bba1061a0484949b58f0213ba4d4c9a9136a0a9415189e0936b28741508ba6936706bc0ab49939412264c56849ab93563d4c25d8f62935712f425f906293270a845cc4987854a0a9c55848e5a0da419a44bcf73096e3db242ec5ff0df20f7a412c41700760eca11fc1ed00b60e9c021823e903f09e431a91450012096240ac4151029205e11a82211f852056201907a901f225c41247fd8df60c123fdcf6f097e42523ecc50f0ae119ee192867a8533274457b829917311f3e28784d68f8f00ec076937e815f022c0574729846a08847d846cf846a08847dc46bf8bb61afa054c5bf01511b0e47286cf0d851c864a982a512151c561528b888e1f0a8414a89b28d9f0a5c14a89de8d8726ec1508afc8cf70dbc1ca4677846a34d215ec3a703d6180c15e8ef68c9308d465346458cce01420bec275012a09ba098c17d022204c22d0c10f263d0af615e85c88a2b177c68244b384621cb2044c03b011202bc3ec87e11026214c12c85a10765119e0678290886735841de43f181a2199423690f6878f45048c3421782824e0a054c2612219003e254800e80db132c4df404980da108c0548f9d0092380c024822d0cfe17b42e6936a815301242e68411084601b47f4841d1fd619fc70182350151039e0e38151060102a609b8fe7013717ac9b5408d805e0f1a024c06d084610447f4841d1fd602347ce81371fce10947f78ff1013617e479780a5042e012400d80a10432039c87d4049884601b47f8808d1f3a10447f4841d1fd610947f7809b014a012402c922d01510bee31e851507f50126211806d1fe23cbc0468f9d08223fa420e8feb026e3f9c10b84251fde026c2fc81eb006e0ea42688d65014a086410d86490a1e145c2338fed05f60bcc0b881c70056040402442fb9e5e3f842ec82311c59085e01b821f048e3a240278132826f10c477340a980da108c0468f9d1e5e00dc02580591d1202a410f8132815319140368423011a3e740328fe7009610447f484251fde10747f58ff1013617e40f58f2f075213446b282170c92143c28a8517026e3fb421983f105f611e4343879b0caa18ac4da84b30151195630e83268c9333fc8da83f68c8b01b4211808d1f3a0194030805908223fa42128fef083a3fac7f8809b0bf20ea42688f7b08ce0fdc1fd85af0c7a3b6452086ce88cf108c03684111fd210947f7841d1fd63fc40468f9d013617e479784d11aca143c28a85170ce63fb409b843308623f9c17d84790d0e408c31589b5096631f217dc5f909a235942c785910f36071c25482fb001e4e0c1238e88826f145c28a85f90cae501c23a847321f61a1c2c88efb0f360bec0e3409b83d63cbc1d480a5036e06f402e809b086a0f246c3850f1fce3fb4093802b026e11cc2ab855b09da13742548a7b0156281209bc0f90091)) (q (ReplayFast.packedGroup 6 0x4f1c97781eb252207b48ac828b035e1e0c9614025804a5052438c1ed04dd0ba643882e891ef23dc25284a91e8123de7a484bd204d033600c81df019a01dc96586ef24e5033600c810523ee033437748ab98422ffc2298c248f8717e412391ca8b832fb42e08a668f5f130c258904c8eeb089c98746f78dee18123aec04501091d26060804325b51b0e00c87490e9a3bfa2a2c1cf0a8a116c05587e2853b1b0c14e47159326261c4ec89a48e1f1c54504870e8b8b1d141b691d885ff0bfc34745b39e2a3c0483f84111de1158e17f868a89ef1994345447d8f6e23da1d5c6450d150ea61b382b905a10e9e10293b0874b0ca487a40278eba22a200cc7c3004e00641d2907d12e10e964b584f700322812013c96b00320e941d584f509f2009c2698984804f0e9c4b540198f860064a09896b004e0e9e27a8a8f12cd009e4b88019874e11f496f89c70f8625ac0138019018205ec3ba896d12be2a9c1d4896289331594060447d92be1f0c4b5847d09ee158c2508027074e00642d980c10f5e0294293897512f62a9c3258a9109320f8c4a688ab12c516ce23e85c50b660e941d585650ace1b9c50d89668f5f11f43e1896b12da155c27bc4f712f111f64af87c312d60e9c01380190f7a11f42b185570aca2b440604499839a1ebc891447d92ce11f448e83a7004e00644af80c1066225340e687bd27560294293896312ea1ebc24c896d128e255494d897a89331f0c4b5850507c615cc36c8ada88fb1f0c4b5895f02f61dd44b6896709320ea61d483ab08fa0f8c53d84bd1ef92b561bb8570959b075c0cc8a87836a055a1d3ca8712be0e941d383ab15aa2b3453d841115ae3ba256ac3a707562b54548840b1e16137477a4adb94f60ea41d5847d097642aa568d3ab12da25ec4ba8ad112c52b5e26e8ee294f70e941d383a9075629ea566c42308122b3256ac3a5074e0eac84484dd20e51266553891d12c6159c4e3849912f52b461f1864b15212b361d383a907563bcc26e8ef8954f2a9c4b344f789ee259a24cc3a5075625d4325849895230e9c1d483ab15212a9e2b2891c952342a426e909a951f0e941d586df09ad2a1e3e1896a94fb3e240ad4a7ba0ee13748374a7987c6459252bc8d5000a35b2520c3210df64b42516c5df27312876214882510c2328a50bc197229928562be857b091128462ec8633257e07e2503c5df25e128161d583a509a51efe01985d91baa07d21cbc7bf072d1b6e37d86da91b3175c46c49dfa2820ed24eec7890efe1cba101c5f10405275e3c4876c938f0e9c1d4866508d211024aac55912a926a617a821a934f02940c5431b83c20c6c0a08a170601251e1d483ab128e469c4b64995881242824aac3a90756355a497c0ab03151dd62ad877490f71bec71147c3874e0eac570477582da4a4a3b2c0db0ee9198e0eb819c8bcf3bdc9484369a1b60b621a5c1d718bd0a165cb82a1140d079622d8b7081cf07941a58995088e475c77b892f144243141d385e701ce0a144ca8ef706963b9c02d8085085a010c022846f11de10c418a836888df27941508b70885b07843e1831b22e50da61188a5a857b075c9e140e783ca0d2c4ca84471dee11bc497814d01ce3dac73991b924ca10b2073c1e5069626542238ef708de3b9c5109229125e0e3402d8085008609d4073868f21ee49943e082bd1106145c4d442bd829a075c21640e780b602140218275008a111c8eb8261125e3bdc0a6846f144248a47738663071a4314234836923f21ed43b281c701ce054415e4765832210b21b4c91f0d0e0da43cd428583ca0d2c4ca844723ae098477b846f125e28840a692290cc60e34862805b050a1a3c3cd81371ed60214021804523f209d448f8ab911de0da63b289550ea10a1602d83a7218a07941a58a2125de2654223892f1dee11bc8eb85e7010a180c4d38261050a01141b48ee72752011434385e110f643da4d3c1e5069624bc3e08663116126561a581e5252247a49a391f90f824eda4c7ca4d170211445ab4989a5524a724aac51109dd24be71a92911cc9198e510838d218a1eec89d86af0cc606bc4eb4663a5de0e9c88591d70c063bdc13083211dfe26542e44369a18a0e9c00985e717150d2e0f2834b268e46d494891b10bee4cb43168317224e0aec11f82b1276a09d4a16942f06ae0dbc5088e570cc6281449789a7154e2b5c516836915b5198e8da82530cc6287450a8955054227c24aac9df12aa2d6c52b83698cba0da2331c2a3054a26244e3898f0cc62772508c34b03ca4d1c8da9291236217dc996867101b643141d385e68cc72844340845086970794862805b074e0d2c94880db236a19c471a86031dee085c23783150bce48ac0428043008a0af613082bd26ea09d21a5c1e50696016c7738663019e19ec50fcac5140b2ab415389a093af050c97b49a9802a004c0c881788e1f287c56645e7829a179c88c4663a522468c148442d885a15d229ec35d0cc50d2e1a58e351dee053423781e51dce46d45718447218a0e9c27785e70a7a078472645e7871a077c03e81c72562027455a453d8a7a1c3c1a58e351dee053423784ef03ca3b9c8da860303d6016c04289930026010c022826125460a142f384cb07f623bc50287148a7b1c3c1a58e351dee053423784ef03ca3b9c8da86030a7a078c0ef8151245609849e889951352) (q (ReplayFast.packedGroup 6 0x4bdc1928bc717ca2f745bf82b70bba1b1a15bc7b102260efc2bb88d511b6042c3f682b7025a05941ac873d085641a2536c7850b021e4c9e68bea8fd71fa43b7c7850b0216143c9876f0e5e25623f4c1c10366055c1df839d1aea36246d98d03022a39dc01e931f0fd6201c5368d891cea340c73b83bf073a35d46d98115263e1fa443e8587268e368c69282cb1ac929b61c88e411651292e6ba8dd892af0efc1ce89571c2235d47c28e210d7e35aa3e9c7cb1aa51ea62c2858319e11e3673b8d311cee12ec681476f8b02161419689588adf00cc1128cbe83770efc1ce878d0f0a16040d981bb0b0615ba390c4230e59198e25285148b8700cc026822500e114ce7c28d7e845708ac3e9453184661efa296c1fb165217843938e7a8a1b17e431444df949629b2056c0ad199510ae26e842909be10ac9ef850c877f0efc1bb83750b850efe1df8527036606ec296819d0b8514b63c687850edd0efe29381bb0a621c841df4529803602121dfc3bf0b02160c2948c17184614cc60345298a5a14fc2948c1c8a5b302c2968c048b870efc2c085830a5e308c60b853b14e514be2978a770a5a29c2297c52f0a8e3072298c3bf0b0614c4200c4010a821ea2200ca710a5229ba1dfc4010b06161c1df83f48803170c2c0858708e210022e1c7970f0a1a2c5cb85870b06170c1fa866323fe2a247044b978b0e160c2e183f5081a101c754866323fe37125c7c69b0d3a2e266d98f851ac9170e3c283bf0cc6170c5448e09080e3712544c41f081a36a2200c401083210346f944019c12100470e45c38b5e170c2df91ff0b39198e3318cdb081e3822331c425081a330a1dfc5af0b06161c8be83f7077e198c6e284251971198e20f842119b514c62c085830cc629fc53985311511198e2c085831a9e198c6034b6f8f221ad25aec31506052d6ea18896b0d1d2d4e3da868e96771b443974a4b94962932596c971142d2cae2a190688da31b7436885c8852707bc0f58292963b075c543920c929301a40ac41618a760582497c1cb0a9e24ba229c48b09d90096229802490d721ac4a44afd92be055257bc06323312bd60bb874f06ce4f8a575c9fd03352b6e1fd863d0ee12b5e0eb919f03312b4618a9208907f075c0da8199016602e44af42df8abe0b7a284c0bf016e25520b0c1610a1220fc94e4ab580b61d72553c4150e5913ce074803309e624d2548c001001604ba547c5bd0b6a18aa033c5bd0bf217dc033802a94f71874361874702f129e63a1876c943b155c2cc81ad254526761bd819e8c2b17e412386288c2718542cf86128d9b00c403845fb8bf6267200cc0190d99285e00c92948cab006432a40a9803202a23bdc0190ef5069e00c81a685830064160451f8032147a3a3c0190e8d282600c8d828b3b00642ce4175803205d22d5c0190b55281600c8ab493fb006493049d980322caa4e3c01916590c9e00c83269327006477f498b803250ea456c01911591a7e00c869e841b0064106498780324ae20b4c01902d1261600c913693070064890498180324b2a4bdc019259925e600c928092eb0064967497380324b8a4b8c01923651bbe00c86ee92db0064946496b8032478a4b4c0192219259e00c917492c70064872495f8032438a4aac01921cd01fe00c807e8057006401545c980321722174c841107a209c41682e88d671acc288849e88ab07ac22a864892a725dc4b784f912d1253e18a91e0929b06f40ab47fd83de07ac3fe47ad8b621eb24a4c53714f1251e2eb8a1c926f010c50b47c7882e1f1a490c04522a1104e22584128c6f102c31b491d8082442248dc09528450b162e382c48d2704fc8894145828a1a4a2cdc4690b3501be0378d10922b01bc6d6491180de3232487c06f1c2d242e0378e12921301bc662490780de386a481c06f1be124060378e0e914f01bc70f47e380de37423e8c01904ee030c8f747b983a61f8a3d6c5b926850b1637f82c48cc7152c4fe44578c464f12014c5c7005246fc50d896488ab0b3c438445386ea21c21cccff300923b3a1aac0d121ed0cee2da85bd0c510ce629c93ba865f1edc92542e38f824d92170c7c122c50b7e0b68662818724dc0f581ed267e030a149d1e1124101d60a180748187030c49b8293123a243c23b40c3926e0b8c06193c708a60cec22a890f1229030e1718457126e0e640f781eb03da4f1c97791590516240c3c886590f061e2c48a80c3036e06bc9508355065e1eb448581d51212241c2bc833905c20ddc48d82df06ea240216fc73b03aa0e0c2bc815f248a151c4539069105a1f4416f834085c30e0c0f781eb03da3f947e982e11f590e664888457126e07ac0f692ef05161e0c0d787b90732248a3dcc9371222252497781ed03d60a2c0d787b8922324dc153890f12e50cee14981eb03da45644c1433983da0d5c13742e3923a24dc22b892d121e262c0f581ed278e4bbc14589110f0606bc153832f129d0b8619c833b05c20b8c45a490f83d607b48ac4457926e07ac0f6915908ad1c861bc866288af24dc14993c708ae1c84229891508aa260a390c93703da07ac14581af043e2c5c31392bb126e4f1c39089150542254a390c937278e0a8c3904457926e4f1c48e898b054a2442229c91d126e0a4c22b84531221115e48e89370526117c22b898088a7114c487429381b619c4149491d926e) (ReplayFast.packedGroup 6 0x17225d5c95f17552fee7b88f8097cf3afc76384091d851c0e38184c3098a40ba381d029098e4162260c4c11e95152625e84bf097242421edc54907b51bfe38186ff0b912f964af81ba97bb05d42914bc984ee030c337866b034e4d5a31ec63d03811c9636882d48e3f1c7c39281c0965309045944bc7871a257c3c24bad93b21dc25d4c1af234113a603184e8974f075c0cc47998f0e1e643454ba19f9a3f2c1ff8fce9353195c51d473397421e2439946018c0226a25d2c8710f6a1a7c3454ba18db22e7e3d9876c82df05bc0dd4b9d843627f44b181ba973300745024b97836e06bc0ce4b8f832a063c0dd4b8983ae220a5a2c0410bbe08d49cf4b4384864862594c5d11b8d2c060a88af7829e06ea567c3ff0e591b6e31187bb235a1b6c54ec2b504392a564fe81ba951706dc0de81269513257c8974a7b938627cc18589d494df01ec0eb89fd033929b669e92e8949706c40e18106944b2a5441b862c8a3b1d1c28e49ff8f021e443474987827a049a4abc633193d0d26138834904e923b63c785228bbb177498248e78bb217747cd48d593d60a6c5bb48c396f60c2c5a248ab92aa13b2057c039015d212e51284fc87db18cc1f647eb84423e923f4c62d06620a723eec9b113aa0a544d040b1a436206c2fa862a803f007400f801b0c2e29ea01bc08b030600dc05887dd02591b0e1c486c303811cf6045873c8fc30b2413a47c784662a9a35ec5a70d7a1832274c4e924e91ea62668d328f3711b48874797871605040dd47938f76188c8fc478d871a050c0eb888302a602044fe478583be033c0dd476f94124ad2395c233046a3aca391c4b509fd1afe3db92328d5f138c28885130d5d1ac693b81548d5f07040568a9c8d53050c0ab43af8bbe0eba353c06100ba06ea2fdc5db23f916a604e81788b0f0cac39845858626261a2c1c7910bfe0d541ed45818dce160435386a90d0a1a1c0e04581974a1b9a267c4cf235102b60568af68a9302b42fd434b815a0d2a299c0ad1185068e05681a28a5f02b4a00452d815a1aba23fc0ad1d0d10ae0568efa880b02b48ee43fd815a408a1f5c0ad24d50f8605686b0879f02b456743bf815a4ac21d8c0ad24a90e760569184856f02b447342b5815a471a0e3c0ad0e450706056879a837702b40e341b38f3e4f02085ca8b0a5d02b60dd85df015a042c20b803b2711042e0858cad021602b40dd8dbf0782343a085c1bb021612c40d981c1266d06ce0dd80ad036610541ff8e08836706ec08584b1007e0ec2085c3cf0b0e39d40d99347037600fc05683ad077e0e741fe82b50bae46344248855056e042c6ba8dd91bf210a431983eb001a39dc8cb410b856e06ec01f80ad056a463442483cf07fa383471c810b0a650ade0dd803f015a0ad48c688530fc20f3c1f08dbf056e35743e38ce0856f36fc7df81bb007e02b415a918d10a61f841df839d1aea35643e38cca856b0f3c1df839d0856396a085c113015a0f3c2c38e7503664d1c6f784290f92042c42a89ff056e353420282b4885735d471942b78b52169c15b440585b61f0a1fec0ad03760efc1ce841507fe070472d8d751bf10f3e1b881ba8723202c14142b787d600241e741c58cfa44c20d9c1bb07221744695803f015a06cc1da884b0f9631ca0e0c1bb015a105c20a8dbf19b506ce0dd83ad1ced02b6056847f085613741fe8405038a0adc0dd83ad077e0e746ba878d1cea07042c281b30b06055c124891f093e04348cb85d70bb6396a0e2c1bb075a0efc1ce84051aea1e342a48e750f2e07142c08585195a34c43d4803b0d3a45bc38484f90e2e33dc18a82490f862d144898ce503fa0a4458644059cea07042c085850366101435f86df02ae092429689130442350235fc5810b0a0adc4ac440583760eb426b876e87fb11fc21584dd1c2206ec1df839d1aea3e147108d6b0d7e344a056ce750f2e1e1405683fd0d1610121fec3fd03760e442e88956815b02b499981ba88ff1e4c1c8847f18361cac0dd82270a291e4e73a8587268e374c39581bb0b0e39d49a38549197a00ec2c0847308e2037c33a8de9084623b463788531b9e1f847df8d548a93152473a472b83760eb41df839d0f1a1294525442b8e5639d40d981c102ae09243cb81c50b0a0c5455f83250f862ddc14a842a8e570e441fe81bb0ba234ac1d68e7725fe465c67488488d1301641239216889f0d7c83440ad83760eb41df839d0f1a129473b8d7501590ade0e081b325ed06ee15b87eb1cea43143f487850b0a1e4c98c83910e56113c7108dd31c3a06ec70887130b9e13740a38c1283770adc3f483bf073a16042c184c9160215ac2b683790375113e15b8e7526321e143f487930e561e5c3f58689072216042c388d50cfa396c38988ab187a113a46ac2b71cea4c643c287e90f261cac3cb87eb0d120e4486285810b0e30943898def1cb62ff4706909f1d46137471c47eb9cea16042c393191d5211c23d8d14722691cf69018039262515de2dc85b10c5110ae1488b08856f1fa46e582b70e2e361418a87e91b960adc38b8d851cea1c4c1c882490fd6135c2c185850e12247c24f8015003a02142c089130c5a1f0c69d91e908562d140fe8b0c885713e4a0581fd16850ade0e081b302ae1fac3f48e7509ae11ec5c48d03060e29b42c385851cca368c3c68dcb171e31940e081b30b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9940ec8a3892371eec43889ff0d1e49e44b593db123524b632a80bd020620dc1ab892d089628e66348ac320d22ab2496c8f302064ff2479c6550f7603f43478661052a040c4cd8655016a1eec3cd80fd0d1e501c14a91bb23fe040c41b826b11e6030c4968ba104f23e947d584151f4523ce32a87bb020603f4347866111e60a524cdc87111e5195632a899a9463098490549c79472496c89a48f38c2e1eec4e34655820620dc47989c1020620dc14a87c323d224b414a93190f761e6c1388657147604043429415020619543978a310c7e2abc0e04a318f76264c23f8a2f837e055a32ac1030caa099c4bb48f3852a4c644794a278f761cba479c10304e223cc14a87c323d220dc49648f394b623cc48b49c78caa2cea40ec10302b1152e5148ac906be2ab2186ca59061a290a14ac2950d1a03fc40e854b02063a4c633481d903a0a52065c0cb04d124b65178b70852b24b44cd41d9852a07624cdc103135d26365508a9706162aa2496c103125a4f1c905825f1313077c4bbc07d10f524b62a5810325e6192449681010d52244a496c1030f33437c2f9c1df02ad152e0818c6089c307ac17fc649124d0a56270835f06b22aaa0ecca310be6289a0d8c54b0a9e3122081c329020506465f68a6716f62624533924116c5040e081819110e2077c17f81b1016a02ec07e8afc836309d40c8c3770207077c0d8810310e2064413a41038f32040c1968a8e820706c40ef8103032302d405d8afc820706c40ec8105020606420d8c7990f8647a496f81b1231e0a52491c97b12ed1e663cc80bb016a077c96f81b1103a248c57e4799836224b43cc8274925b4b7c4b7479986ea1a343cc819183be266c0ef8ae504e2195c16792df0362053c07c81bb1306323404e81910ae2260447783bf125924ce00f8c0a852b2dec5868295158524b650d8c06924707ac4cc892c83630ca40d84919814a1e648ff8116919f16fc31f85f503811cf699e824e8b132554277436b86b22da20fec4110e7906c62c481fd0f6a248c05e80b50176233c43881b112660dac48c91e9178e479474f85e1003a29e40bc491992663b642c4836b123124ce43889c70e4e4762495c0fd05fd248e13a88cf86ee07f6467832d151e248c05a80bb12be07f44c64923924607f619681fd119e24ac5478077016a03d405281df0f8647a498c8ed9022e05bc48c492b83fa28f4467832d151e1f0c066802323d23b6465441fd919e24ac1968a8f016a02ec4af81fd131924ae0fe892383be233c1968ed9245a272c0658ca88d671acc73184091cd11ace211840b1d4d07f6467832d151e077c2c48077029e4c640fe80a501fa03d405e86ef022e30a44c189ff235615c426986b283fb463c0fe43f1813a09a20fec8cf03be0cb403b83f1268e1f0c8f49319029e0d5c76c8589060e0b3c491844b01f209c4654809d03761e54010925f0d66244c26c852720d2502457f81fd167d248e8f48a8f1db203340118ca8919f0c1c4678a7703d621c44cc83570d1a24cc495844b1656463c4914a7794ee02d405d895f119e263253bc8cf135925de1ba8ba68a7f1624540853e919f0cb40ef8589029e1a3423680f914ee16d44388ba325fa233c4a9925f0f2a06ec1678190919f29dc19688cf12ed29de34680f901fa11b40a7807d00ee0cb40ef858925ae1e644c181bb12f615c453b8c8d1706431c9b7827123d2456a646c0fd25fa09c41a485ad0b5e027468591e904d12e0e26983bf188d29de0a786b309de4dbc1df85b909391ace2c489588a831acc26c453f87d214fc2a08a768f474c6c16b41d983b20dd45c140278f46009c2c649d993b20702641c10101f206ea5fecbfd03810dae3da836b0e8a47643b882cb0dc638bc0bb856c8d4f085c0ef86a70f0a086263fc6ab024d1ec620487b0983b077c87c43f7844208cc1188e8487e32a3c06883f122fe11b45728445221e1e043c38c1c813f027c1fb47eb84621faa0b9c173110531d63c58770984b1e246124c6f877e1272635cee1084a416215ac021056928461d08a1082df010c0b7802a98d32b245618547145123b60dc88ec8a6b126c50d452b847641520c8c4d909ae0644289857085730ae49e744018802305c603853514e51006295840098cf45dc48946c397621b0c5dc4a038cce280a361c4f917690c9e19386c2945f2c0c14a8ab8803321c400c876c944728bc511830b144d0f7e031814307bd31961df84d695bb100c77e4ab792aa258c2fa487b92be055a18bc31710f513d655f8abd09ea2b0a54fca9f156e0c2c56e44e789ce135a359c6b309ad17d62fa870698c34b5c71145c18216170217fc7b505fd26ce0de89b298bf0f8423f8c5b86520b5262cc1bd05e60a4262bc0e724f61f0a271c4e3038130fe61f824a98a74fbc0aa4c45a3ca4b12621c5491f29310604b8448987f17e42154c3d86162b7a296c47f0a5a135a61cc289049530de3c887830e5d30a608b83be984b190c504416f92be05ba5f2c0f501f6010c4bd80b317c91b6e1268059049a388c3ca86da983b010c04b82c112aa0efc27745638f6a1a2a0e1c52d237d06c63da8562820706c40e18102983702b41ee4c15808e16bc8744c13856a10aa605c0ff01ee06ea601c05d04352e6600d8b9897ff199c13b80c3071a1eec19381c097530ca45d44b9980222e625fec97d0e02) (ReplayFast.packedGroup 6 0x2be206bd1b506d63b9c2d680d68fcf132c990473da43a0a4222ecb25165e13ec3f3428b8fa20a2a22ccb0d21aa117422c89ee86330c6439e49298cae09b23eecc65052d137e0f18154854b287c15289f105462752221c0b7017e075c57e44419c6a446499e442b8886110406c8928854b0a941508b7c86d746d477387dd17260a2a18fc24f063e10aa1aec4df06d624b419a835d09bd27165778215138a01742244b0da1b22eda560c7130d892abe8fa8474955b44945604aa9a00e102c7694a6b8bda0aa21b5c36b170113be0a184ef07d31e0453541b183620fa2535c7890f222ff2524c40b084642c2522caaf0ca1288e00f830d861a1a32461c633155914965618aa31592114451444f78e8e1492187c8c317d50c261848a22861b13dc2394309861a0c3c1848a48946729141858a6a87af0ec455483d687b30f645194a5192ce1db2294c7b50a521a3a519c37515ad0f6605f80b712be47121ebc3b114650cde1eb83d90b6e0cda31cca51172a14ec5cd40a38c72028a57fc01f004a2eb2572c9e516e20a6c5814ac1886a06ea53cc34f14f125160488c408e0702844a244c18e063d042608f50804f150c0134aafa2560eca4e7c52f018121a600f802512ce273a14ac29510d12ab62ec8dd503f12aae23f86fc8423007c012821123ad0d4e1328352955309942e4486990d22682550c37504dd2a5e04b82670c852a3e333881c95030be41684a55a62a07d2236c46d205a29548124a7fa0821c4c8224a798c7e1d4241dcac910762b02181cee7060529de02682a894b7050c93d8ee5043529663b4857491f307b447c86d09487007c2394a398bee306a2ffc3eb0b910c0e57883d7239217fc1814a33a49a172247cc63b0c7e071a365c11d058d1b1636585a30d89146e28d84d4880316cc25f89e0862f0c5c200441b91f2104e209841b211e10747754a31946242fc2548f989463129c25f8f8c942f047416b4a0b92c607e20d6c1b5035927fe22191bd0cd244923e7c4d90f9e135a4e6cb17102e100c367419394160d6c4e6418d832606340dd43f787164a6408ec11d07ed278e5e4846693c32f9c5fd841108463d9a4e5c63907e9267e94485bf136d266e067933e8f9f144c24f44c38ae2311a147d37d09860a3a31ec7cf09b118e631c863c932f174c679471f8c7e18ec38f49638082258a4c9cecb00923e7a261d37d2296130c861498b88624d6c9924989835e11224bdd2ab135125164f0894492ef205c394842310b925ce141896303e1179e2f392aa92e346fc50d421184c208424b5c5b70b5e18a24b4c6d1186d0a6614c899692c700e401e8ebe929f2f4455e82a316e9251667f835126f124ce55c8b7105462eda496c35f16ad24963cd8924925725c414844c595722ee43048bb6851f4254262908c819f4bd402c92f3019e0a3a108c2110b91246e26c84d70aae127a29ac4a10a6923ce1678274912f4ccc83d42ab8ba608d415541ad835a066235ec5cf0d7920a60198828838b17340e2422b809a08aa2d5c8710b5504ce1198132907f091c62b483790e220fa40ed2ef142d02a62d780a88cc3153c33047ad8b7e1eb23f5c79b12e51f763cd89688f0b0e343c2479ba78e0092356c50f099216bc1fd80230b62127215ac1fb05691a9e0eb899e8d3f15f494541478b9e051a099c033026519861ae8ed68a5321c434f408981da02220d8c53f036229fa236c46d082a278a236d04307fe412218bc4b5062d10062a4889687e3075c1a6d1db15110d1e7d78fb2862f12ec62143058f860aee4d9910a852f135c26c855f093d0a5614b87dc8243010c0608103802614a2065c6ad18fd007e96f8103003e47b40658103071605041a68103003e27fc9e741018a4a148c26485748197040c065801f25ae4f3a065c01f052a040c1c580cb26763e2408085ad0d4e253a080cc450c55032e14a8103019603e40808ed90f2e0484138834907e1048614a80cb151e040c08080f90f2e25ec23681410716260c04f807d085a1a142259319241647a412f8a0523ca048c2f0827506ae055c50d84d7060e15b44778c07170a100483440cb803e437c08189ff052a0e2c18285f9257a1a9a00fc2bb068e032c081838b0df602f407b80b503de02ec4b180ff0376048437783170f761a1400f81c0868f040c06583170576040c06586fb0f7607bc1c5868503820f844c9863f04e1032e15d810302820e2c1a380cb020605041c582bb069b302c07e8315233d032e1a692d70576040c0a08295071609c406586610b6e4cec3538b5c869b0aec14a81031db205041c5879b068f19546058347069a09ba3cdc14103de0e2c0658c0b02421bbc18a86928197077c1388661245a272c065466183de03e46418983013a25ec51942bb820607bc15d80cc8cab09c41a28274889b0844885443b8f3e10ea14ad3f5020507668ff825082070764081808302b107660ec8655020624ac0ac41d9820607640ef8655017602d414a844d01fa2a3c4c5444d8caa0a540ec80b502062a3c4c493fc87ef04840dd41d98caa02f414a87bb0c2e18740ec838d0cce47a4518868f1d3e4e0c4998bfe83b320743dd865501fa1a3c33089ff01f607643cd82950c2e02d4081883723760fdc4938b3a87ef1fac2268309128a25da0ecc8f3052a46ec32a861d017a040c41b83f7125a09bc48d844b1336)) (q (ReplayFast.packedGroup 6 0x15cc0b988ef0c722b2c1518c0885ff25640738ae085d7033c0ef89ad016a02ec175887115f90bae16792db00522bf2169cf890d610a5e3598bac824f125c09342938b662784263829884e7182455e4263819e077c4c18c6e842730fc128416f97e62e041858b4a82bb177c0ae415b83d601940154107a0521ebc7a540cf83be033c083807700fa2cea083c1df019e26b405c80b315fa47cc09e815b25b620dc0ac85c7059e0a5a067c1df003e041c067838b028214bc0b7807d0106098c316821284c7050419087fd10f5084e083816f01ea033c0a081df071614bc18a807d03be21ec0f5808305b6077c1fb8649052626020b7cc1d019f041c0ef801f019e21c4109807d010605bc31680b512be4bda0b7c107042601f4067887103be05bc05a887a82df041c10980fd01ea020c03b80cf10e202940ad84a103be007c183814f04c6094c04a816f1302045c614898309a633fc293827303f6431c21582d305fe0bac99989ba85d72d1c5ed8be3178a2d94175880f0a150bfe5b08a5d06b219ec5b842d391ca2d1c5ed8be316ca0bac418922284e709cc28a8b17139a2c6c40b42738e5226ec5624263819e09ba109c107016a033c43880bb03be2bf20b8c2130b91048e20f8a06819f048c08381df003e02d405d826b02b2020c067887b0b7a05c2091c107016a02940ad81df022e048c0a780f503760b3c1b384d918ca28fc26b412386520cb40ef8107017602d400f8afd03d6189c4cc8926820f077c091894d0246077c904922d0246041c0ad81df02ae04f40a1887100fa257c16986d504e60b4413182c685a7150416989f70f5a0b1a083c5a9020e03e42f941078246041c2d4808302b6077c00f84a305fe4bdc36f813d223a15dc48d42ff83be505408383490f2e048c2d4839b08fa020c03e807702b60d9c10ac15712be007c31682710e16094c05082150c920bfc48b877685ff0c2454f893d137226343d0864b174214f20b8c5b50c520bfa083c3490246077c0b887970246041c0b8c1df1299041e09181df145e16a400f81df020e11c4a0a808300fa0d24091815b1906220c43d813d06ee05c43b286cf223a1b7c2bb83808d9f007c3168649122517ce09187988b53048c4d74349836a17cc091c275064a0b3c0ad89ad09b2135c00f8083029e048c3c28942824709c41a48513024616a228bc517013d17f6524841120f5130e2618eed1e22107c78644c38986424c21090c089871094211908c87e72924788417188e20fcc261415b82b605c45e992fd0b62077c5688157027a0e02233d0551e9a060c76e41fd97d624120f7ce65264a1c048d5415b83fa077c0b8815b027e04f40f786ee83fb077c53e817182e202f40fe807d03be05c403b8b2e86970d2c164819d02ce0c5416341fd82e226b405980b903be2bf40f7c5b5222105ce78690c103fa42b20b8c3250652077c0b88155027e04f400f8173124a1bba0b9c9ad02e305c45e982d725fa16bc43881df04ea09bc51e80cd01ea37ac08e417182e6132403e8077029e077c0b891ab15c21e043c4879507b6450c9d592fd0b6a05d456a417186ee0c940f7808302e20e341fac01f128505c60b984c90592053c0b88315064a0d5c00f8083263201dc0ef92fd0ae216b42d7821b07ba1b3c3c1858f08ce17f41fa8775139a1dda367c07725fa16b418a85b1065a1c1c041821b029e05c4192931903be44149d5892113961b3a3bacabb158a28a441d8ab88d9f007c06f877510ba205c0fe86ce8eeb2aec4998ac5107628a22fed14301a227fc556844883df16d497e417380fa053c5e981df09aa0c542fe887103de123c4ba898105ae4c740b9931a83df2f4c26a82d7263a07ba2fec01f1c860c945e984d5029e128416485fd0916123c3c383770106007c49287748f0f3c0c23592e1227a4bf23bac5c10f0e00846b78d1b0eea38f23c3c98100fa25d40ef88830a5e027413845fd97a613540a7878706ee17f23c3c1df1e06166497e80f90f0e16c42da83bf1306127a2fec01f1c860cb45e984d5010601dc2fe891312a62f9c2e088ed09224dec16082708bfb007c7218315065a2f4c26a814f0bfa254c47a85c08bfb1354041807d00ee077c48985fd046a08847e045fda39617f459280ce83df07bc73588f583be124447a898097d7088c7e04be78042089c71e417183be23d40b8898097a7179488892fd13590996132826e979305440a78043139d2f1e11a93ae975b3a7474b84111cbd1626011848f0b112eae1029290851b475c601828c92533c1c4944ba79ce208ec7af4b638faa002c03843278c3a0c9a40fc22d103d24b699c892c92571e6c49541c5883a07123a6c05d16c50d4e3a6835281531e6c0544ba18a4e23ba0b7c38902dd2e762e38baa973707ac5ce46db8c461b6a5cac7911849233e31d88ce864f1eec19345818bc2160256dc09715b51a7e1c1869e80331ecc00c4b29806a2ca25c9c0bf15111bfe0e993bc841b050437f820c970b41643899054938b01643ae47659dee1d944e2442ba1fe2bbc2154037881e00da5b4c1e325b52d8e143821496bb081c4bc4b3f92f2087222ac455124d27964f28b71054e2eda59dc0bd165f0dd42d54b25a5ea085414383bf12f12c3612f828a95f3220c29789fd0e9118265e8860917a5287e19482a4925b009464782c086d7035c99e413b8276) (ReplayFast.packedGroup 6 0x4c647fa82451da61c8480e4217848e1f0c18d85f9042e1a2413b93191fea142c03b82451da635ec1188fe302a23cf441f901d097a1a844248813253e3f2414381bb05a6247c3e78296848b091429a8e90848b091429e8ffc888f08cc223453d809e08cc80e84478bb24da2122c06505ae17e41ee8447048a14f2223caef088e2b8c13590fa8a7b449c135836a8a6b091c02c852980860212285d1ed0f8513de2e9823b013632ca27ac5d301364c12270c9b3052111ce2878cfe88ab19fc2e68b290b4a2912172d1150259082e58785951006169447441c799ba19d42138474817b02f467385e50dc60b9205ec37b017a09d204fc09f0ac502f61bd8b4f246d019e05e80670749067643887b30c36188452841178056082c16340678db250bc0e3935f0dca17841bd8871014a47fc033811707d5019e0e380b7017e178431280bd06f6115412481d7239a019c0ce4455838e178431285f9017a092c1bd8871017a02fc53740bd817a1b640e3862c817b0dec0e38ce7017a02fc3b9818f032a21c405b895f08aa18b2238c78113ad11565cf878f080a05521f5c7670ec611fc2ff42e5817e0f0a0e3c01f0ace071c239837b0a51071e1bd827505ca15a48d486650f6a0dec43880a5017e02dc0ca811708aa47641f581c1038e178423f8ab7056618aa22ac2e50ad246a40528117032a063c05b866506f621c43a2874105f611540dd84490a1228e222ac0db1bfd0b9633287b505ca0dec43887730ee226742f0896715b617dc5cb844880cf06dc0b38066885f176452a442b8afa15ec60643f7808603f4202435d80724cc4983419186ba0644834898e87eb4a4475543498b2e16643e0847483df07bc57042e186760b8423a433b948611c2184c0810fa10bfe31a825a85eb09ac16c407d8be201f2175d08520ea103484042e3883e265215bc78318e9021603b8084837f17dc5aa406d877e01b20dac557091628742cc87892765028e194862312b21f040f182b705c6187c00f80250c321724311815702b206d40de81bf027a015c0a0808100561c1c46780a285c7188c4ac82e30f82078c34282eb18bd0ade311895905c646a417a87c103c61664342801f004a187c30c80a5056e172408b8c5e856f065c00f8c8f0b7e46fc0528025022e055c0ac81b5028224b427b8707056e15ca17ac62312b246a40f187c1003e009430f861905ea172417f827504de029408b81570282233a17fc61f003e009430c82f50b92188c4ac87c1063a09d41378919119d0bd619482d90c46256417187c103c61a1423f82eb837e0aca169c015003a021206ec05501b90a8e14d8b12853314b448d4297a81a0a4e15089e884c72354584421595722a8c51489a10cc22b220e1c1c3143508064ea835f13e9079e39d869e83bf2cf43b541b990fa120a084c1c105ea2a72068c1e701a211ac08440cf9e16422420590a8819b1d2c87440b989b22e3c4aa87dc81670f8453c81c0810718f467f407d84f2014c100407780ee06e401480cf16bd01de03e8029019a02cc05c8077003e056454480830675033606680770052007c19d89231359033e1ba8028819b020c7c481df056601de01480cd010601f403b84e117c901f60668029029e01dc07a8be5031a21c203bc0cd00fa01dc01481df165d03364d680bd0051027e3c1878b0ed900a610a8029013e033c52580a524ee045a014c029013e077c00f821501060cec13180cd04db04f40ab40298052077c04f821500ee01f41318277018621ec011827701861bbc8c9402984c60854041807d03be00a4398845510f6027c041873108aa008c0664029842a033c93b821500fa020c131801f254e033c0ef802908aa21ec011815715a2050c97989c1193623dc55e8b0704e610bc5a0402984c6027c06781df02ae04f40a180290199098e10a814f010601f403b809f019e077c00f826d01ea2bdc1968315064a0a4c43886ef02ea0efc4a185e704c62b844ac926f0ae63c0a149c325062a020c00f826b1336250a131d3250b5a39949928ba30b6e16e413184ee84db085404181df013e464c00f83251285085604f81df18a503e62ec920f161d027e04f81bf03be055c07c807d019e0ef407c80fd0106027c13a82cf003e09c49bd84d1071a0e1c0678293003e1dda07cc09f01f20e341c383f481f3077c04f81bf281d027e14b8083003e085413685e10c2a03e42bb892b013e28944a1426d852e020c00f82150c5a077c04f869300fa0cec43d80230aee30dc4bc868910360e0210ac09f03be1aa414b809f042a033c732846b1c6a020c32484f4842b027c0ef86a9052e01f404f80cf03be055c568813d042a0f0c2d885e50701085604f81df02ae04f4568829701fa020c03e8693053208549b8897925e6192437b892710f61b441338270842b027c0ef8157027a033c14b829919362b4495380fd010601f400f821510e209b443d825f05a5085604f82970532077c56892a701fa020c03e8693019e0d9c1bb895d04290a660ef8157027a06d456892a7010601f434980cf003e0e0416a8b9d0a6a0a8c14c42d38532270447b42a384be266a14bc159013f033c04f9277019e027c91b81df05a505ce1198296813f007c72182eb01f2053c00f80fd282a260c0ef81bb0652033c06f832d064a09c404e8981077e28f4a1782cf143609cc17f846b013e))) (q (q (ReplayFast.packedGroup 6 0x3e6433a81f710061f2c25586131e46090c38c8f5088ab3dcc0248f990cea2d12223c097004a010c496895f171d0cde27b8531066e3de43198f730887029c7c1443d8bd6215c3e588730796182c27c8460885b016404243c18ba619f420e91010b290c9e20e8f9a85bb2e640424297884e0a5a0e1c295151e0a92024d3191ee601247c582dd064e070c98c8f730092039c955868927da1cb2198c0431d910c9e98c8f7300923e2c19383c11f050c9e02493191ee601042ef8f8b05ba0ecc42688cb1f361a04898829685bb10547cd42978cae3cb20e1cf9b048e4c647b98f23123a20244288041009246347c5404980924c647b94049838609240248077052e3de422284a308f10a5e0e182471e46247440087c9009210f2101c4dd1795070e024862d00ee0cc4152404980ee34b434386851f364c647b984430092091c29a87c300b20b4c764842d0846080c7a883210c0249ec0e085410e5a070c14b42039ee6108c25940499f364c647b986751e46012410b8f8280931a1c3428f9b26323dcc2218f791e4601242eb8077020617c402980250442010451682a9100209dc13c87c91e5a19041348327158e4e4c28a40498be2014c33a8d2d043e092430c861f1ea228b410b88011f0620341018e7d05ba3cb402483e123a5110e7cd867501ce14841238f83042e3c8a21ec07708f211d42138cd51e461f0c5208492882f1f1448e43ff814e331c7c143e99e46174c2b743ab809a4da2030c411214501763e083aa804307ec010933900ba01845c742a386b60a8a1b5ca4d053628d2180c1bd0602300a19bc03508a90c6e086815925b60c6c8df82df093d0c6e33982cb21150bde03b80250885045e08e86cb022e0bdc297431994ba2d841ac8b70833b067439942ab80ee11e213fd22725cd08be1f484ea845727cc4f584f913dd07c626385fa82470b6c1884073862a342a032c38f063209dc1554049809200f479e404980ca3e84039901b0bda089c024900f01db265c63940c380ee2e2a039cf3d00e612840618e9125f212f47fa40c380e6128479e80c3200e03b47fa85e30786004c00a84b9095240644cf901481db01947d082250092403c39684152039030e0328fa1044a012480780c3159e3fd2039c0730092403c0328fa11af608840618ff50bbe281c11583ff082e3a448038ed300ee11149a380e7087a025c49680250d4d030e98c80651f4207c474840738092403c0328fa11ffa014c11085151fea4c6474880f1283901260328fa1044240742ec8073200e012440088bb123a2c3c7fa8ed323fe029c80d8ffd015f19fc6a9404980e6401c024901d0bb201947d082211026203443e8daf1ffa029c6a484311fea3f240208635253e09647698009001a45f41548505066e169c26d8489202a143c80c84b5024501ce02480c3203a01947d08221015e3b4c03984091fea47fc023901b06362004409880d104636bc8a2822f1f923ff40258e91012a39440668465047d01ce0578ed3009240742ec80651f420884039891d03ea3fd400091ff20362064896914480e702bc769901d00ca3e8411088051196206480d91ff00e502be80e85d900ca3e841108039161e2004404880510aa1f7c4658cc6809340742ec80651f4208840768ed300922c3c40488050fbe232c13f900712ae02ba13fd01d00ca3e8411080ed1da62c3c40087c904f23f246a486571ffa109c66a40ed80ca3e8413c8fc901da401c135870281db4074076901b0cfe01947d085ed04fe17641108d7d1af20e8431982171fea0c6c400880510061fc446587cb0c9e183439b879f0dd222cc91b86a509422c7c79e431ba03a17640328fa1044207ca10bc5d90f622472076c0651f4209e47e48277203a17648ff8ff5123a201446582171d2203f41358703200e4e142048675053e03b210bc0651f4207c680e804d088d03b623c935d04d64652039c72d1fe901960f8901b00ca19fc80e4065a03a07c480d80651ffa08d427a8f3c80cb0c6c03981f1203608d42e9860300ca03b4803863307ba136c10b8e91196603a43df880110063b4c206887d0f9648dc80c84a10c1e13242d38f3d2746405210bc31b042e403c773843900ca180c1ee81eb01ce090c893933d06d61e3424780491ca23b4a247c31b01da401c31981f1203608d46f2421781da401c0f8901b046a2c8c20188c7042e2332076c06500e6037c0f580a7201e03b40788ed31d22011c04b82c1125a0334232c95524ee123c991431b83e2406c11a85d31fea01045168809100a200c42888cb0f964e146a990071ffa19dc1d98721154e107c769900f203210c48be82458a1e286a039c1f1203608d42e980731d22407433f831b1fea28b440187cb1aa63ff412280e6863701cc7488059008a021412182d4848b01cc748824303e2406c80e867f00b208d42e9860307ba449c9d3933c842f21544058ee703ee109c003407383e2406c65988090faa08d403941f1848a3b4c01c82171d2208cc18d880903e10c6e1228ed3042e3a4407482330faa0c6c2858ffc863721e41228ed3042e3a440748ee7084e0c6c807901d00921a04232431b86363fd41228ed3042e3a44053900709e6407218dc2451da6085c74880e90466177c51688090faa1f7c428831b104a403c2858ffd0a7b01940df450b809e440a18dced3200e2aa40574217842e) (ReplayFast.packedGroup 6 0x2943dc806927d105de8678ae50f8205dc1ab837506ce0c0c4ea8a4d16ae153c497873b0fee23c41b48b1103660d445ba430382ee084c1ba830282ef0dac867829506ba2b944ea8177039608e452641778f82009413a80a502ee2d5c3f98a01149905de32287c122c205dc57a8b1906a6017430f8a090be90dae10982390605084e86787c1052a009414d83690c8a0cbc589814915ce1d3c0bb836706a60ec45ad846903c624a449d8212865f0ddc1974369852a0d748674303a19e1f041a88991039a0c0a1a8c1e327c9084e19483890e9e05dc57a836713ee084c1a893b90ca90c0e867829506060d765b784568607433c3e081e30b32149c35f8a01052a2c44181829b06d62c1c58986c102920d74573830b15ea2b7a181cb110f56433c3e081e30b32149c35f85ef14020a544d889e91322279c4fa86c10afe197c194835d14f60c0c57a927b1392473c131435d86be1eac94e843b10821de4471805d0c0e1c6a19bc54316e1052614a90cf15ca0d6c39d8b1103a20a6c0128329066e2b7c376830b284e210c0a487f7056224bc51a837505a10cde19481e30ea60e2c0a08337146a198412982710a5e25b219bc38b0c8a458c1d28aab00b90cc634694310c321722193c0670f6a288a17dc66506750bce1c1879f0dda1df2156c33b0d190a5e019803d1cf109065bd845f16f906fe25089708257010c194808481d70b541b4931a8093001c7b98f9b0bae03ac0248f99037e3b2421183b30256214a0dfc0491f323e6c0038f731a5a08d433b8aa70e5a0c5c7c5840904823e0a024c049037e3a0a120c4a101f2286a0dfcf9b000e3dcc69687c704663e2c390872d0a2a3b2420484a114360c5c7c180f9a65e143c2df83c9093a49741df40eb800e01047b9408d884e11da017c4312649001e01780491d0647fc764808d000e3e2c07588e71d01001e03b808d005e0124741800708f2137c0ac82f31e46239c1d5408d805e012474185e3000e087c112850d1e4500be696802f1d06023476480f9000e03f423c8475020a3de488885af246e3e6c022847d037e076426e8f9109923e540f4849313c907665ed8bb10c962f7a0dfcae109924b82082c0fd004a011402d80cd0872050c0f18af881f33e2c7cd80f91f06100c7cc867d000e2eda07ccf99011a3b247cd802f1d06444493b85af22da19f40038bb708323e542af80f180ee24b2057c8bb0f9243ca04dc67d0852100c591843d119102360468f8b1f32001c7cd841d1065023601c8f990ba63e6c0468b0f10022024402880310aa1f7c46587cb07fe3de47cd8f990ba602ba046c07701190196208808b161e01941f6408d805e3a0c7cc821f044e271479140658c6610441ae853b01f100be0178ec9011a03c47c580df1f323e6c33f8047048201a4003923708ea11e401984f7066e3de40538437158a3e0c0ec8065081a433c7ca9269093102367cc8f9b0cfe01dc00389f0805f3e647cd808d1ef200bc20e841108863e2a017c08d1ef219fc2e680e9005e02940348007138e3e0c053810513f1001e0038e8301363b247cd81bf1ee608cc39041bf81363b240038e8311ce03a40df8f79048b013c4a041bf9f36026c76480071d0613cc7c18675046603a449a880510420ab413b82af071e007c0538f8b083a2b9204dc09b037e3e0a04dc09b1ee6011c0038e830466239c01981f510061f2c40288cb1f36007c0128675226a100c2068f8b1f2a47fc7cc92d709ee0fa46d58f79004217a49b680cd077a13242c49119167d06fe04d8f73000e3a0c33a91ff1f321a3427b80a71ef1026e7cd80071d061f1c7c5867511ce08cc01981f5100a232c9c28f8315da025c1d68801101a1f2400f8d2d0e5a145420f8f9505f6026c7cc868703820914791804d052e3de40df84e900be2e3c99c42978be2335473e8296848b19d44738f9b000e3a0c119803303ea201446593851f061f1c7c5872d083e3e5457683ad0a2a026c7cc88090faa007c01081bf0c8e3de204dc4a10c0e1a2c3da87c1048a15aa003c32700923e6400380591e46016c7bc804b0cea3e6c11385d3095622ec46288bf0f92202c46588bd260e44d432884271d924d4c7c140078662001c7bc8455008a021410f80491f32174c33a83d11d92026c70143d1800e3de422a8f9b246e0f4431a86331e5a3e0c728826b05be33fa1e8c0071ef211540248045010a3e6c10f83271f32174c33a93110fa62322198c0490d19001e073833100923e641938a2107a23dcc7cd868d0d6a0174053833b1f06109c40c88c7119a2154405800703ed0f463968331809208d47cc4327803e0c9c7b9845508c23de410f8b8b08ca0cc2193c0491f32174c00f867525fa3e6c2478ec9064e10442128f8b1f063e5405386ad1ef23e4426e83d10eba087c04d8b0e87a301247cc85eb0ba6012c02c83d11e461f2411388bb0955123e97e85af1f3601141de801f1a5a123c02a805726722e3c2498f94891f4bf42d785ad1f3601141de80491f32174c00f86750eba087c247932d1ef217ac2498f9509923e4426e8d53117623143e4880b07a200040fb4493804a34b420684191f063e2c04b8c7b1e0e45b421a895f031a0b7a247cf9b09123e5426a840d091645b47c1448989924b62230c0491f32174c00f83ad08aa3de42328ec9008611845c5446588463e6a230c0410092)) (q (ReplayFast.packedGroup 6 0x1ae01e8061082210347868409211a100c85c87590eaa22bc40487ed0b4204bc006800b0222044c096817b066e3ac445788090faa2004409906b007a38ec71f826b1fbe12b417f827b068208cc41a806b01de06a219bc8af100e20ac71e80fd25fa39449dc93390b5a1d747ef80930122087c2568b0104ee41549e581238e2e048a198c1130d3a3b02197c7c910fa0f341f18480864f15a42b0889883df03f42648ae103de041424484788267129c2dd406180c23bf421290ad0bfa04cc02292771efe31dc26490b3233a429a099c0611dfa17f421290ad1d4a3dfc0b190b3097e31f4005813280c3018483d8f7f097a225a18fc25b00ee323c36b8c9b0a2200a40d7859108f20cec33284e3089100a60a1852f0051096e2c787670ae904ee548941e80c33dfc91b806102f604ec97290b28277128417288ae80c301848519237094204ec75280fd2772394497e80871fb2179408186352166087c457919d14da20044048807214e044c40987ed11721324802825b025a42b419a854f26361b1418e8717208104ee2ec9237094204ec151c0df0466507c0058a6c82774b9485985d9246e128402380c1010e0254457919d1fb220044048805214e18d440987ed1196132412c812d215a09dc2a781850c9e419433a837706de04ea030c81508960184151923685e7221427842e3899248da15cc809007a35a2151c403102a10648568d3f21661324853919d1efd0186030841d15b901860308f04852b01dc3f440c98db20322032c5d900c909962eb938484c717446a94213882a0b8a106c0150b1107961c780c482931edc0a4419d80ee1d7206ac0d5151905de0ea80770dfd05ae18f8250805300a43a44161846e14aa062c077018905263a193f881930cac1bb819c818b433c14a835d219e05ac3da8781018a0524a1b8b11052a032414d89f502ee07944c881610626151c3d582b924562724158873b259220b441e88eb253a1c5c3af4161818a032414d81e51322433c0b587b513ea1e040a49437162229ec27d822b13d246ac23d848b02c227b20f2c16b018a032414d8781029250dc588802506ea50b40be826f017e13ec11589e90a124ad42c4823f23e505de867816b0f6a0314064829b13ea0a54012835706be0d6c0be8275132205dc4e440c9a19e05ac3da8295018a00944d88b1301920d5c151835f02fa09d45738a3502ef02fc48682bf00560ca403d83d88193433c0b587b5162626c43c08295018a0524a1b8b11004a032451a8375285a05f405f8ae50b0a116c61e8b2a819305ac3bf8781052a0324573836702ee2b7c18993a482ef03140a4943701922b9c1b3829504ca433c0b587b51626151c5888025061613ec8348b072816112c2468330819303140a4943713622c443d5815f01922c0a0b5c295018a0524a1b8b110f56433c322802502ee0a6c0b58a350d160794589830315ce057c1ac80c915c9079614a90cf0c8a1a2c30f80c502ee0a6c0b58a3512721a3c2258149286e2c4433a802506be151c92290690cba0c2c5738adf06ce0994106416b818a0dd40bb829b219e0a5432280250d160794573816b042507960628149286e05dc14d90cf064e2c4c14a8ae50c8a1a3ca1680bf06ea05f4225802505462cac1838a8882ef05dc1ba8295004a0ca41ec81d701020d320bbc1771392433c14a86450d1e112c0628149286e07544c881e513ea08062a3924508a222a412987f5134e09c20f2c329285e0ddc1378e5102b105de86782950c8a1a3c225802506ce05dc4c881e506062e920f2c0c5029250dc4fa82010a8e41a418383a914f505de1b390cf052a1914012816b04261a2a0a4c0c516221eac86782950c8a0dfc3e08ae50d1e112c23481e5029226c44f389910afe197c2b389f502ee27b492b87390a6e21b49dd82f30efa272413189c28293079486782950c8a1f040628025053628d42b38b1302920dd4573816b00ba084e30f861907ad079686782950c8a1f04347846908962b94062802503ca0cbc14d821301562c145858b130a720f8c02e830315ce432444a9220865f433c14a86450f821a3c225846903ca2b9401289b113ea279c02e830313920cbc19c89ec865f433c14a86450f821a3c225846903ca0cbc4fa43038c3e0e241b685c515fe09941f541e595ca03140bb81e51362279c43589ec83cb153c1af829b160a234c58541b380d20f62062d0cf052a0da432289d503662d4c34787c116f60c0c0f280c486072dec19b8b80818b2754867829506d219140d9868f0f822dec0e98b1116a62e043cf858d11521fd41818b71149a27545bd81d317022bcc06280250156062c2a28b5700d20d9c1328331234a2112181d0cf052a0da432281b30d1e1f045bd8b1116a62e043cf8af313aa0314012942d014a1ee4034832907b106ce14a83691622433c3228af3004a112c0d98b810f6a0ddc39f868b15fe187c30c852710d2172457286e304ca2dd45ab84fb16f611a41978b7327762de20d9c44b06d22c445798385052a433c3cf81b316f605dc2348ae516f22dcc2bd87390a6e197c92b93bb10da2d5c179877d1672098e3758313276a098a0d9c36916221e7c225829515e62754062802503660dd4194816907b22b342938069014a1ee20d9ca4d1296433c33a89d50896491432e8b5706ce151c1b48b110f3e0a5457980c504ea) (q (ReplayFast.packedGroup 6 0x176499a8886809b0f4c2d388fc80530184204841100523bb40268ec500c6058c7894063915e12fc15c88091e121fb43ea84c924ee399c5488062805300a401680610812017c7b7808d212a010c09490610bb207e440288cb0c6641e43ac8807117220243f684bf025a168409888fb0d8a05fc34c86970e223a6c6de8db90bb22f1c33c813b01c622d2094c029005a1764030840900be3dbc0fc88090fda023484a80431d3636f46dc840d06ae09ac5e38fd5095a09ec25f88ff025a1684088813b039609fa046c0610812017c0148043178e018431984090bb2013402f8403210600a40088015005a3dbc0218e9b03f2067440487ed011a0184204804d00be00a4021840321060054016801102c23dbc74d85d903f220243f68633033a0534094817b03d615d43a9842f0cea11e20f5cf6f03f220243f6814d1936164496d419d90121f54400885509a2003408a8113210e3fc426586d705961414288902b07de08dc213833b0b1e191c1ed907082c302ec014414d89424c7a046c1ff210d00a6030840900be100c8418161212a013404685d9029a4e5c7b785d9029a03f41378769191e00f40fc88090fda0b347f88113033a1344014812f0942359c64d9086833b164489c8574829b03f401284d1012a39440bd818f032a3dbc1ce803d005607e40868c00811b0184204805f1ede06742ec80610812017c74d803303f2201446588090faa20040b090950806420c026814d0bb23a6c01981f9100a232c40487ed100221543e48813263e045484384cb03fa02320a6c8550f92204c030840900be3a6c0b090950806420c268804d0bb212842549087011a037c07f80f71a122f1c1df8fb1095e07ac02586ee811b096c26886330182323c0438093012a326c36b808d1faa136c288859104b2273c13b814d09ca304c838915f1f6106762ec80610812017c74d803303f205840268195032e3dbc84a8e9b10121fb40ce817b046612a460890870d560c6a0cec17b02590586030840900be100c0268f6f02c23a6c25f819d02f60b948c5419d80c21024026805f08063dbc0b084bf1d36176445788090fda06740fec0df178e04ea0cec0610812017c7b7804d0806420c0b084bf1ede3a6c0fe88af1002204c0608087012a3f5417f8335095a02440498805119620243f688550d7613442ec863309ae168447f812d152204440898ff10f5a4c6c0ce82230376072411883ef0a0a15c41bb826e8463109c9698477106a19d4964864e84473a6c7b782ef07ca40aa0cec4d7191e164448d819d139d07f645788011026030404380951faa0bfc19a8805119620243f6885509a217640468591139e0ae447f908702263fc424d931b033b139493d408d8c6615d42b687530a0a193c1f78675011905867b784bf210603f47b781610d361a748438ff1033a39449dc8fd5010e22bc4008807102620ac17f833526360b6c18a902b04621c5c188419d824a420c07e802509a2063c0ca8197073a476c0154161807a05840cb8c6320c1058601e8e511faa12b476a8a1104ee17a44ed8fb116861c5c815405f80c2100c0268d3f00be42f491b84c91f0e467485b4133807a17749848b631011017e02685d900be34fc91b8007099242fc254811502664c2469f872a826734fc729804724ee03f425084c9000e42fc08a813320ba05440a789cf031e0fdc10f930882674c2410f8223138a3f1202fc04d00be04cc93b92fd099216c48ce80fd097e38a445788011012201c40987ed105603bc096800d021a044c0bd90131ca24ee47ee80930122040c17f8b01043e0cd48278123058d04ce02f804d233a176409982e31d5904ce25f88af10121fb4548823326d1018e11986cc80bf17640268d210266444491b85b1094213247c681611cfe017c26d911923121a6c400880710fa22e4981848511f63cec0868f5f06ce0b1a02fd1110b5a348402383dd0036017c0318b8f00ee03020b0d1110b5a48dc0f7932c8267176402680610c660e847ba81331cfe49dc07e84a109923e3434d84dd02c2200440387f1117217c479089c504864c5c7a641618d3617640b08f5f240a295c47d416181fa24dc6c88102826717640268f75008e0184027819d0266128426481611f19067601985d90c66008c119894103ea43bc403880502f6065c41c88cb1ebe41e43ac82a706c904ce026911f0bb234fc0ce817b032e3d7c8c58759100e22e441c813306c63e3419a91bf24f61e8a0cec04d219a16b488f85d91eea011c69f80610c66067426d927b0466013c01981f521de2004043801b012a204c3e48f2b04b2457c13b821d1e41067602785d900c246fc7c68a3102c31a6c26e832f10024622035c23303e901360308409081a42342088f0d008e3e4c03592770786179486184bf009901ae030840d08223c34204908d00d64b94861406b89421aec26a8061081a3e4c03586bb007a102484684111e1a011c20190b91c7a176419890170d6e013407e816103ea202440387ed117204b4362817b0e2e2e140a78151139d058607e821f033a271402b8055267207f40eb834a81df00f48cd404d80c2103401e806b0bb20cc480b8eb101de002c026804f26123f0484e821f05da0582077c061081a10447868eb100d61024846804704661764151803d0c6607d4a0f88090fda04b40bd80c1012a3f7c217829f0959) (ReplayFast.packedGroup 6 0x7f408440b383fa02ca19ac1fd09dd05ae0fe816a866307f45c7432f83fa23e2190c1fd18c904760fe811c863707f438f418d83fa063218cc1fd17050c460fe8bfc861307f4296430383fa302a17fc1fd07b50bee0fe8b8885df07f435742ed83fa2e6a172c1fd0b0102b60fe80ac85bf07f429942c583fa25f215ac1fd08fd0ab60fe8404852707f4441428b83fa0f82142c1fd079d09960fe83be84c707f41ce41c183fa07020ddc1fd0375073e04a81ed1725062e2a381cf248a45e40c5402383fa2f22009c013004608da116c95f0545085e00982628427174c535421184ba09ba02ec21706520172085c6e10b9101760ac8217010201ec11692ed0cea01dc108879b0f260a14102824723f21a34132805d0f6a112c8da80db04a60a2c4af825d0546084c14982ad0616042a156cb59149e2e1c2288b8c85272cdc5238b4d08a22d42109c9fb04263082085c2110f36085c040822d050a091c8fc828b021606ac43d410b83fa08443cd821700f602041168793050a091c13280db25da47e402e87b50d1a112c8da828b12be0a8c12e829304a61e7496b81bb03920e4c41e882d055a41a4085853f24721b0a156cb6b14e6490461142a383fa075c54a429383fa085c1ab831904ea2e3c0b4428ba1ba0842142c211057608b2132c05d0559098e0118b0c84b7078c4b6423796ba20720a2d355040a1e441258291028a0c220fbc3d906ea07da116c0770cf6279210bc21700ee19ec38742179346007c10b4229828244ba113c547089d085e2378ab8842729d45b68c2712fe491a108c67b0189082e0fe887101ea03ec14241f7810204c20e3c01f0f6a071c39f8377174a50bc0be830300ce323c9dc82d104960be416341c783fa1ed44ec868a838b07f402292fd24ee040c20285af0bca0fec892851a83870114061413180ee00941f84073811a1ca410f89990c920c940228072813712ec25e8048811b08d49e4809b1332010c324821f0119026e04d83ad046a25dc110938d1f89026e32483250c92266410f8073008623ca046c32500e701dc16981c280cb084c8528407217500be0328f5f005e3d4c8ff827480cb00bc7a980771ec2181c0398e71174e026c7ae81311eb2071475e8b0f00ca20047ab87c9014e02340e38f54838b04c47ac809b1eba01cc73880330c0e2e9c7b085d9005e3d4c0fb8801100a1f24465911125ca16bc0248757220e3d5c0538f0714323d52098c0731ce232cc3038073174e3d84738809b1eba106433e88030f9635dc2d287be8137181c0398ba71ec204c47ac809b1d7a0f049288b0e813704c47ac860700e62e9c7b0867d013504c67b0867f0c0e01cc5d38f61011a3d5c31981311d7a10442ca41318c0e01cc5d3809b9ce200bc7a98d3f00921c4c30990cb118902360398e71005e3d4c053823680e7181c0178f531ec24bf493b85af0bca01240398f550e2602342648f5b028e13745dc81db17610236024802f1ea601dc7b08f5d0eae0234212840d1d7a3d5c63d82df22d901ce03986071ec204c433f809a826307f40178f53014e3d5c97e85ad265a49dc7b08411081a3af40f78f5c813707f40178f5300e64bf42f2804924ee01dc2d6932d0e26181c55a8587043e3d842ec820b1d7a07bc7ae87731c3101ce7b08f590cfa00bc7a9804500ee01cc02d8ab5019a087c87483bd09b6179425080490e26184c559850080e73d647b0867d005e3d4c02285d91eaa17ac0398d8f0c16087c11387131e32012402c85e518ee296c1e18f5d1e06133420c858b1eb6137460740738bd60e7c7b0867d0bb200bc7a988bb117e232c0398f27226207147bb809b08323af47ab8f5d1a7e018c4e9804880e722ec3e482350bd63d84076809b054643ca017c0731ebe3d840178f59046a2a9a017c0731ebe085c1498e711ec219fc11a8b45145a3d544028603005e232c1328f5680e70a4c7388217048e04c403980e71ea904c61498e71042e091c02c8f61114a3af4044c42312a101ce1e282931ce2085c34482771ec23d64955841500e63af40448947026101ce10b82931ce2091c2fc87c30d1201640218229045a280c934807313660b14108422d852639c47ac8f61042e091c20a87c300ee477c19083970e1d08a62f0828a842f3c647b082291ebe19fc2f6822d1eaa247410b880110063d5c409880d0f96207c6398f271a923d62116cf610cfe08b4029825b04c609e445d88bf1e4e1f2446588bd04ca0a8e21382a284533c641498e71045209240738f550be2014c7b085d70082088420b82a90e5a109c13c840902610a8e32b8f5684533c641498e711e7e08a448e8801101a0a8c1ca80c485473c6413b92911b5e4d1c7aa429f8a0e2002149c23303fa3d8439686630a2a1c8420f8409082a3d6c2508ebd1eba3d5c07c8f5885170eb44d59332850b285c03f427f80ee116212dd39d04c509668da80c4846f13dc7aa4231846614520a9c07b02a5088e103828a84370bec23c41ff841a1bba0fec38d070e03120f5c07b010200aa0efc7630ece0ad20cec64508c5064e2188f0683231c248f240b9832a025c287932f01f20f242df80b882ff17040c84161822a121a0a6c2850542064c834413b96ea0a4c55e409b8b9a026a098cf570cae3c9a094c5b915f6086a071c045085902365dd81df1771018e35684c90786004c00a899e80c3))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec48a41d98072242403084a1246d0186003806112023a64443880b115e01ba030c061007224240ec82e312290766003837100dd01860038907121608940308915083e08f4045c89f109e0eba030c90b044a241c00380391212011c03783bd0eae15ec88885ad0b5e178c487808b081a0bcc481890122da122c1a980610fc64cb4488408b8eae08f445088db15810186389857d0af208ec27e888f1116230446b90f08073018400389070072242c25b828e8073018400389070072245425d81d8807300e4480806306c6240a01cc4a70071018614f8061000e022c0ecc03b0baa108c54983b680c307640308369053e022c00382f706d63474147c28f19da228a1b5c00701160a7c1b4806103b20bdc1b6836b115e20043e480a71bb615fc2be83531c7e4c648948c9686d70a7c045836b000d0dbe40588ae86db37ec686836b851e012e02588ae85ef15f42bc8063099234348d488af1c0220244488d5e83b30da414f800703b237dc74c8887101622bc68641d980c20a7c04580070afa15e4053836d06de0bdc0ec8ae1181e13542be85790abe15741b541d9814e06d40ec42f78afa46a493b84331c560bdc64841b5a55e1e040da41d98292022c052837d0afa11a40ec436f8afe15ec2be857906de10ac6258c3108d211ac6268a0d0c9602ac62780bd15050dbe0538ae086db217c42d880b0f9a3a644578d1686d73154542864b0156314400f8a0e80c3001c045829f06d2369c02e80391b6210946da80a508e609c201cc03900c23a621b4c36301150d962bd857d0af2303c2458c1686c715fc1b1429f800e4a940458007053e30ca1b1cca319da219a14fc4a1097612fc2bf8d012352018c93b93011a1a306414f8cb2869315fc2be895a863310442118da685ef4c2c6eb4225896e001a045c2f71b86001c18c808b1bce0d2465083531c9e178c11243538afa15e4389884b14a50d2618c808b1bce06962bf857d0af2013c0d283cc8633001c25f8d2881170bdc6e180a71c0e001c0458ca1044a178c7278e031002215443e91531d32103c718927709923912112c2f725fa370a045c2f71b86022c003857f0af615f42bc82250b96178c7278713047613f4444888f10aa23041f785a50c2108962be8579063238c469484ff111a22741128d371c890c665c88d2885ef00ec156c007097615f42bc8eb9252d0a3e212823c850715fc2bd857d17ee2fe42458bf484e712ec003408f9aa2023c6d3423399260f32112c57b0af2103c8ab41338b9e08ec09941c5a282294a0dfc809036f22842aa404b9016228a003c0071cb100ce2e6807326e5001e003804b1b9200cc66f8423036e37b41e3819e836f00cc66f804b1b92001c2ec88a70e4218dc112823b1c16352c29e8e54833f15fc2be91288067229c0258dc90066200442a806b1c16001c2ec8233037e37b4218805d22fa107c724850f0cc638da035c40910ed00ce00380330bb201aa025c007006617640258cdf23fe395411d8735114e47fc72a857f0af615f43e4885510fa33746f680a71c1648dc319887707de1284206800d1c92120c2648e368097001c2bf857d009637b402781b7126a001a025c007114e029c2798e0a800f32940038cdf009602246e4404b800e337c45393191caa012c70580a71bda380c40087c914a5012e0038cdf08220172003c04b1b92067c70580071c920616206805c800f012c6e488a701fa49dc00381851b3a4bf42d691ff1caa07bc49b932d020637b410f867f09e9061601e84a10bb215ec2bc81f91002202443e88a122aa38dc2648e490eb606142aa404b8086229c07e8025075a012c705892d00ba107c72480b9009238dc14184b1100221f48aa404b8086229c07e857f0af615f4319840907ce219c431880b10ae28b410f8b8b0a5237b4025805907a617c46a541bf808215fc2be8233009e07d40dbcc870799067e45391ff1caa029c6f680490cfe08d427a4199816e2a220b3c28b05a9053e0eb8077004a476c57e413d807a30040fc412b80ee00943e8825f05ed006e1ba819903ae01dc00d812b04ea010c0c782ac82570ca41a940d9a72e09c2066c7c10d15006e03b8025019a0364008801b151103660cc81d700ee03340128157163a04f402180b7005503360eb8199019a06dc02a812b033503360cc814f1e06075c03b834920fa1c1406685670682059c0b680d90862435c67f92e10b5e16fc37283190dce06fc5d781c504e6067c26141c580ee0094040807b0545067e0c6826e81b306640a78f0303ae16643c18077069241f438280cd08920d74040804301b21364477862d098a0a3c5d740d98332053c78181d700ee0d242cc878308920d740218361033d03360cc81d700ee49dc0228565255a458c06683490f06053c1ae836300f603640e2844886c7075c0cc92770aca011403b80cd004a04ac575435d80ee009421c805b05450bde4af81ba833346940eb837505ee06621a9c15906ea2b340218130819b01dc01281d70aca458c3548b1d0efe1e0c0ac8157008604fc09e887b058224ec6238349019a25121a8c5770dea289a1a6c6450d1d0d2e37086d30fd50c7e3d0922483fb07f418f40f983fa03e20f7c1fd03dd02e60fe80b8868307f4580433983fa1b2a082c1fd02090cde0fe8446822f07f408b422f83fa08ba036c1fd00d90a660fe82988213) (ReplayFast.packedGroup 6 0x15ec0998bcd22c606da099c1810232022c003857d0aae1564287896502662f2a08cc11902da005c69485d70306080c68341838232012c00b8d1d0842022c01c843102da005c1d6857f17ea0a0c26941198096005c044816d002e15ec2bc81191c8a061c2a9889f109e211a0b6c14b002d022e00b816d0116052e25e84b51a39022e025816d0296022c8a9885510920ebc00b408b82da052c00b804b0af615e46fd8d0d036a060c045855282db005c025816d081601720b6c18102da15642ab8039002e012c2bf81b51c0e108c5fa8469142505b600b804b033605b40c08039009615ec6028565036d066e0c0804b002e15ec0cd81b50816006c53841b5802e12f4686419b837e066c0da41bf897a005a0dac04b002e00ec2bf8d0d15b234a20cdc04b0af602ac5d941818af22ed40c0804b0af202ac0cd801f13dd06060c0857914cd066e03b84790071061e0258d29030639120c0cc3b23f6157c2bc8bb5002e0eb402585790816108c7038d290a1e2f545e7416d8816108c703414b802e012c20584211bf502b605682fe8233005c02584230842391201cc04b002e022448340178072012c2bf857b0afa15e400b8bd717b22efc2358bb113d602ac531855b02da07740cd4017802e34040258119030236d40c1814b14b9060608c80171a0200e402581b5036e01dc0c38d01000e29740c08d95059e128a0c3c57b037e02ac532818714c106fe2bd89ed030e27a20dbc57f0af6155c5328bc1176611ac05589ec836b046400b8d010af615f42bc8be1036a128424588751b6106d62bc8007002e34040258a67030229646ca4119802e3404025857b0af2046400d8be1176a157c5e78187895236c428783191b85058621c82fa8233005c6da804b0af604640ee819b02da2ecc0a5c4251b8504662bd8579057a2f8200bc039000e15fc2bd857d0af2179400b81190a4e052c0b08be117862f644b7855102da147c4c2819b07aa26220b0c017238207740cd816d000e17942bd857d17ae0eec3d489b522c5052e00b85272382001c2bd857d014e052c0ee819b02da2f5c3d484ec8297029c00b85272382001c2f2857b0afa15e41dd8be108a62f6208cc00702c60462099c22f03b6322208ccd1d000e1ea40a54017802e012a017c2cb19e9005e00385e525fa058c1dd90e90f52128400b813302c231c468e8d17030e00bc08c82cd19dd04662bf857b0232095c1dc88811a0e21940538d0d081e454a0b0c18302972e447124133800e058c2f2857f0af615f42bc8a5f14ce298c53281b507aa029c28e40398096001c2bd8579122a01bc09980391216060c533814b14c904ce0038163187502e6212805c8097012c65540618d46046450a404b80c2213c447804b199a02e465b857d0af21c8a030c0b9196e01842508254820b17448b89154817301842508007099a1794664811522aa221c3f792fd18da00c4097406180963334484857f0972018465b80b919a6013465d8baf177a101c2188cc08173018465b803f0096333425c857f0af2041403b80b9179e2ef44f4859b03d22f441538b74820b012c66684b90afa15e45e78b69179502e648485211982076466c40619a66001a025c0070096058c65b404b897a012a026c1c525fd012e01c8cb7008315f42bc84ff111e213c12a403982c6001e00380390082012c655804d235249dc6698c6d1966202444884bf0ca5013601c804b19b2010403080070942013466484c9199a08cc66080a719760d4c0d28cd3263231b2026c039009632ac003857b05e5012e020804722ba010402383bd0082012c264804d0172001c44986528173001c020804b099201341a987130172010402584c900c2001c0538105192e322c1198ca0820b010403091110b5a47fc023857b0af2030c89e932d0b0e04142458c5c81730184003857b0af232146ed8de701fa1d5c1198dcd125a1b140bd81b711b50136030804123fe001c2bd85791c9e348c71f8757046638040538de1034a327407e892d02f606fc457404b808247fc003857b009601346918e2b00620582026c0070ca6222443e8e990266345a025c4d500c201048ff8007009638ac648835325fa375c2d681ef2659012e02091ff000e3a6443f888b0ca6348c08a80ee8083001c05c8041183e09cc020d333000e010440088af1a0101060038d0100820dbc46e4041800e1f240308dc3017236d41198da70eae01042bf857b0af234040258da1086213646168c2b029230ba025c57f0afa013c026404180ee02e401c80070af615e40208cb71b8636d46408757044a08cc6d3892d02f615540258d008467103444d4225808202e4112404180820ab2112cc1f000d02e600380b91a0212fc2be8579115e202444884fe811f025c04a808e832731c46948d0d033e10240014035806a00fc63840b9800e02e41128ca10326102402e4193800e176c25d820301720894642823d00c215fc2bc8c8b0862064c8be85b70c7a0f7c26f8c2c844b12ec11242038afe15f42bc84ff1112223c3e4884f046507c607e892d066e006c21a833a817307c400384bb1a5202e4686806b10c230d205cc0070976018411e80fd004a010c04b892d131602e468384d71a2e22ac10141f1800e12ec2be85791d7207c211ec039000e32dc1b88caa844b15f42bc8eb916290766035886111bd0186003806103b2)) (q (ReplayFast.packedGroup 6 0x9d405f8131002e00ec3b187670ad21584033837b00ee00941b9827502fa02fc0c78021001200642d685b90b3a0a740d18b2d12be0b2c3808126803300ec1bd8275031e02fc137817d002e01dc012895f06620064130803f0fa100661bd8373001201dc0338ba5053900261bd826f002e00ec3b1856900ce01dc1b98567005e002400c80510ac6117200cc31b00310026017837b02fa01dc0128275017e00ec0c7819500ce00841278263005609bc2db800904d100be0338021049e00ec1bd8275017e09bc00b87630ece15a42b08077004a098401785ad0b7219bc18882cb092e00d2017c03b00ee008400b837b04de09840be802504ea02fc0c7819504c600ac01781bd007f032c085402f804a098c0158291115a09944c3402180760dec13a8195031e02fc137817d002e1d8c3b3806700ee077c010803f050e0d2c017403f84322d0c084816b00a100ee033837b056e158c00b807706e6159c36986d90dc21b8c5cb803b1256117201dc37b04ea02fc00b91cd172e09bc37086d300ce0adc2b18077004a0dcc0b482a3053a09840b84017874a005a01ac7eb151608da017c28705d9005e67380bf002e0de4033809e802f0de416b916b064e06542b4818f002e01dc1b985671f2e11c405e8067016e09bc0ae9395005e00ec5cf87450672493c3a6803480770de400b916b00ee159c2b4826f00ce02dc012895f06621d3403988b0806b01cc51b802504ee098494885c908ee17a4302871501ce3c7c364829714ed00be2df8845058604ac6ef401786f20c5416c4009857e4f52003c53f17da299c2a68bce800b178415a85c88007001400184bd0081000e0018017000e00249728da08013001400b802f122a0024640804301fa2e2c01a88671016087c9744035922a005c07e80250086023c4af93b900360d7419d403195124ee2004c02f001236f42fb80070bc201a40ac8727065218aa004c23b196600bc0028031122a15fc2bd8801101221543ea85c300e234e400481371b4e0fbc3198dc2800b005c003800525ca3402002c0050006005c003806f1a0e00d407f80f704ca00ec01f84a10296326c36b851309ca0c0a01fc57b0afa15e45ec87ff17c100ee00b80f701fe03f42bf857b0afa03445df8bc112c202ec05a848b050a2ef4289814a806b00d40018d0700de001400b80070afe15ec2bc803b007e2f0c5f0843109162f3c0a5818903f900fe01a8c710076000c683806f000a15fc2bd803f1782122c5de814b0b22163c177403f8006341c03784311a1a34a446c886100d500ee0018d0700de15fc2be8bbf086234345d884091a5100d600b806f0006341c02d8043004a0014003857d0af20104250814b01f207f44fe801b17b2058419d40058af615f42bc8d17094a00d427f80050372222201cc44124d2056a01ac57d0af2129427f857b0afa2224447887d109e12042d183b48017148c3bf878b01aa2aba001c003001600d4691400b8016294c42f880b0ba20a0201ac00b097a177c101400b800600bc6de8a5310be202c680893f21d9000e001802f1b86005c01a8ca10a6a351c0058348806b00bc0018dc3033e002e1c8885e800700bc0058017006a00e46d88901000601746fb841f03e2389201cc03500ee00bc00b80070d5600e448a8003120624b401d92ad09960d9420f890a8077005c03b892d00ce025c0128043078a001c37e871d13a24ad488b4039800e1aac01a8077004a17841e28017007200ec647892d1ca246fc5ca925e807701dc003803b1936047c16981d7056500ee00b803b0122024c17d403b80ee009400b8043000e17841e292b50ede019c37c8c88807300d400b853500ee002c00384a1099600e42eb805d083e012c6a1803f13be0d2201cc007099612840128017008600bc2bd85791a7236d41a4885b10b2227c432808f277205ec17085530aaa10343ad8da71b2a10d44af818c806b00bc01d8039094200d40d28c80806b175c01a804d883e017201ac4a10016001c01a83b510921f240cf8c910996325a025c0071a2e132c68e403b805e245448885d7033e1f244248ae900dd00e6005805d0072102420f85d7009a067c3e488490096002c01d804d802e324464b80f91915012e5748d168077067c3e4884915d2347400b80f9032500e600385e1005e15f42bc8c81009e067c42f885b0fae223c01c8d010d9a087c0c88502807300bc640802f1a72067c42f880b0bb220a2001c57f0afa175c204806b000621541e68849270d002e01c800b094212a401d400b8afa15e4005887f111613fa017c0070bca444400b400b807215fc2bd857d22aa018424184810016169c1e9885b111e005c003857d0af213f46808cef23fe348c38c802e8077005c0038d191a0100e62bf857b0afa129401c84830902001403640398afe15f443f87cd10ae213c1e583cd0b3e324a00bc039015a04140258017007615fc2bd857d094a0134241848100db002c2d189df0799013600b80ad020a00e4252804b007615fc2be887f0f9a215c4278e5d079500e60568105000e00e404581190302164403680171a2e12f402681331c5502b601c808b023206042c8858f0862145c08d80ac820b001c01c808b023206042c8806d0096005c01d8d0702da375c25e81051bc101b628783c900d905b600b8d07097a001c099c5e1030200e408c858f0096) (ReplayFast.packedGroup 6 0x7041a7942f0ea2005491c8540802b20fc4ac400f82be008441a834280170cb40058617001a003c37d8a27065e475c8ac911b0601003e005861d0c2e0034333828d065e27741308bfe80171eec8fc400380064ca400740038072002c00180a70029002e35d800a80071aec001803924ee132497e85cb007a07e44008809100a0ae442a87df11963b6c8288cc72079005697e92770992172c98c803d03f200ec40182b90f9640d463c904e8017000c93b800f09aa01dc97e85b524ee128498c8045002a257c8ea81570676086c0d781e1005e002c224821f038500be10d92fd0b5e49dc02283fb092228140624015a4ee128498c8103043e002c0508270801700e400590571dbe00dc821400b807200f44378809100e200c3f688b90f9604b423387131b261b1433f86bc8007011400791ff222248dc07e85b10b6a0b6400a8921043e093401f82d501fa128401c84d5005e0494160802b012202540058e3509160bec14984a3039211e41868b330cea1e742e08d8b170a415c81f8fd1137a00f407784ad085e3b54087811104f609f43aa86970005002e16a8125005600bc0058e6b24f60e02005c00b16922f7201fd1ff01fa0b6400a8921049a44442da85b1008a07c449b8197005e024416a837706ce045c0f184790ae22d24080400f85b2252474a905f001e41640228185208a49dc97e805d0b5e16d46358f0722da03f404b892d002a0b0421a817512be075c08e928e801f00e4007905d0ba6252474a9277094213248298115261200ee10f80e300e5003e01c91a90992414c82f93191d2a47fc770805d09e6003c82280a7207100e6025803f1e8200e40b1804880733d3c2ec803f1e82013c737803923fe00ec75d40399e9e012c0238f47007e3d047a6804d1d760b8c01c404f9e9e012c0238f47007e3d0498c927700ae3d3426480391d7501367a6804b007e3d040b1804e807f3d3c0268e6f00ba00fc118404d81123aec0238f470096017420481f11e89012e0258ebb1e9602e47a7404b9e96012c7a0804d1e9d012e7a5804b1e8a06147a7404b809630548b6404b808e3d1c8ff8f4d1e964b940248f4f0eae00e428c87310e262fcc8a4814900ee0152023c0471e82012c03091ff1d75012e7a680611d76011c7a0844b1e9e017420c8f4b1a7e012c02440619e9e107402e40479e9e105402e40399e921aec3038f4f007239bc0238f430d76181c398814726c5011e97e85ad24ee4cb40f784d480733d2402480611e8643840538f450c6648dc2508f490d360e8c02385cd10fa1fc42f68f1726da38d426d8485021a00e2030c0610f92164a030c8bb2841015e7a692fd0bca013e027804880ab11e422c8f46809f01742088423083a10947a28f411e8e3d2c03180a71e92051c7a1404b8e62181c3898f470cfa1a345f7403f807e12840258f410846102420f84151d763d147a58f4701f223da025cd33009100fe25086bb007e129c7a484b71e96018c7a28411246e3aea01fc4a11e821f6c26084230812105475d8f4501f23d1a01dc0e909e609147a28f43014e017420e8f46806b02ac02e4031801a1a32017c1ab150d005e389803d0bba494c40385a71172364a00ad33900ae013a006c05d065200c431186450c3e00545a980170fce005c3118015069a1f043228b531662003430f911100621864017803505b20b54135864327a100d63ec808301b1005e3118015069a1f043228b53001a187c8888031002e135c017d0f50ae9005e3118015001a00c430f8619003e00bc04b8016805f0d343e0864516a62cc400f802519c61b542e48a97002f00940ac81f7277100563118645003e00943438017056a071c00a40178c46191400f8025038e1a1c311864502ce0056018800d002a1a1c30f86230c8a186400f80250b9200bc00b86430e8e15c40d0943501520312017c025017e066200bc01f267209ac31f82611ca207041258017043900560f88158801b005413a82710062188c322861f0c32087c00f8025285e50b42ba85710a0a00ec017834d0676109c25083090b92474c318891713c225cc21f8a6d1002201c006811510aa20ac1f78035099603ac09185b2806b135c1669000805f007c01286190c3e00c42b887470aea1e043438a3b0fb2474c36a87ad0d71005613880310c4619143e0942f007e155c01a931921d6133c00a82d5009600bc0594035806200fc2ab84a104ea0d9ca1686230f820d342c885ef04e2195c322861f0c32087c00f891702b200d416684cb13c210fc53681150ce6033c2118ed0806b128401285b302ba1c5c0f9880711721b1c34a85c90c7e098413381c101ba0c840bc8035037500fe13a8367285a50bc01886230f820d342c885ef04e2191430f8619003e00941728573007e1d1c051815906220b14578826104ce037419c82d4806300c401dd31927d100c6194861f0c32007c012803109b200ec2e48159048e028c0a18af102ae075c02a8c8f0701015607088ee807716fc26c801f004a187c05183350d6e316a018d4350076007c01281590086015404a803080ab456497680c48077188c01d8270809f01540c6404b8caa0b7a020c06505d500fe12386230c3e39ec0ac403b8c32178420d88ef0c8a1a1c15a91d2806b139c14c402f85e20be41254003800622d2010c0030351006600188b6802f2a04125400986f6))) (q (q (ReplayFast.packedGroup 6 0x792003cb57054e2d92001c02304990006194800d0cf6031433385630cf60314333800d019a19ec06280010cce00341b3803a8003000433d80c50cce003401280310676036c948820700260dd4128801504590006018800d0cf603141d386670896014c0098001061e05dc001816f0402015a001cb5716ce0c2c59a40018cf6112c1288025043e00e4001893f03d600f4250800700c2256424a817f04a600041384061894215d408340538cf6014a023c06b00ca091c0628061008d01ae0068e4280cb003402ac023049501261108049046a026c3fd404981360d1c02a80228087112c024402f8bc600ba014c05d005209d413882cf14360c5c239840080530194014805d060e09d44df942d285e0d9c13882cf010601dc1948a2b15622b4c55289a5039a057c021406580520174183821f04ea26fca16942f06ce09c416786570106253c03b85ef0aea06c4209814d16e900a64b1805d13c2019410f8235044205cc18a82750fc20b3c0ae8a0b10121fb409781130732264c8d8802880cb01744f0851500c900a601483f280cb10fc3f0839880c729a44c882a71499016603b847524c5015e5198a4c80a30014062404ba6ce4a72021c0ab00b101061049290806f075c01b8ad7010216aa01dc25d248646d419d86908047010401d80230a6a01dc1cd801b00ca4ee2011c01b004500ee02080772632012c123804300ae4a44028803a80af11d4031805c8077010c01d8041009609c412381e3252232a40508099013a01aa021c041009609c412481e300ee00943de86210c3601b402b832f0dea474c021406d8c3609c431d89688097012c316406b88920a4c2224043a5a22a6c590847513661122020c67b00d6010c03b806d0bc20104123824905ea2a84060806581a6433a020c2ab04fe01b42d785cb00d6010c02e931900ee030c14e92ab1e0e3da4020806502f603640eb818f0256043409e406d80d614d4035804300ee01b455080c101a60312036c06b008601dc0368085053a4fec5cc406d80d602541248077039e4ee2035c05d05564c640358247147609c44d480a10c824a44654406b85564c6402e8a3b083601ac03b844512d618b40819289227501ae02e82ab00ee4c6451d896b02060fe4955829480cf01dc01281f680c726a413840418082017202fc329064a0a9202dc01b16f501662a7929d06be49b2029c00b018901360eb8155029e02fc0d6403d821a4c2201bc13f02a500460088222804701dc0114033811a1ca200fc5432321005e325831e800303c4032800100ee00cc00f805d277209240068095002e11b200fc065000201dc01993b90126024410f8341003e40aa019d3b92632024c048834120b6017c02e401f80c61452000c0772772024c048834100ba01dc9dc8091012a0004303806508da005c8eb86db033a031200bc47908ea48ec12c400180ca000407a807901f64b9488885b50dde02d408e832304160b54062826b0e19000600f803d27720244049806f0002100c02e4001802e4ee404a85d30c0e019410f803704863ed401988bb118a203440581f5260a00047948e7d1e3900de00b860700ce00e200bc065043e00dc01192e50946000c01c8031002e1164825403d807a4b94032821f00b6008c82f8017007100f603b801f0ba6019410f8023206e17ac001904901da35cc21480ae803f181c032821f009a016400f93b9012a426c8218fdb04863eec02982791f0200f4109401f8c0e087c02180fd25ca0ef4852909b208642d425086830bd6090c00f4059808600dc1de9111208616b42da932500d6035c01180fd06aa0164028404d8c0e0194026803725ca016c9dc809101260d042518587000640ec53f80310c5d016e88885b500860ef401b805b01fa160c0ff406b80b6010c7288095047e03042c1820c809b0194021806b03da0254060826b01f6013497282d680d701dc03293b9010e0244049806b00da01be1a0800280db087c81d8fd72132090c31a807d1f6d01ae9dc809301220d0433e8065043e40c427a803880cf017411a9047080613d4819406580ee0482031c4bd00710186102824a80972c9c025807700c201dc196804b12d6040c03186dd27f614344d982911951018e03b832d186e27741fe82d305aa0b6416f834504e1012e19682710c3a003402580b100ee0b4c30b832f06a20e02030c7bd08f101669ab86690cda069c97d4057838246b4197872e80ab00b4344404f93e62fbc1538b7e809b01fc07a811c80970164286802d242d012659390d2808f1f0c0ac402f8bf200ba01fc0c7001d00ee2db85af005d007e2e787130c1a3ef400f80df17de2f4415789e303c900de97e85ad265900be315800d0c4900b6333800518b20034005827726322e640a8802f006e25e40168043123e0b2418a83611d3e0fd40ae803b007e3d9478d80530be20884154403f8cea00fc2508a1b0a9212fc4db85b3212e230c83f403f82ba07e44008809101a1fb498f81131f3a3abc7f3403b81364cca01bc00d003e0b4a017c00d0cce0b7400ac04304e9001600287c10d0e002c15d8159263226cc8eb8015008620fc222897b0d850056333800d05b9001600282d5001a002c33385e123ca1382002c005060a0562002c6670516453c006800b003e00941078159263222940a08ed905a6055c0d781e311a2475c22682f9000a) (ReplayFast.packedGroup 5 0x2754062800700c6072c0af8017001e035c8da807516e62ddc063865b0ff22e043d081e6801f19ec15280c5001e082400b8261004a015a00bc67b008e0a92008c67b0c9a0312007c67b054a0ccc33d82a506560152006c67b018a0a9410283a706260152003c0030cf62df2001c025071e0794152801103a20a9c0068007003a00ac5f887a50e76005c0528023000620d4416882f0fca20f447080310032094c5e280c7003a07441bf8025028a2d1c3b0800f008629a40d980f280332f1406381d106fe49f401b87610032010c32c80f321f601a45d4400380460044153838f054a07940128021006a19ac337800324fa25a43b0400398720a24001403781ae49f45a387610de200f201ac1e5071e0044153801700460034003801d00562fc401a89b321f500d639d825304d60cfc15882d0806301045d591b50ec2098413586d105b100861c78011001a001c153802b17e21cec00e81e5006a0d0c12991b5178a031c0f2838f004600440068007054e00740158bf10e7600d41a18253236a4b1c15881d10f4a0e4c421837f004200c45ed82d109460dd45f490d3044e018a01ac02300220a9c1c7800d000e00740af803514d22fa41ba918108f2408201ac011054e0e3c006800702be05945348be306ea08e2011c38f143d005e00882a700562fc43d2838f001a001c00e81d1006e018c011830704e2005c1c94023871e00dc031803500220a9c0158bf1001a001c011873b003a074415281e506fe00e45a3803b001e094c138400f82be1cec920800f106a04e43fb8bdb2582128c5f4403b871e00dc031803500220a9c0158bf1001a001c15281e5004a0394063818b178a2fa4338801304b500e61028bab24fa0bf45e28253026a00fa01bc38f006e0a9201ac035002100c600882a7071e0a940f2813900622d1a015c38f054a03241c7800900c600441528039007500761ad835917e20024534401784a642ba008c38f054a0ca4033805d03ca0e3c152864d13920ca40a2805313e2018c00880a5191e005c4fa837700760b1c36982d8802309c40f2838f04be0094152864d13920ca4030801100560074a1789f480c30ca491e403786520dd401b401d865205141c7802504a60984920882d107a4a7453d801d0666082402bc6d10b0d007630d877b05861c92008c01d00f608dc61c801080a707540e689ef0036264201ec07517b500ee1bb832905a100e61c7804f054e07941528031168e1bb43b081d105360a8415886f306ee0ca4003815f06b2509c420883d05d2209c416813905ce0cf4408825301ae407a018c31d0289008e158835902be4b1c41a87f7125e0172006c3670422)) (q (ReplayFast.packedGroup 4 0x48748eb826b002200bc003c0cd000e003c0068930802300a40024009800a000c06286670002039c1698b9905ba00b40228529002a002c06692d704e2497c4898033050e0d04167812900921f3c09d4005800603140008009221645640de825304ba00140088073225e0852008c0510005001606280030cce00142b1400f800600044f78ac305422dea004c0090006031433380050199003600180011382004400689f51322012c4f5400d85420744563854b157e4d9ca134009818a000c0058001000a00240078007001a244a003cef7000d0046001800115320a844e1400f80060004002868d0896199c2b1800b045226cc0ac91d72452039c129927b0a4a0036150822a80130014346844b0cce158c005867513aa252c5bf8b8116f6002459c822913662934914924716ad002600282db1dee5024003d2d724bd000e0128003000e19ec06282a513aa003459c8009009e1e9c02f864d16ae26cc03380630396057c0078b7b048208045c0837706960b62007c0c50c9a2d5c0f1826d001e0824008801303d60562008c7910cb219c45b9805925aa031c5c081e716ed003e10b81eb0495002633d82a5065619ec001801116ae2754003800f0012006c02d8b810482074c39d805d0c96007c01383570d760b62007c67b000600445ab800d1672) (q (ReplayFast.packedGroup 1 0x158c003400ba6723a7a003c003018a199c004800b001a0004026873d03f6001418a8006801b0dd4062800300160024002866700020c541bb873d03f6) (ReplayFast.packedGroup 0 0x3b8003134600240028003018a199c000800d04ea013418a873d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30694 : (runProg 6 (evenMask 217) (s30694,get4 s30694 0) p30694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h44 h74 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7606,(R u1 Z3 1)⟩,⟨(R Z940 u17 17),Z4881,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1926,(R Z5795 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2635 113),Z6619,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3701,Z7750,(R u76 Z181 76)⟩,⟨Z1141,Z5177,Z1141,Z1141⟩,⟨Z2104,Z5991,Z2104,Z2104⟩,⟨(R u24 Z2875 24),(R (R Z6746 u74 74) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z397,Z3978,Z397,Z397⟩,⟨Z1390,Z5463,Z1390,Z1390⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z6131 u74 74),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 Z3061 127),Z7015,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4634,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5716 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6454,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7150 u74 74) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,Z7636,(R u65 Z27 65)⟩,⟨(R u24 (R u18 Z971 18) 24),Z4903,(R u24 (R u18 Z971 18) 24),(R u24 (R u18 Z971 18) 24)⟩,⟨Z1942,(R Z5812 u102 102),Z1942,Z1942⟩,⟨Z2688,Z6652,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z239 65),Z3747,Z7799,(R u65 Z239 65)⟩,⟨(R u24 Z1199 24),Z5247,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2136,(R Z6023 u118 118),Z2136,Z2136⟩,⟨(R u49 Z2930 49),(R Z6854 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4202,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1430 76),Z5491,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2344,(R Z6158 u74 74),Z2344,Z2344⟩,⟨Z3106,(R Z7065 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4774 u36 36) u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5747,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z6535,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z7331,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3616,Z7664,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u24 Z989 24),Z5101,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2024,Z5840,Z2024,Z2024⟩,⟨(R u113 Z2745 113),Z6692,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3797,(R Z7849 u118 118),(R Z295 u102 102)⟩,⟨(R u90 Z1268 90),(R (R Z5272 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2153,Z6071,Z2153,Z2153⟩,⟨Z2977,(R Z6892 u74 74),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4363,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,(R (R Z5610 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2361,Z6272,Z2361,Z2361⟩,⟨(R u127 Z3152 127),(R Z7108 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4826,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1762 u100 100),(R (R Z5763 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2535 113),(R Z6562 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z7392,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,Z7694,(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R (R Z5150 u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2051 u36 36),Z5879,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z2834 127),Z6722,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z3856,Z354,Z354⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨(R u44 Z2199 44),Z6100,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u90 Z3009 90),Z6981,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4558 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5663 u36 36) u100 100) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2384,Z6410,Z2384,Z2384⟩,⟨Z3201,(R (R Z7126 u74 74) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4857,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,(R (R Z5779 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2569 113),Z6591,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,Z7568,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7612,(R u1 Z8 1)⟩,⟨Z950,Z4886,Z950,Z950⟩,⟨Z1930,(R Z5799 u102 102),Z1930,Z1930⟩,⟨Z2665,(R Z6624 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z200 1),Z3725,(R Z7757 u118 118),(R u1 Z200 1)⟩,⟨Z1168,Z5183,Z1168,Z1168⟩,⟨Z2109,Z5998,Z2109,Z2109⟩,⟨(R Z2906 u118 118),Z6808,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z404 u88 88),Z4002,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1399,(R (R Z5467 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2318,(R Z6136 u74 74),Z2318,Z2318⟩,⟨Z3071,Z7024,Z3071,Z3071⟩⟩,⟨⟨Z694,Z4680,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5722 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,Z6472,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R (R Z7156 u74 74) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z7648,(R u65 Z31 65)⟩,⟨(R u24 Z975 24),(R (R Z5063 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1978,Z5817,Z1978,Z1978⟩,⟨(R Z2696 u100 100),Z6662,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z256,Z3759,(R Z7806 u118 118),Z256⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5256,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u44 Z2140 44),(R Z6030 u74 74),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2943 113),Z6862,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4216 u36 36) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5503,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2349,(R (R Z6163 u74 74) u118 118),Z2349,Z2349⟩,⟨Z3115,(R Z7075 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z741 15),Z4782,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5751,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),Z6540,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z7340,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3632,(R Z7671 u118 118),(R (R Z87 u74 74) u82 82)⟩,⟨Z1016,Z5125,Z1016,Z1016⟩,⟨Z2029,Z5849,Z2029,Z2029⟩,⟨Z2761,Z6699,Z2761,Z2761⟩⟩,⟨⟨(R u15 Z320 15),Z3811,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1315 90),(R (R Z5276 u36 36) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2167,Z6079,Z2167,Z2167⟩,⟨(R Z2990 u26 26),(R Z6900 u74 74),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4514 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R (R Z5615 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2365,Z6290,Z2365,Z2365⟩,⟨(R u127 Z3163 127),(R Z7112 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,(R (R Z4839 u36 36) u100 100),Z758,Z758⟩,⟨Z1785,(R (R Z5767 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u113 Z2540 113),Z6567,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z7422,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7716 u118 118),Z141⟩,⟨Z1075,(R (R Z5154 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2064,Z5939,Z2064,Z2064⟩,⟨(R u127 Z2846 127),(R Z6729 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3868,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1364,Z5447,Z1364,Z1364⟩,⟨Z2235,(R Z6112 u74 74),Z2235,Z2235⟩,⟨(R u63 Z3019 63),Z6995,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4566 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),(R (R Z5671 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2393,Z6416,Z2393,Z2393⟩,⟨Z3222,(R Z7130 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4861 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1893,(R (R Z5783 u36 36) u100 100),Z1893,Z1893⟩,⟨Z2594,(R Z6596 u118 118),Z2594,Z2594⟩,⟨Z3412,Z7589,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7619,(R u65 Z19 65)⟩,⟨Z961,Z4891,Z961,Z961⟩,⟨Z1934,(R Z5804 u102 102),Z1934,Z1934⟩,⟨(R Z2671 u36 36),Z6632,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3730,Z7765,(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),(R Z5213 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,Z6007,Z2116,Z2116⟩,⟨(R Z2910 u88 88),Z6817,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z4034,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5471 u36 36) u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2327,(R Z6143 u74 74),Z2327,Z2327⟩,⟨(R u44 Z3083 44),(R Z7034 u118 118),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z707,(R (R Z4758 u36 36) u100 100),Z707,Z707⟩,⟨(R u24 Z1617 24),Z5728,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2495,Z6491,Z2495,Z2495⟩,⟨(R u127 Z3257 127),(R Z7162 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7652,(R u1 Z37 1)⟩,⟨(R u24 (R u18 Z981 18) 24),Z5072,(R u24 (R u18 Z981 18) 24),(R u24 (R u18 Z981 18) 24)⟩,⟨Z2004,Z5823,Z2004,Z2004⟩,⟨Z2700,(R Z6667 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R Z272 u22 22),Z3764,(R Z7815 u118 118),(R Z272 u22 22)⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z6878,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4244,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u76 Z1439 76),Z5507,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2353,(R Z6168 u74 74),Z2353,Z2353⟩,⟨(R Z3121 u108 108),(R Z7098 u74 74),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4803 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1734 u36 36),(R (R (R Z5755 u36 36) u100 100) u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2527 113),Z6547,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),Z7359,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R Z7676 u118 118),(R u1 Z102 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5141,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2034,Z5857,Z2034,Z2034⟩,⟨(R Z2776 u22 22),(R Z6704 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3830,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R (R Z1335 u74 74) u82 82) 90),Z5295,(R u90 (R (R Z1335 u74 74) u82 82) 90),(R u90 (R (R Z1335 u74 74) u82 82) 90)⟩,⟨(R Z2183 u108 108),Z6090,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z2995 90),Z6965,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u76 Z608 76),Z4540,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1496,(R Z5624 u102 102),Z1496,Z1496⟩,⟨Z2369,Z6311,Z2369,Z2369⟩,⟨Z3175,(R Z7117 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z766 15),Z4847,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R (R Z5771 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2544 49),Z6575,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7430,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3689,Z7738,(R (R Z165 u12 12) u36 36)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5160 u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5959 u74 74),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),(R Z6737 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3878,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1371,Z5453,Z1371,Z1371⟩,⟨(R Z2240 u108 108),(R Z6120 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3037 63),Z7000,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4576 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2398 u102 102),Z6436,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3227 u118 118),(R (R Z7135 u74 74) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R Z4865 u36 36) u100 100),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z1911,(R (R Z5787 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2610 49),Z6603,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3428,Z7594,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7629,(R u65 Z23 65)⟩,⟨Z966,Z4899,Z966,Z966⟩,⟨Z1938,(R Z5808 u102 102),Z1938,Z1938⟩,⟨Z2680,Z6644,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z232 65),Z3739,Z7769,(R u65 Z232 65)⟩,⟨(R u24 Z1189 24),(R (R Z5237 u36 36) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2131,Z6016,Z2131,Z2131⟩,⟨(R u49 Z2917 49),Z6842,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1425,(R Z5478 u102 102),Z1425,Z1425⟩,⟨Z2338,(R Z6148 u74 74),Z2338,Z2338⟩,⟨(R u44 Z3091 44),(R Z7057 u74 74),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z718 u74 74),Z4766,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1656 u88 88),Z5735,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2503 u108 108),Z6519,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7171 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3602,Z7659,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z985 18),Z5095,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2010,Z5827,Z2010,Z2010⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z3774,Z7827,Z284⟩,⟨(R u90 Z1262 90),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2149 44),Z6064,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2961,(R Z6888 u74 74),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4331 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R (R Z5598 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2357,Z6255,Z2357,Z2357⟩,⟨(R u63 Z3127 63),(R Z7103 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4809,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1758,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1758,Z1758⟩,⟨(R u113 Z2531 113),Z6557,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z7374,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7684,(R u65 Z117 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5146,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2044,Z5861,Z2044,Z2044⟩,⟨Z2806,(R Z6711 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R (R Z1340 u74 74) u82 82) 90),Z5310,(R u90 (R (R Z1340 u74 74) u82 82) 90),(R u90 (R (R Z1340 u74 74) u82 82) 90)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6095 u118 118),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u90 Z3004 90),Z6975,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4547,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1503,(R Z5654 u102 102),Z1503,Z1503⟩,⟨Z2377,Z6328,Z2377,Z2377⟩,⟨Z3195,(R Z7121 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z786 79),Z4852,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1813 u100 100),(R (R Z5775 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6580,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3372,Z7465,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z173,Z3694,Z7744,Z173⟩,⟨(R u24 Z1130 24),Z5166,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5970,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u24 Z2863 24),(R Z6741 u74 74),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,⟨Z1382,Z5458,Z1382,Z1382⟩,⟨(R u44 Z2248 44),(R Z6126 u74 74),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3050 127),Z7010,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,(R (R Z4584 u36 36) u100 100),Z669,Z669⟩,⟨(R u90 Z1545 90),(R (R Z5712 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6445,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7144 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z4873 u102 102),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R Z1920 u102 102),(R Z5791 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2624 113),Z6608,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,Z7601,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7608,(R u1 Z4 1)⟩,⟨(R Z941 u17 17),Z4882,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1927,(R Z5796 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2636 113),Z6620,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3703,Z7751,(R u76 Z184 76)⟩,⟨Z1142,Z5178,Z1142,Z1142⟩,⟨Z2105,Z5994,Z2105,Z2105⟩,⟨(R u24 Z2878 24),(R Z6747 u74 74),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z400 u88 88),Z3982,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1392,Z1392⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z6132 u74 74),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u127 Z3062 127),Z7018,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4638,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5717 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6455,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7151 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z7644,(R u65 Z28 65)⟩,⟨(R u18 Z972 18),Z5060,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1943,(R Z5813 u102 102),Z1943,Z1943⟩,⟨Z2691,Z6658,Z2691,Z2691⟩⟩,⟨⟨Z244,Z3749,Z7800,Z244⟩,⟨(R u24 Z1200 24),(R (R Z5248 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2137 44),Z6026,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2932 49),Z6855,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4210,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1431 90),Z5493,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2345,(R Z6159 u74 74),Z2345,Z2345⟩,⟨Z3108,(R Z7067 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z730 15),(R Z4775 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5748,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z6536,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7333,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7665 u118 118),(R u65 Z62 65)⟩,⟨Z1004,Z5116,Z1004,Z1004⟩,⟨Z2025,Z5841,Z2025,Z2025⟩,⟨(R Z2750 u118 118),(R Z6694 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z300,Z3799,Z7850,Z300⟩,⟨(R u90 Z1271 90),(R (R Z5273 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2154,Z6072,Z2154,Z2154⟩,⟨Z2986,(R Z6893 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4364,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,(R (R Z5611 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2362,Z6279,Z2362,Z2362⟩,⟨(R u127 Z3153 127),(R Z7109 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4828 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1763 u102 102),(R (R Z5764 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2536 113),(R Z6563 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R Z7395 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,Z7696,(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),(R (R Z5151 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2052 u36 36),(R Z5883 u74 74),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2837 127),Z6723,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3860,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1356,Z5439,Z1356,Z1356⟩,⟨Z2229,(R Z6106 u74 74),Z2229,Z2229⟩,⟨(R u90 Z3010 90),Z6992,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4560 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5668 u36 36) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2386,Z6411,Z2386,Z2386⟩,⟨Z3209,(R Z7127 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4858,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1873,(R (R Z5780 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u113 Z2570 113),Z6592,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,Z7577,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z7614,(R u1 Z9 1)⟩,⟨Z951,Z4888,Z951,Z951⟩,⟨Z1931,(R Z5801 u102 102),Z1931,Z1931⟩,⟨(R Z2668 u36 36),Z6627,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3726,Z7758,(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z5186,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2110,Z5999,Z2110,Z2110⟩,⟨(R (R Z2907 u88 88) u118 118),Z6810,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z405 u88 88),Z4006,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1401,(R (R Z5468 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2319,(R Z6138 u74 74),Z2319,Z2319⟩,⟨(R u44 Z3074 44),(R Z7025 u118 118),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z695,Z4710,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5723 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u44 Z2465 44),Z6477,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3254 127),(R Z7157 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,Z7649,(R u65 Z34 65)⟩,⟨(R u24 Z976 24),Z5066,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1983,Z5818,Z1983,Z1983⟩,⟨(R Z2697 u100 100),Z6663,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z262,Z3761,Z7807,Z262⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5257,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2141,(R Z6031 u74 74),Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z6868,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4218 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u90 Z1435 90),Z5504,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2350,(R (R Z6164 u74 74) u118 118),Z2350,Z2350⟩,⟨(R Z3118 u108 108),(R Z7079 u74 74),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4783,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5752,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6542,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3271 63),(R Z7341 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7672,Z88⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5128 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2030,Z5853,Z2030,Z2030⟩,⟨Z2767,Z6700,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z328 79),Z3813,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1318 90),(R Z5278 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2168,Z6080,Z2168,Z2168⟩,⟨(R Z2991 u26 26),Z6919,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4515 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,(R (R Z5616 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2366,Z6291,Z2366,Z2366⟩,⟨(R u127 Z3164 127),(R Z7114 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4841,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R (R Z5768 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2541,Z6568,Z2541,Z2541⟩,⟨Z3320,Z7424,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3682,Z7727,(R Z162 u12 12)⟩,⟨(R u86 Z1110 86),(R (R Z5155 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2065,(R Z5947 u118 118),Z2065,Z2065⟩,⟨(R u127 Z2847 127),Z6730,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,Z3873,Z366,Z366⟩,⟨Z1366,Z5450,Z1366,Z1366⟩,⟨(R Z2236 u108 108),(R Z6117 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3024 63),Z6997,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4568 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),(R Z5676 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2395 u102 102),Z6424,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3224 u118 118),(R Z7131 u74 74),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4862 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,(R (R Z5784 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u49 Z2597 49),Z6598,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z7590,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7620,(R u65 Z20 65)⟩,⟨Z962,Z4892,Z962,Z962⟩,⟨Z1935,(R Z5805 u102 102),Z1935,Z1935⟩,⟨(R Z2672 u36 36),Z6639,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3732,(R Z7766 u118 118),(R u65 Z225 65)⟩,⟨Z1181,Z5215,Z1181,Z1181⟩,⟨Z2121,Z6008,Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u118 118),Z6826,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4036,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1422 90),(R (R Z5472 u36 36) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2328,(R Z6144 u74 74),Z2328,Z2328⟩,⟨(R u44 Z3085 44),Z7035,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z711,(R Z4759 u102 102),Z711,Z711⟩,⟨Z1629,Z5730,Z1629,Z1629⟩,⟨Z2496,Z6494,Z2496,Z2496⟩,⟨(R u127 Z3258 127),(R Z7167 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3594,Z7653,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u24 (R u18 Z982 18) 24),Z5091,(R u24 (R u18 Z982 18) 24),(R u24 (R u18 Z982 18) 24)⟩,⟨Z2006,Z5824,Z2006,Z2006⟩,⟨(R u49 Z2706 49),(R Z6668 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3765,Z7816,Z275⟩,⟨(R (R Z1256 u17 17) u26 26),Z5265,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2146,Z6054,Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z6882,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4250,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u76 Z1440 76),Z5508,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2354,Z6242,Z2354,Z2354⟩,⟨(R Z3122 u108 108),(R Z7099 u74 74),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4804 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5756 u36 36) u100 100) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2528 113),Z6548,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z7361,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7677,(R u1 Z104 1)⟩,⟨Z1023,Z5143,Z1023,Z1023⟩,⟨Z2038,Z5858,Z2038,Z2038⟩,⟨(R Z2777 u22 22),Z6706,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3837,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1337 u74 74) 90),Z5297,(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨(R (R Z2184 u74 74) u108 108),Z6091,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u90 Z2998 90),Z6970,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4542,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1497,Z5626,Z1497,Z1497⟩,⟨Z2370,Z6314,Z2370,Z2370⟩,⟨Z3177,(R Z7118 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z767 15),Z4848,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,(R (R Z5772 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6576,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3352,Z7437,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3690,(R Z7739 u118 118),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5161 u102 102),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5960 u74 74),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2855,(R Z6738 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z375,Z3879,Z375,Z375⟩,⟨Z1375,(R (R Z5454 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2241,(R Z6122 u74 74),Z2241,Z2241⟩,⟨Z3042,Z7001,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4578 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,(R (R Z5709 u36 36) u100 100),Z1542,Z1542⟩,⟨(R Z2399 u102 102),Z6438,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3228 u118 118),(R Z7136 u74 74),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R Z4866 u36 36) u100 100),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z1912,(R (R Z5788 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u113 Z2621 113),Z6604,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R Z7595 u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,Z7631,(R u65 Z24 65)⟩,⟨Z967,Z4900,Z967,Z967⟩,⟨Z1939,(R Z5809 u102 102),Z1939,Z1939⟩,⟨Z2682,(R Z6647 u118 118),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z233 65),Z3742,(R Z7774 u118 118),(R u65 Z233 65)⟩,⟨(R u24 Z1190 24),(R Z5238 u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2133,Z6018,Z2133,Z2133⟩,⟨(R u49 Z2920 49),Z6845,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z429,Z4046,Z429,Z429⟩,⟨(R u76 Z1426 76),(R Z5480 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,(R Z6154 u74 74),Z2339,Z2339⟩,⟨Z3093,(R Z7058 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R Z719 u74 74),Z4767,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1657 u88 88),Z5737,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2504,Z6523,Z2504,Z2504⟩,⟨(R u127 Z3263 127),(R (R Z7172 u74 74) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7660,(R u1 Z42 1)⟩,⟨(R u18 Z986 18),Z5098,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2015,Z5833,Z2015,Z2015⟩,⟨(R u113 Z2739 113),Z6689,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3793,(R Z7828 u118 118),(R u86 Z285 86)⟩,⟨(R u90 Z1264 90),(R (R Z5269 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2150 44),Z6067,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2965,(R Z6889 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R Z536 u12 12),Z4356,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1465,(R Z5599 u102 102),Z1465,Z1465⟩,⟨Z2358,Z6256,Z2358,Z2358⟩,⟨(R u63 Z3128 63),(R Z7104 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4810,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5760 u36 36) u100 100) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2532 113),Z6558,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R Z7375 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z7685 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5147,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2045,Z5862,Z2045,Z2045⟩,⟨(R u63 Z2814 63),(R Z6712 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨Z2189,(R Z6096 u118 118),Z2189,Z2189⟩,⟨Z3005,Z6976,Z3005,Z3005⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4548,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1504,Z5660,Z1504,Z1504⟩,⟨Z2378,Z6336,Z2378,Z2378⟩,⟨Z3197,(R Z7122 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z787 79),Z4853,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1814 u100 100),(R (R Z5776 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2549 49),Z6587,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7466 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3696,Z7745,(R u76 Z175 76)⟩,⟨(R u24 Z1132 24),Z5172,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨Z2870,(R Z6742 u74 74),Z2870,Z2870⟩⟩,⟨⟨Z390,Z3883,Z390,Z390⟩,⟨Z1387,Z5460,Z1387,Z1387⟩,⟨(R u44 Z2254 44),(R Z6127 u74 74),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3051 127),Z7012,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,(R (R Z4588 u36 36) u100 100),Z671,Z671⟩,⟨(R u86 Z1546 86),(R (R Z5713 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6446,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7145 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z917,(R Z4874 u102 102),Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5792 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2632 113),Z6615,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7602,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7609,(R u1 Z5 1)⟩,⟨Z948,Z4883,Z948,Z948⟩,⟨Z1928,(R Z5797 u102 102),Z1928,Z1928⟩,⟨Z2645,(R Z6622 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R Z190 u100 100),Z3704,(R Z7752 u118 118),(R Z190 u100 100)⟩,⟨Z1155,Z5179,Z1155,Z1155⟩,⟨Z2107,Z5995,Z2107,Z2107⟩,⟨Z2891,Z6767,Z2891,Z2891⟩⟩,⟨⟨(R Z402 u88 88),Z3992,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1393,(R (R Z5465 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2295,(R Z6134 u74 74),Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z7019,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4668,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5718 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6456,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7154 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7645,(R u65 Z29 65)⟩,⟨(R u18 Z973 18),Z5061,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1944,(R Z5814 u102 102),Z1944,Z1944⟩,⟨(R Z2694 u100 100),Z6659,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z247,Z3756,(R Z7801 u118 118),Z247⟩,⟨(R u24 Z1201 24),Z5251,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2138 44),Z6027,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2935,Z6860,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z452 65),Z4212,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5496,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2347,(R Z6160 u74 74),Z2347,Z2347⟩,⟨Z3110,(R Z7069 u74 74),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z731 15),Z4777,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5749,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z6538,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z7336,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,Z7666,(R u65 Z65 65)⟩,⟨Z1005,(R (R Z5117 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2027,Z5842,Z2027,Z2027⟩,⟨Z2755,(R Z6695 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R Z7852 u118 118),(R u15 Z308 15)⟩,⟨Z1277,(R (R Z5274 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2155,Z6075,Z2155,Z2155⟩,⟨(R Z2988 u26 26),(R Z6898 u74 74),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4430 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,(R (R Z5613 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2363,Z6280,Z2363,Z2363⟩,⟨(R u127 Z3154 127),(R Z7110 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4837,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R (R Z5765 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2537 113),(R Z6564 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),Z7396,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z7709,(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R (R Z5152 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2053 u36 36),Z5914,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2840 127),Z6727,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z363 24),Z3861,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1361,Z5443,Z1361,Z1361⟩,⟨Z2230,(R Z6108 u74 74),Z2230,Z2230⟩,⟨(R u90 Z3011 90),Z6993,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4562 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5669 u36 36) u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2387,Z6412,Z2387,Z2387⟩,⟨Z3213,(R Z7128 u74 74),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1874,(R (R Z5781 u36 36) u100 100),Z1874,Z1874⟩,⟨(R u113 Z2575 113),(R Z6594 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z7581,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7615,(R u1 Z12 1)⟩,⟨Z952,Z4889,Z952,Z952⟩,⟨Z1932,(R Z5802 u102 102),Z1932,Z1932⟩,⟨Z2669,Z6628,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z211 1),Z3727,Z7763,(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),Z5211,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2112,Z6003,Z2112,Z2112⟩,⟨(R (R Z2908 u88 88) u118 118),Z6812,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z406,Z4008,Z406,Z406⟩,⟨Z1403,(R (R Z5469 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2321,(R Z6139 u74 74),Z2321,Z2321⟩,⟨Z3075,Z7031,Z3075,Z3075⟩⟩,⟨⟨Z705,Z4756,Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5724 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,Z6482,Z2478,Z2478⟩,⟨(R u127 Z3255 127),(R Z7160 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7650 u118 118),Z35⟩,⟨(R u24 Z977 24),Z5070,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2001,Z5819,Z2001,Z2001⟩,⟨(R Z2698 u100 100),Z6664,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z269,Z3762,Z7812,Z269⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5258 u36 36) u100 100),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2143,(R Z6032 u74 74),Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z6871,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4238,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5505,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2351,(R Z6166 u74 74),Z2351,Z2351⟩,⟨Z3119,(R Z7081 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z743 79),Z4801,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2525 113),Z6543,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z7346,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,Z7674,(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5138 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2032,Z5854,Z2032,Z2032⟩,⟨Z2774,(R Z6702 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z331 79),Z3817,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1321 90),(R Z5282 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2170,Z6087,Z2170,Z2170⟩,⟨Z2992,Z6929,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4516 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R Z5621 u102 102),Z1490,Z1490⟩,⟨Z2367,Z6292,Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R Z7115 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4842,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R (R Z5769 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2542 49),Z6571,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z7426,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3684,(R Z7730 u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5156 u36 36) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2066,Z5955,Z2066,Z2066⟩,⟨(R u127 Z2849 127),(R Z6735 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3874,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1369,Z5451,Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R Z6118 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3025 63),Z6998,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4572 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1535 86),(R Z5678 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2396 u102 102),Z6428,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3225 u118 118),(R Z7133 u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4863 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1896,(R (R Z5785 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u49 Z2598 49),Z6599,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7591,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7622,(R u65 Z21 65)⟩,⟨Z964,Z4893,Z964,Z964⟩,⟨Z1936,(R Z5806 u102 102),Z1936,Z1936⟩,⟨(R Z2673 u36 36),Z6640,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7767,(R u65 Z226 65)⟩,⟨(R u24 Z1187 24),Z5219,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2122,Z6014,Z2122,Z2122⟩,⟨Z2912,Z6828,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5473 u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2329,(R Z6146 u74 74),Z2329,Z2329⟩,⟨Z3086,(R Z7036 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z712,Z4762,Z712,Z712⟩,⟨(R Z1653 u88 88),Z5733,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2501 u108 108),Z6495,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3259 127),(R Z7169 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7654,(R u1 Z39 1)⟩,⟨(R u24 (R u18 Z983 18) 24),(R (R Z5092 u36 36) u100 100),(R u24 (R u18 Z983 18) 24),(R u24 (R u18 Z983 18) 24)⟩,⟨Z2007,Z5825,Z2007,Z2007⟩,⟨(R u49 Z2707 49),Z6670,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3767,(R Z7817 u118 118),(R u86 Z276 86)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5266,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u44 Z2147 44),Z6062,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2956 113),(R Z6883 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z4328,Z512,Z512⟩,⟨Z1447,(R (R Z5588 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2355,Z6244,Z2355,Z2355⟩,⟨(R Z3123 u108 108),(R Z7100 u74 74),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z747 79),Z4806,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5757 u36 36) u100 100) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2529 113),Z6555,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z7363,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7682,(R u65 Z115 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5144,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2039,Z5859,Z2039,Z2039⟩,⟨(R Z2778 u22 22),Z6707,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R (R Z1338 u74 74) u82 82) 90),Z5299,(R u90 (R (R Z1338 u74 74) u82 82) 90),(R u90 (R (R Z1338 u74 74) u82 82) 90)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6092,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u90 Z3001 90),Z6972,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4543,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1499,Z5639,Z1499,Z1499⟩,⟨Z2371,Z6316,Z2371,Z2371⟩,⟨Z3182,(R Z7119 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4849 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,(R (R Z5773 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2546 49),Z6578,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7450,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3691,Z7741,(R (R Z167 u12 12) u36 36)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5163 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5966,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2859,(R Z6739 u74 74),Z2859,Z2859⟩⟩,⟨⟨Z380,Z3880,Z380,Z380⟩,⟨Z1376,(R Z5455 u102 102),Z1376,Z1376⟩,⟨(R u44 Z2243 44),(R Z6123 u74 74),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3045 127),(R Z7007 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4580 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5710 u36 36) u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2400 u102 102),Z6440,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3229 u118 118),(R Z7142 u74 74),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4867 u36 36) u100 100),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1918 u102 102),(R Z5789 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2622 113),Z6606,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7596,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7632 u118 118),(R u65 Z25 65)⟩,⟨Z969,Z4901,Z969,Z969⟩,⟨Z1940,(R Z5810 u102 102),Z1940,Z1940⟩,⟨Z2684,(R Z6648 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z237 65),Z3745,Z7791,(R u65 Z237 65)⟩,⟨(R u24 Z1191 24),Z5244,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2134,Z6019,Z2134,Z2134⟩,⟨(R u49 Z2921 49),(R Z6846 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4152 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1428 76),Z5484,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2342,(R Z6155 u74 74),Z2342,Z2342⟩,⟨Z3099,(R Z7061 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R Z720 u74 74),Z4769,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5739,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2505 u108 108),Z6531,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3264,Z7322,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3614,Z7661,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u24 Z987 24),Z5099,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2016,Z5835,Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z6690,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3794,Z7831,(R u86 Z287 86)⟩,⟨(R u90 Z1265 90),(R (R Z5270 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2151 44),Z6068,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2966,(R Z6890 u74 74),Z2966,Z2966⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4359,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1468,Z5604,Z1468,Z1468⟩,⟨Z2359,Z6260,Z2359,Z2359⟩,⟨(R u63 Z3140 63),(R Z7106 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4811,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5761 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2533 113),Z6559,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),Z7380,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7686,(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2046,Z5864,Z2046,Z2046⟩,⟨(R u63 Z2824 63),(R Z6713 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z3849,Z349,Z349⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨(R u44 Z2191 44),Z6098,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3006 90),Z6979,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R (R Z4554 u36 36) u100 100) u102 102),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1510,Z5661,Z1510,Z1510⟩,⟨Z2380,Z6348,Z2380,Z2380⟩,⟨Z3198,(R Z7124 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z788 79),Z4855,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),(R (R Z5777 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6588,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3376,Z7476,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3697,(R Z7746 u118 118),(R u76 Z178 76)⟩,⟨(R u24 Z1133 24),Z5173,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2084,Z5982,Z2084,Z2084⟩,⟨Z2871,(R Z6744 u74 74),Z2871,Z2871⟩⟩,⟨⟨Z392,Z3884,Z392,Z392⟩,⟨Z1388,Z5461,Z1388,Z1388⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6128 u74 74),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3056 127),Z7013,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z677,(R Z4606 u102 102),Z677,Z677⟩,⟨Z1553,(R (R Z5714 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6447,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7146 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z922,Z4879,Z922,Z922⟩,⟨Z1923,(R Z5793 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2633 113),Z6616,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z7604,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,Z7611,(R u1 Z7 1)⟩,⟨Z949,Z4885,Z949,Z949⟩,⟨Z1929,(R Z5798 u102 102),Z1929,Z1929⟩,⟨Z2647,(R Z6623 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3706,Z7756,Z194⟩,⟨Z1167,Z5180,Z1167,Z1167⟩,⟨Z2108,Z5996,Z2108,Z2108⟩,⟨Z2902,Z6776,Z2902,Z2902⟩⟩,⟨⟨(R Z403 u88 88),Z3998,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1394,(R (R Z5466 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2300,(R Z6135 u74 74),Z2300,Z2300⟩,⟨Z3068,(R Z7020 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z691,Z4678,Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5721 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6470,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7155 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7646,(R u65 Z30 65)⟩,⟨(R u18 Z974 18),Z5062,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1977,(R Z5816 u102 102),Z1977,Z1977⟩,⟨Z2695,Z6660,Z2695,Z2695⟩⟩,⟨⟨Z249,Z3758,Z7805,Z249⟩,⟨(R u24 Z1202 24),Z5255,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2139 44),Z6028,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2940 113),(R Z6861 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4214 u36 36) u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u90 Z1433 90),Z5499,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,(R (R Z6162 u74 74) u118 118),Z2348,Z2348⟩,⟨Z3112,(R Z7071 u74 74),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z734 15),Z4781,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5750,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),Z6539,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z7339,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7670,(R u65 Z68 65)⟩,⟨Z1006,(R Z5118 u102 102),Z1006,Z1006⟩,⟨Z2028,Z5843,Z2028,Z2028⟩,⟨Z2756,(R Z6696 u118 118),Z2756,Z2756⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R (R Z5275 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨(R Z2989 u26 26),(R (R Z6899 u74 74) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4476 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,(R (R Z5614 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2364,(R Z6287 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R Z7111 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4838,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1782,(R (R Z5766 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z7413,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z7715,Z139⟩,⟨(R u86 Z1059 86),(R (R Z5153 u36 36) u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2055 u36 36),Z5915,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2841 127),Z6728,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z364,Z3866,Z364,Z364⟩,⟨Z1363,(R (R Z5444 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2231,(R Z6110 u74 74),Z2231,Z2231⟩,⟨Z3012,Z6994,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4564 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5670 u36 36) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2390,Z6414,Z2390,Z2390⟩,⟨Z3215,(R Z7129 u74 74),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4860 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1892,(R (R Z5782 u36 36) u100 100),Z1892,Z1892⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6595 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3403,Z7588,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3500,Z7617,(R (R u1 Z18 1) u17 17)⟩,⟨Z960,Z4890,Z960,Z960⟩,⟨Z1933,(R Z5803 u102 102),Z1933,Z1933⟩,⟨(R Z2670 u36 36),Z6631,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3729,(R Z7764 u118 118),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R (R Z5212 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2113,Z6006,Z2113,Z2113⟩,⟨(R (R Z2909 u88 88) u118 118),Z6814,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R (R Z5470 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2326,(R Z6140 u74 74),Z2326,Z2326⟩,⟨(R u44 Z3079 44),(R Z7032 u118 118),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z706,Z4757,Z706,Z706⟩,⟨Z1606,Z5726,Z1606,Z1606⟩,⟨Z2494,(R Z6486 u118 118),Z2494,Z2494⟩,⟨(R u127 Z3256 127),(R (R Z7161 u74 74) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7651,(R u1 Z36 1)⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨Z2002,Z5822,Z2002,Z2002⟩,⟨(R Z2699 u100 100),(R Z6666 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z270 u22 22),Z3763,(R Z7813 u118 118),(R Z270 u22 22)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5259 u102 102),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2144,Z6042,Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z6873,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4243,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u76 Z1437 76),Z5506,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2352,(R Z6167 u74 74),Z2352,Z2352⟩,⟨(R Z3120 u108 108),(R Z7097 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4802,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1733 u36 36),(R (R (R Z5754 u36 36) u100 100) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2526 113),Z6546,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z7356,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,Z7675,(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5139 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2033,Z5856,Z2033,Z2033⟩,⟨(R Z2775 u22 22),(R Z6703 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1327 90),(R Z5283 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2179,Z6088,Z2179,Z2179⟩,⟨Z2994,Z6961,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z599 76),Z4538,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1491,(R Z5623 u102 102),Z1491,Z1491⟩,⟨Z2368,Z6310,Z2368,Z2368⟩,⟨(R u127 Z3166 127),(R (R Z7116 u74 74) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4845,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R (R Z5770 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2543 49),Z6572,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z7427,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3686,Z7733,(R Z164 u36 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5158 u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2076,(R Z5958 u74 74),Z2076,Z2076⟩,⟨(R u127 Z2850 127),(R Z6736 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z370 24),Z3875,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1370,Z5452,Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R Z6119 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3036 63),(R Z6999 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4574 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5694,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2397,Z6434,Z2397,Z2397⟩,⟨Z3226,(R Z7134 u74 74),Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4864 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R (R Z5786 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2609 49),Z6600,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,Z7593,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z7627,(R u65 Z22 65)⟩,⟨Z965,Z4898,Z965,Z965⟩,⟨Z1937,(R Z5807 u102 102),Z1937,Z1937⟩,⟨Z2678,Z6643,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7768 u118 118),(R u65 Z227 65)⟩,⟨(R u24 Z1188 24),Z5235,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2130,Z6015,Z2130,Z2130⟩,⟨(R u49 Z2914 49),Z6840,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4040,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1424 90),(R Z5477 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2330,(R Z6147 u74 74),Z2330,Z2330⟩,⟨(R u44 Z3087 44),(R Z7056 u74 74),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z717,Z4764,Z717,Z717⟩,⟨(R Z1654 u88 88),Z5734,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2502 u108 108),Z6510,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3260 127),(R (R Z7170 u74 74) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R Z7658 u118 118),(R u1 Z40 1)⟩,⟨(R u18 Z984 18),(R Z5093 u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2009,Z5826,Z2009,Z2009⟩,⟨(R u49 Z2719 49),Z6671,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3771,Z7820,(R u86 Z281 86)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5267,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u44 Z2148 44),Z6063,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2958 113),(R Z6886 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4330 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1452,(R Z5589 u102 102),Z1452,Z1452⟩,⟨Z2356,Z6254,Z2356,Z2356⟩,⟨(R u63 Z3125 63),(R Z7101 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4807,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1737,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1737,Z1737⟩,⟨(R u113 Z2530 113),Z6556,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z7370,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z7683 u118 118),(R u65 Z116 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5145,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2040,Z5860,Z2040,Z2040⟩,⟨(R Z2779 u22 22),Z6708,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3843,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),Z5307,(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6094 u118 118),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3002,Z6974,Z3002,Z3002⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4544,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1500,(R (R Z5653 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2375,Z6326,Z2375,Z2375⟩,⟨Z3194,(R Z7120 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4850 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1812 u100 100),(R (R Z5774 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2547 49),Z6579,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z7461,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3692,Z7742,(R u76 Z172 76)⟩,⟨Z1129,(R Z5164 u102 102),Z1129,Z1129⟩,⟨(R Z2080 u102 102),Z5968,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2860,(R Z6740 u74 74),Z2860,Z2860⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨Z1381,Z5457,Z1381,Z1381⟩,⟨(R u44 Z2245 44),(R Z6124 u74 74),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3049 127),Z7009,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4582 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5711 u36 36) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2401,(R Z6442 u118 118),Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R (R Z7143 u74 74) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R Z4872 u102 102),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨(R Z1919 u102 102),(R Z5790 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2623 113),Z6607,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z7599,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,Z7634,(R u65 Z26 65)⟩,⟨Z970,Z4902,Z970,Z970⟩,⟨Z1941,(R Z5811 u102 102),Z1941,Z1941⟩,⟨Z2686,Z6651,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z238 65),Z3746,Z7795,(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),Z5246,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2135,(R Z6022 u118 118),Z2135,Z2135⟩,⟨(R u49 Z2927 49),Z6847,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4196,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1429,Z5486,Z1429,Z1429⟩,⟨Z2343,(R Z6156 u74 74),Z2343,Z2343⟩,⟨Z3101,(R Z7062 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R Z722 u74 74),Z4773,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5740,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z6534,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z7330 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7663,(R u1 Z44 1)⟩,⟨(R u24 Z988 24),Z5100,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2022,Z5839,Z2022,Z2022⟩,⟨(R u113 Z2744 113),Z6691,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3795,Z7841,(R u86 Z290 86)⟩,⟨(R u90 Z1267 90),(R (R Z5271 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2152 44),Z6070,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2968,(R Z6891 u74 74),Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4360,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1469,Z5606,Z1469,Z1469⟩,⟨Z2360,Z6270,Z2360,Z2360⟩,⟨(R u127 Z3151 127),(R Z7107 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4812,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5762 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),Z6560,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),Z7387,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z7687 u118 118),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R (R Z5149 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2050,Z5869,Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6721,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,⟨Z1344,(R (R Z5433 u36 36) u100 100),Z1344,Z1344⟩,⟨(R u44 Z2197 44),Z6099,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3007 90),(R Z6980 u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,Z5662,Z1516,Z1516⟩,⟨Z2381,Z6406,Z2381,Z2381⟩,⟨Z3200,(R Z7125 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4856,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1817,(R (R Z5778 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6590,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3378,Z7483,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z179,Z3699,Z7747,Z179⟩,⟨(R u24 Z1136 24),Z5174,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2096,Z5990,Z2096,Z2096⟩,⟨(R u24 Z2872 24),(R Z6745 u74 74),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z394,Z3885,Z394,Z394⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z6130 u74 74),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3057 127),(R Z7014 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z683,(R Z4615 u102 102),Z683,Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5715 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6448,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7149 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z938 u17 17),Z4880,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1925,(R Z5794 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2634 113),Z6618,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,Z7605,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30694 ok30694)
