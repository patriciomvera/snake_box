import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277107) (lf 936842186350526506) (lf 90117)) (node (lf 1335331) (lf 7084387473004291375120) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 117661569302606) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 936857580520210502) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9597722763) (lf 3162467) (lf 990900775847247920) (lf 9597722763)) (node (lf 2885984269) (lf 9150539907251877609496) (lf 2885984269) (lf 2885984269)) (node (lf 131405666967755) (lf 1062954524816015372) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837136) (lf 738667311682322444) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161240211) (lf 13087473688) (lf 134148203774012) (lf 14161240211)) (node (lf 102816619585683) (lf 8855274917277769089064) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 105014501015590) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710125199416) (lf 747678905225494548) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8043618171440365453450) (lf 138546787221539) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 116560447045686) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043788) (lf 105015306387506) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1958111) (lf 7305739405685070168100) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3473729) (lf 1062942977796046890) (lf 1335443)) (node (lf 30239724216359) (lf 131951059927056) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012421) (lf 131956025983066) (lf 7047012421) (lf 7047012421)) (node (lf 16040943819) (lf 111057654505546) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 3457393) (lf 1062964968028782640) (lf 86321394720901)) (node (lf 11068532865974057336844) (lf 8855220867485170778140) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 44535523155985) (lf 105013293121556) (lf 44535523155985) (lf 44535523155985)) (node (lf 16309182643) (lf 828739301008605196) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876933) (lf 1080953531236483100) (lf 134148204068924) (lf 10268876933)) (node (lf 134152768077972) (lf 116559507521576) (lf 134152768077972) (lf 134152768077972)) (node (lf 14430134471) (lf 105014769451050) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 8707691946493453205524) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109979) (lf 12482871354) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 1004413779926663224) (lf 1827035) (lf 1827035)) (node (lf 1157563659344281792) (lf 90166933356580) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1105927) (lf 3162443) (lf 891810587452260400) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8855193843688383250456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 14966128703) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957302051044) (lf 122609640210514) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956871) (lf 3539321) (lf 990893079265771576) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1062930883168428052) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 828739304229896204) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 129749620686916) (lf 14429642887)) (node (lf 100617327796375) (lf 864786791067549742) (lf 100617327796375) (lf 100617327796375)) (node (lf 136353804877976) (lf 1099000916034355242) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105067245805) (lf 8117513229723985657876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778267) (lf 6715299469142098378768) (lf 778267) (lf 778267)) (node (lf 8389107741) (lf 8855365002464456196160) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 122609103093820) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 8707628905994274553894) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10268844165) (lf 3277139) (lf 114354578489392) (lf 10268844165)) (node (lf 101166412513444) (lf 864774696439644184) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132727140421) (lf 76972189843468) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 134155384815720) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 734170311808974864) (lf 7674755362948341383224) (lf 10805715085)) (node (lf 7583703057) (lf 136349911810076) (lf 7583703057) (lf 7583703057)) (node (lf 133605092909203) (lf 1004411579561197604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 8707754992490189996044) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458905) (lf 12483584058) (lf 9002956974950468698186) (lf 12416458905)) (node (lf 66524816023593) (lf 9150666020136072118318) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 114355585286192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 7674611236765148987428) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 92368640737296) (lf 1564815) (lf 1564815)) (node (lf 106115624272032) (lf 1080977167783411788) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564549) (lf 114355585286212) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 91264028999718) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 801734196187250730) (lf 1106053)) (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 5839118407) (lf 138552290541646) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642281) (lf 990900776048754758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3309923) (lf 936859778536783920) (lf 11476787339)) (node (lf 7315218445) (lf 9298140881439586730008) (lf 7315218445) (lf 7315218445)) (node (lf 131405532717255) (lf 860277698713649172) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 747674507984289804) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190542357) (lf 783715955829489692) (lf 1098987168514752572) (lf 46731190542357)) (node (lf 12416606373) (lf 7822284270745919422504) (lf 12416606373) (lf 12416606373)) (node (lf 134705007206611) (lf 1004413778718703654) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114361) (lf 81368424251412) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537319477269) (lf 13826023502) (lf 33537319477269) (lf 33537319477269)) (node (lf 136902151184553) (lf 119858981978166) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733455517) (lf 1004413779524010034) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 90164517371940) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 7674737340853250474026) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 9298239956233342550032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 180326886932550) (lf 138554572243056) (lf 180326886932550) (lf 180326886932550)) (node (lf 15772246187) (lf 1099000918181838922) (lf 15772246187) (lf 15772246187))) (node (node (lf 85771571798154) (lf 3178869) (lf 1098999263142838320) (lf 85771571798154)) (node (lf 91277957943850287122169894) (lf 7822239228152575868956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965261) (lf 891794096455729172) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 909804095509233676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822122132367603810436) (lf 878301994170105896) (lf 945866977925742660) (lf 7822122132367603810436)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 1004411579963850794) (lf 14430036119) (lf 14430036119)) (node (lf 2072701) (lf 1098959680723976212) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1135026965952036954) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004372998078618) (lf 9298113878533520130106) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942181) (lf 1004423675531460664) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 8117477209723059650596) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1171591) (lf 3391821) (lf 101159096746032) (lf 1171591)) (node (lf 57727112241189) (lf 95667712540696) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 666609717040283660) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 120953259155548) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3391869) (lf 909828284765208632) (lf 13892706443)) (node (lf 7583703087) (lf 954848888547278876) (lf 7583703087) (lf 7583703087)) (node (lf 102158438020456222141603906) (lf 860280998322323492) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114389) (lf 909804095509331980) (lf 16712114389) (lf 16712114389))) (node (node (lf 1261025489527685140) (lf 1135014320159031342) (lf 7748542346939895201862) (lf 1261025489527685140)) (node (lf 9076653869361651925158) (lf 9150449847353957941294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 12818284592) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 747687701318516772) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614215221262) (lf 9150269686876188377104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 9298113881832055013440) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 120952655151164) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 91264028901414) (lf 3490073) (lf 3490073)))) (node (node (node (lf 756688309946728580) (lf 3424599) (lf 129749620326448) (lf 756688309946728580)) (node (lf 129205167055019) (lf 9150449835259330035736) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132727140365) (lf 1004411577950584844) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722695729) (lf 6789068428839538032652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 837759150552727568) (lf 8117504242315940200504) (lf 1204243)) (node (lf 62126769446929) (lf 7084333443002902364200) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206032956583854226) (lf 945860936114782244) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 8707773006888699510796) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 945870277937086544) (lf 3959660571)) (node (lf 12953526455) (lf 9150422830154240180278) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 120952655151152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 828752495148138532) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 6715398548333900709904) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231119008) (lf 1117009263874179148) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676901) (lf 120959097602116) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 91266444984358) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 7674674290458467172394) (lf 1597573)) (node (lf 1466531) (lf 954842291477512208) (lf 1466531) (lf 1466531)) (node (lf 118211393151111) (lf 9150566961834990714964) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 1062958376529264710) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3260777) (lf 1062960569982206000) (lf 13624500363)) (node (lf 4094042125) (lf 9150666008041444212760) (lf 4094042125) (lf 4094042125)) (node (lf 8781650092566125297862) (lf 105013292957716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 6789167508031340363788) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 837759151358033948) (lf 1062960569982206012) (lf 10182981046450943836164)) (node (lf 16443138213) (lf 9150449844055423057960) (lf 16443138213) (lf 16443138213)) (node (lf 14832803989) (lf 122606687420454) (lf 14832803989) (lf 14832803989)) (node (lf 8389615675) (lf 81370840170516) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 14228414548) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 121510666338460) (lf 97863514972210) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034753) (lf 945846087204700196) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 936842187961401386) (lf 4630683653)) (node (lf 127005338443943) (lf 7822122132363240767512) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979623499) (lf 105014367084580) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389533805) (lf 122609505992784) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154255887) (lf 3342709) (lf 828760191998033970) (lf 3154255887)) (node (lf 96218744414351) (lf 7084387479601361141788) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226540220432) (lf 945860935041040404) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13724918087124272316500) (lf 1062926485121531916) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838921751) (lf 927848736896958504) (lf 990906273405468740) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 7084369475098456277038) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 990896932791222314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 1098959680724041748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990879889489084556) (lf 16644333688) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222026781) (lf 138550948364346) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 1062950674377728056) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 936838889426518052) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 936849882931986480) (lf 11208351879)) (node (lf 31339370061861) (lf 819738700165857304) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162635) (lf 747674510333100044) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194347) (lf 1098999268176199772) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 101162049634360) (lf 7600842263877932630150)) (node (lf 35737416622097) (lf 8043708243428550230044) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222074355730) (lf 860285396368900132) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443547861) (lf 76972793757708) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893333) (lf 12215148598) (lf 9002947965552190685254) (lf 10268893333)) (node (lf 1515577) (lf 113261375242286) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 6375899184) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975724) (lf 7453232293481722200100) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1564833) (lf 7084252365015470014480) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 136352327729216) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 129755190755388) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 990883183661023270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92369178460294) (lf 3490139) (lf 114354578554928) (lf 92369178460294)) (node (lf 1053937981793255562) (lf 10201169944) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551661581) (lf 936825694683004940) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991999184944) (lf 6272631652368769122316) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5570453523) (lf 1134996725959720976) (lf 1062950674377801784) (lf 5570453523)) (node (lf 11289920815357227327522) (lf 9150368779262130241576) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045651) (lf 122606553202724) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 8707800028486463782924) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 12885450816) (lf 9003002015344788996178) (lf 10537361547)) (node (lf 106115288719529) (lf 105565330604086) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294557) (lf 129755190755376) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 936838887815643172) (lf 2105535) (lf 2105535))) (node (node (lf 4362346513) (lf 95667175669776) (lf 4362346513) (lf 4362346513)) (node (lf 614467) (lf 1135026961187029068) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 14966128708) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 8707800042780114944038) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 891806189405831210) (lf 1597575)) (node (lf 15369314469) (lf 8855364976076177129488) (lf 15369314469) (lf 15369314469)) (node (lf 1035941177349128326) (lf 119861129461846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 1004417079669555274) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 3244397) (lf 114356189265968) (lf 42333143965709)) (node (lf 7315365925) (lf 6862972507520915324956) (lf 7315365925) (lf 7315365925)) (node (lf 8781650092016033906830) (lf 1004400583371014164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 7674611223571009454092) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 981870486713819164) (lf 1062963868517138492) (lf 10537312403)) (node (lf 16443187349) (lf 1080956277062467624) (lf 16443187349) (lf 16443187349)) (node (lf 1761367) (lf 105014769352746) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 7674674278363839266836) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 1135023667417153620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 105565599039546) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 122607895019576) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 1098968476816998436) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1351813) (lf 3375433) (lf 1062942977796407338) (lf 1351813)) (node (lf 127005875364007) (lf 6715371531134182948888) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 12818571324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091627) (lf 990907373118521426) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154239495) (lf 3424633) (lf 101159633649720) (lf 3154239495)) (node (lf 855780147877691534) (lf 9150422815860589019164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773392) (lf 1004423673115541524) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712114419) (lf 828739301813977100) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429659287) (lf 1080956280485314600) (lf 990907372917112900) (lf 14429659287)) (node (lf 101717107957911) (lf 7084387489496965791790) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711852185) (lf 122606955855914) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419772) (lf 9002920916466635718676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 1080969471202000960) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 6375899196) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 1062939679261524004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 1098979471933243440) (lf 13356032135)) (node (lf 101716168335525) (lf 9297978751853001097240) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 76972189679628) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 129749620686943) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090458612408334) (lf 3441023) (lf 7674737348549831868472) (lf 10035389090458612408334)) (node (lf 3288670225) (lf 9298113862040845713436) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 105014366863396) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986798647) (lf 936825693676273676) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 1135007172595253302) (lf 8117504252211544850506) (lf 10805780629)) (node (lf 31339772715033) (lf 119858445107246) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 122608834625584) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204256988) (lf 765702099828031524) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564827) (lf 9297861653864642740240) (lf 1564827) (lf 1564827)) (node (lf 96716463925156082222497824) (lf 9298276011418640646208) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258149) (lf 108858027065412) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 7305739406784581795878) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5033271307) (lf 3277149) (lf 129749620391984) (lf 5033271307)) (node (lf 4094042155) (lf 113259898847256) (lf 4094042155) (lf 4094042155)) (node (lf 44535523139655) (lf 990868890211549196) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347153) (lf 738667309266403340) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161191059) (lf 878294296514854936) (lf 114354578554940) (lf 14161191059)) (node (lf 12282388627) (lf 100066832859176) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 860280998456541222) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 738671706776043540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111123) (lf 116561319460940) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 954863182198439990) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718556749) (lf 134148203995184) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056383) (lf 1062939679261065252) (lf 2056383) (lf 2056383))) (node (node (lf 10805780625) (lf 7084369458605781860368) (lf 10805780625) (lf 10805780625)) (node (lf 1728707) (lf 1117024657037197388) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 134153237332036) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 828755793683021866) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 990885382684278826) (lf 155653)) (node (lf 303139) (lf 102264245534736) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 119860592590926) (lf 46734412128261) (lf 46734412128261)) (node (lf 8121032807) (lf 1004417079401119814) (lf 8121032807) (lf 8121032807))) (node (node (lf 10403029131) (lf 3195235) (lf 108858631045168) (lf 10403029131)) (node (lf 7315218469) (lf 9298113859841822457880) (lf 7315218469) (lf 7315218469)) (node (lf 114912858300559) (lf 1062926485121916940) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 8707601870102859120652) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161436819) (lf 1134996726496591896) (lf 936857579513495612) (lf 14161436819)) (node (lf 133603213631667) (lf 9150422822457658785832) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832804051) (lf 91265841004582) (lf 14832804051) (lf 14832804051)) (node (lf 16712130805) (lf 8707628896098669903892) (lf 16712130805) (lf 16712130805))) (node (node (lf 1286173) (lf 138551552344140) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 9150539923744552026166) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 97862910771250) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958079) (lf 7674674287159932289060) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1098971775351881770) (lf 1597587)) (node (lf 30239724199943) (lf 136349106503696) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047094343) (lf 136354072559706) (lf 7047094343) (lf 7047094343)) (node (lf 16040943787) (lf 122609103339594) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3482023) (lf 1098993765584617520) (lf 702640716170477700)) (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 81370236354580) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056519836713138) (lf 76969840869388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441557) (lf 1116982328255512604) (lf 1099008059235991612) (lf 14295441557)) (node (lf 1098979476094877844) (lf 9150539916047970631720) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 16577650899) (lf 105014769516586) (lf 16577650899) (lf 16577650899)) (node (lf 16846250171) (lf 9002839851673342902292) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 14631067738) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260044443) (lf 1116994970222952506) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 936853738202202168) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 1062939679261229092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3244363) (lf 936846584397054000) (lf 2617368583)) (node (lf 1384489) (lf 9150341748868272947224) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 12818645087) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168874) (lf 1062964968028889170) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11745239183) (lf 3187075) (lf 101162049568824) (lf 11745239183)) (node (lf 3288719401) (lf 8855301932278463594524) (lf 3288719401) (lf 3288719401)) (node (lf 50033618231379) (lf 1062972117538930708) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 8707691942095406694412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 11678277678) (lf 134148204068932) (lf 14429905047)) (node (lf 135801968418983) (lf 7822284274044454305838) (lf 135801968418983) (lf 135801968418983)) (node (lf 16644751512) (lf 105015306240048) (lf 16644751512) (lf 16644751512)) (node (lf 139105067245789) (lf 9002956945263654748180) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 188431) (lf 7084234350616960499728) (lf 188431) (lf 188431)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 114355585286204) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 801731996492890150) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11342585989) (lf 3293523) (lf 115454224334896) (lf 11342585989)) (node (lf 3959808043) (lf 8043645190834743672856) (lf 3959808043) (lf 3959808043)) (node (lf 59928820162629) (lf 122604942295052) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855513644349823500462) (lf 1099008064269221996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940557) (lf 878285499884830736) (lf 8117477220718175928376) (lf 14026940557)) (node (lf 35737416572945) (lf 138548935098396) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056162730178) (lf 909832139095752740) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 7674755338759085572108) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319065) (lf 13087752250) (lf 8707854105766852788298) (lf 1319065)) (node (lf 66524816023577) (lf 9298239972726016966702) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 115461539381296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 765702103586127908) (lf 974943) (lf 974943))) (node (node (lf 8191210140627507527822) (lf 8855193839290336739344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 140750441922744) (lf 1135020364117164108) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 122609505796164) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 936839987327369254) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 8707664936990316838954) (lf 1138821)) (node (lf 1351843) (lf 8855301925681393827856) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 8043744303011894837332) (lf 6912860231) (lf 6912860231)) (node (lf 7584161833) (lf 1004423676470984774) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624270987) (lf 3342691) (lf 945866977925742640) (lf 13624270987)) (node (lf 4094042149) (lf 131951596797976) (lf 4094042149) (lf 4094042149)) (node (lf 113813078204559) (lf 1004393986301149204) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 747674510937079820) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182728842672787832836) (lf 878297595318222876) (lf 945866977925742652) (lf 10182728842672787832836)) (node (lf 12416606357) (lf 8043645199630836695080) (lf 12416606357) (lf 12416606357)) (node (lf 121510330785941) (lf 1004418176765280294) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018041) (lf 936830091722620948) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537050976269) (lf 1117005970372755534) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184537) (lf 131953610063926) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103053766813) (lf 945860937054306354) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 891802890870947876) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 8707755008982864412714) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 6715317487938654404632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 945870283775557712) (lf 1941613) (lf 1941613))) (node (node (lf 85771370446980) (lf 3195253) (lf 129749620686896) (lf 85771370446980)) (node (lf 91277957943850287122169870) (lf 100066027552796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 1004411578487455764) (lf 5436448785) (lf 5436448785)) (node (lf 112434676557187077582389332) (lf 936825693676109836) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237015) (lf 837761900606865448) (lf 990902974870536260) (lf 1237015)) (node (lf 31339772796967) (lf 136350717116456) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650839) (lf 936853737262678058) (lf 16577650839) (lf 16577650839)) (node (lf 68727732084845) (lf 909808493555908628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 720662262378037388) (lf 16107462768) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998013082) (lf 117660227125306) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 105015709335608) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 909817291662245924) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 3490125) (lf 101159633616944) (lf 1237127)) (node (lf 31339370061863) (lf 8855220865286147522584) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 1004384090159480844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 122610311299164) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3416479) (lf 936849882932084792) (lf 11745222791)) (node (lf 35737416622121) (lf 10469605404) (lf 35737416622121) (lf 35737416622121)) (node (lf 102157552558725185994768402) (lf 1004396186398179364) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664461525) (lf 936825693676208140) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428900450345598996) (lf 107214598144054) (lf 9002920943954426413126) (lf 10330428900450345598996)) (node (lf 9076653869361651925142) (lf 9298023799943902789678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694859) (lf 6375833648) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224653533) (lf 6789149506826970382372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 6198808649475800924176) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 117660629778496) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 122610311200828) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 891803990382477350) (lf 3522841) (lf 3522841)))) (node (node (node (lf 83572548485252) (lf 3490135) (lf 134148203708464) (lf 83572548485252)) (node (lf 129204361715851) (lf 9298023787849274884120) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928820162573) (lf 909832137485139980) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722499121) (lf 666609714691473420) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 963859940119330832) (lf 936849884542795832) (lf 3422724115)) (node (lf 1466419) (lf 7600842277067709333544) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 990896932388569124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 9002920912068589207564) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 105564055633984) (lf 990906274210873424) (lf 6107144219)) (node (lf 12416639145) (lf 9297996782744185028662) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 12818645040) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 90163980402724) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 6862972500923845558288) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 981902372551442508) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 120952655151172) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 828755796904312874) (lf 1138823)) (node (lf 1351717) (lf 9664299024) (lf 1351717) (lf 1351717)) (node (lf 127007486173319) (lf 131955623329876) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 1062958370959122502) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 1098989367538040880) (lf 7453250302387237781643)) (node (lf 7315365937) (lf 7084306414808068325404) (lf 7315365937) (lf 7315365937)) (node (lf 8191291231262545068174) (lf 81370236190740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 765688906493804556) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046451145187332) (lf 864780749122306076) (lf 1098989367538040892) (lf 10182981046451145187332)) (node (lf 16443138197) (lf 9298023796645367906344) (lf 16443138197) (lf 16443138197)) (node (lf 16443416725) (lf 1062954526560845862) (lf 16443416725) (lf 16443416725)) (node (lf 8255135803) (lf 1098959680723877908) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127537679366701088780) (lf 14227767363) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064487979) (lf 9298276005921082507318) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 122607492726834) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969217) (lf 990882084149493796) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 8707800044979138199594) (lf 4630814725)) (node (lf 100616656707719) (lf 85772107743256) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829040082955) (lf 105014769737770) (lf 58829040082955) (lf 58829040082955)) (node (lf 7584194637) (lf 1062963868517261392) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301739535) (lf 3252619) (lf 97863514685490) (lf 5301739535)) (node (lf 131403384971431) (lf 837755297698627612) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595473) (lf 945837291984273428) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936101522781798484) (lf 1098955282677366796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893331) (lf 954870334661230632) (lf 114356189265988) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 7822239238048180518958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711868629) (lf 1004423674591936554) (lf 16711868629) (lf 16711868629)) (node (lf 68727329366077) (lf 7453376399873705295892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990878240020267148) (lf 16644595832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311931) (lf 9298276008120105762874) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 1062972119954849848) (lf 1925349) (lf 1925349)) (node (lf 3457291) (lf 8707800041680603316260) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 945857082320945200) (lf 13355835527)) (node (lf 57727649128485) (lf 100065759117336) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921869) (lf 1004393985764278284) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 1099000919389798492) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3359103) (lf 1062950674377506872) (lf 1187857)) (node (lf 62126769446959) (lf 116558702215196) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953392339) (lf 860288694903832612) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 1062926485121630220) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416393367) (lf 13087719478) (lf 9003002008747719229510) (lf 12416393367)) (node (lf 35737953558569) (lf 116559910174766) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 14965833776) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 7674593222366639472676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826977) (lf 7822122127965194256400) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 138551351017536) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 129757338239036) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 91266444820518) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92369178460292) (lf 3539291) (lf 115454224400432) (lf 92369178460292)) (node (lf 1053944578863022218) (lf 1116976278525280280) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468941) (lf 945860934504169484) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991998988336) (lf 738667307924226060) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 1098979471933636664) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 7084369471799921393704) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995624981) (lf 1062954526426628132) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393785) (lf 8707854071681992327180) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550643867) (lf 13087801408) (lf 1062964968028962898) (lf 12550643867)) (node (lf 136902151184567) (lf 8855301946572114755638) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605901) (lf 129749620613168) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 945846087204601892) (lf 2056439) (lf 2056439))) (node (node (lf 10805813401) (lf 8855220860888101011472) (lf 10805813401) (lf 10805813401)) (node (lf 680003) (lf 16107044940) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 129755190755396) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 9002947947960004640806) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 909820588183748650) (lf 1204363)) (node (lf 15369281669) (lf 116557896908816) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575395639430) (lf 131955757547606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 1004418179181199434) (lf 16846266603) (lf 16846266603))) (node (node (lf 5167521805) (lf 3285391) (lf 1062963868517138480) (lf 5167521805)) (node (lf 7315169293) (lf 7084333436405832597532) (lf 7315169293) (lf 7315169293)) (node (lf 1712209) (lf 860288693830090772) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 765688909446594572) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 981891931620196380) (lf 1098993765584617532) (lf 86321931657349)) (node (lf 16443023509) (lf 1116985074618302504) (lf 16443023509) (lf 16443023509)) (node (lf 65426781003847) (lf 93464864096298) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980598971) (lf 7748461254658811691028) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 981902379597906006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 8855301948771138011194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 101161445654584) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 891802890871013412) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 9003074050948594499626) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 7084306412609045069848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233316286277107722) (lf 12818571332) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091621) (lf 1004423677276291154) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723143) (lf 3449251) (lf 891813885987225656) (lf 5301723143)) (node (lf 1071961176664260774) (lf 9297996768450533867548) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131955422773392) (lf 105013293416468) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104664576213) (lf 7453313345080875483148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 1080971124227833896) (lf 1098993765584617540) (lf 12282159251)) (node (lf 135802102669491) (lf 7822257252446690033710) (lf 135802102669491) (lf 135802102669491)) (node (lf 16644751572) (lf 1062954526829281322) (lf 16644751572) (lf 16644751572)) (node (lf 114852675792889672658288700) (lf 8117504222524730900500) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 1135043456478969976) (lf 778273) (lf 778273)) (node (lf 4362575901) (lf 1116998268757835840) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 14965833788) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 1098968476817358884) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10268844167) (lf 3162451) (lf 4563894320) (lf 10268844167)) (node (lf 11342766245) (lf 7084387477402337886232) (lf 11342766245) (lf 11342766245)) (node (lf 59929625469003) (lf 860288693293219852) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 129757338239080) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090458612408332) (lf 3473791) (lf 7748524324844804292664) (lf 10035389090458612408332)) (node (lf 7583703081) (lf 117658213859356) (lf 7583703081) (lf 7583703081)) (node (lf 120410819158163) (lf 90166329376804) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 990868890010025996) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 1135014320695902262) (lf 936859780147445834) (lf 12416393365)) (node (lf 66524279136297) (lf 131953073193006) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 111057050353712) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 6789167521225479897124) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 6420223621556246741008) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 954876376337989708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 122608834625604) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 7674674288259443916838) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885804043) (lf 3342685) (lf 134148203774000) (lf 2885804043)) (node (lf 3288686605) (lf 9298086838244058185752) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929465358) (lf 1004423672578670604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837136) (lf 7305649320498383061004) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12013723795) (lf 878297595049787416) (lf 115454224400444) (lf 12013723795)) (node (lf 16308953267) (lf 8855256902879259574312) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045637) (lf 105014500917286) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 7674584206371291693076) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627467) (lf 1335372) (lf 12550627467) (lf 12550627467)) (node (lf 12953526441) (lf 12214435894) (lf 12953526441) (lf 12953526441)) (node (lf 51132995575837) (lf 134155384815664) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 1098968476816900132) (lf 2023663) (lf 2023663))) (node (node (lf 12953329817) (lf 100065222246416) (lf 12953329817) (lf 12953329817)) (node (lf 5704884293) (lf 1135043453861691468) (lf 5704884293) (lf 5704884293)) (node (lf 16577781959) (lf 134148203995204) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 93462515286058) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155659) (lf 3326259) (lf 93465468076074) (lf 155659)) (node (lf 319523) (lf 864770298393133072) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 131955220676686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274537) (lf 945864786217418822) (lf 7047274537) (lf 7047274537))) (node (node (lf 11476770955) (lf 3228003) (lf 1062958370958917680) (lf 11476770955)) (node (lf 4093992973) (lf 117657945423896) (lf 4093992973) (lf 4093992973)) (node (lf 131405666967751) (lf 1062972117002059788) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663525072) (lf 9002749775282748817420) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 7748434236364146507923) (lf 756694358065217564) (lf 108858631045180) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 864783492532666408) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443416787) (lf 122606687125542) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 828743699055116308) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537051025429) (lf 963883583041880142) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622809) (lf 9298113876334496874550) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788972978204) (lf 122607492431922) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9445859000902036996286) (lf 828752498369429540) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 936842186350690346) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 138548129792016) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094341) (lf 138553095848026) (lf 7047094341) (lf 7047094341)) (node (lf 16846250187) (lf 1062960569982378058) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3506545) (lf 120953259130928) (lf 702640716170477700)) (node (lf 26941189349415) (lf 7084369465202851627036) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465169) (lf 122605479165972) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 76970377740300) (lf 2007157) (lf 2007157))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 909835981346619460) (lf 10537312389)) (node (lf 134152365310100) (lf 117659019165736) (lf 134152365310100) (lf 134152365310100)) (node (lf 14430134423) (lf 93464864260138) (lf 14430134423) (lf 14430134423)) (node (lf 16846119099) (lf 936830091722719252) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 14631329882) (lf 121506840682645) (lf 121506840682645)) (node (lf 855786745484361882) (lf 1135009369000869946) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 945860937456959544) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3260747) (lf 990889780730806320) (lf 2617434119)) (node (lf 26940786663461) (lf 6715398552731947221016) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 129755190755423) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 1098993770618060882) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892722831) (lf 3219847) (lf 1062950674377441336) (lf 13892722831)) (node (lf 4362477615) (lf 9150449837458353291292) (lf 4362477615) (lf 4362477615)) (node (lf 63228026216531) (lf 1098983322371915796) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 76970377838604) (lf 16980582645) (lf 16980582645))) (node (node (lf 7896026202252887867526) (lf 13087653934) (lf 1099008059235991620) (lf 7896026202252887867526)) (node (lf 135801968418967) (lf 105564793733166) (lf 135801968418967) (lf 135801968418967)) (node (lf 16644735128) (lf 105015708942384) (lf 16644735128) (lf 16644735128)) (node (lf 139105067180253) (lf 9003001981259928535060) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778263) (lf 83572547584016) (lf 778263) (lf 778263)) (node (lf 532543) (lf 8855392024062220468288) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 115461539381308) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 828753594659766310) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11342651525) (lf 3342675) (lf 120952453562416) (lf 11342651525)) (node (lf 7181033515) (lf 105563317338136) (lf 7181033515) (lf 7181033515)) (node (lf 44535388872717) (lf 891817738975625228) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 1099008066416705644) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 878297594512916496) (lf 909828286778523704) (lf 14027071633)) (node (lf 62126769446953) (lf 9150666010240467468316) (lf 62126769446953) (lf 62126769446953)) (node (lf 8043744303020015894674) (lf 1004413778584485924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 7748542315054057996300) (lf 16577880279) (lf 16577880279))) (node (node (lf 1515673) (lf 1116994973108994106) (lf 9003002010946742485066) (lf 1515673)) (node (lf 66524279021593) (lf 7084387493895012302902) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 115455096930352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 8707628904894762926116) (lf 909407) (lf 909407))) (node (node (lf 1318945) (lf 9150341744470226436112) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 981901273039798348) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 115455096930372) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 91266444918822) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 828755793951522858) (lf 1204357)) (node (lf 1368227) (lf 9150449830861283524624) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 117661971955796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032745) (lf 108858631249990) (lf 8121032745) (lf 8121032745))) (node (node (lf 11476885643) (lf 3178857) (lf 990902974870536240) (lf 11476885643)) (node (lf 3288637453) (lf 136349643374616) (lf 3288637453) (lf 3288637453)) (node (lf 131405532717199) (lf 860280997248581652) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 8707610877302113878028) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980732527781374738436) (lf 819744752848519196) (lf 990902974870536252) (lf 83418980732527781374738436)) (node (lf 16443187379) (lf 105564391079976) (lf 16443187379) (lf 16443187379)) (node (lf 134704470319253) (lf 1004423674323501094) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410315284664) (lf 945837291111579668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614182553) (lf 136351656640566) (lf 136901614182553) (lf 136901614182553)) (node (lf 139103053717661) (lf 990896933328093234) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067521) (lf 909817289648865316) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8707773023381373927466) (lf 4630618117)) (node (lf 100617059377319) (lf 7084252369413516525592) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 105012756471820) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194667) (lf 990906273606893648) (lf 7584194667) (lf 7584194667))) (node (node (lf 85771571798148) (lf 3277173) (lf 134148204068912) (lf 85771571798148)) (node (lf 91277957943850287122137102) (lf 9150404801462079504412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 1004413777510744084) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936103172250681444) (lf 990868890009862156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691192343) (lf 864783498371137576) (lf 1062960569982206020) (lf 3691192343)) (node (lf 30239992635415) (lf 9150666016837537234984) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 945860936517435434) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 945837291111743508) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8117288054694580748428) (lf 16107044931) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227823600260169882) (lf 119859250413626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 101162049855544) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 8707773020082839044132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3359055) (lf 891813885987192880) (lf 1368199)) (node (lf 57727649128487) (lf 9150368770466037219352) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 860277698176778252) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 1062970465587028060) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3441021) (lf 945857082321043512) (lf 13892706439)) (node (lf 26941189333009) (lf 1080949679992700956) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438002440724053245970) (lf 105014366699556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549861) (lf 945832893065166860) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261038684137005078) (lf 927848737836482614) (lf 936857581124190278) (lf 1261038684137005078)) (node (lf 9076653869361651826838) (lf 11677564974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 14965768240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 747687702123823140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 6420169578360718196752) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 119859653066816) (lf 1581247) (lf 1581247)) (node (lf 1597603) (lf 12818645052) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 936839987327270950) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92368641507460) (lf 3391835) (lf 108856349327408) (lf 92368641507460)) (node (lf 837765199679471754) (lf 954846689524023320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468997) (lf 1004413776973873164) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129454063665) (lf 7674512144379207122956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 10939924496) (lf 945857083797553208) (lf 5570207763)) (node (lf 63225878470707) (lf 95668786282536) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 1004423674189283364) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 8117504218126684389388) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 927847087293972544) (lf 1098992666073170000) (lf 6107389979)) (node (lf 12416639129) (lf 864791189114060854) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 6980100144) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105583) (lf 90164517273636) (lf 2105583) (lf 2105583))) (node (node (lf 2214797329) (lf 7084333429808762830864) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 14362001484) (lf 565315) (lf 565315)) (node (lf 134156258156708) (lf 122610311200836) (lf 134156258156708) (lf 134156258156708)) (node (lf 3260711) (lf 909818391173873702) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 8707691958588081111082) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1080943082922934288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575865442498) (lf 136353669906516) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 1062972120894373958) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3342697) (lf 945870276460675120) (lf 1155085)) (node (lf 7315267597) (lf 756690504405811228) (lf 7315267597) (lf 7315267597)) (node (lf 8781650092566125297806) (lf 122605479002132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 765688907030675468) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 927848736091652124) (lf 990906273405468732) (lf 86321931657363)) (node (lf 12416491669) (lf 954855485617045544) (lf 12416491669) (lf 12416491669)) (node (lf 134705007206549) (lf 1062940778773078054) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599027) (lf 828743699323617300) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 14228676692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 32439015923739) (lf 864793388137316410) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944732) (lf 1062947375842844722) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 90166933291044) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155205) (lf 3162439) (lf 9002947950159027896362) (lf 1155205)) (node (lf 127005875314855) (lf 9150287705672744402968) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385855918146) (lf 105015306608690) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389501005) (lf 1098992671106433104) (lf 8389501005) (lf 8389501005))) (node (node (lf 3154239499) (lf 3375481) (lf 936846586007912498) (lf 3154239499)) (node (lf 131403384971407) (lf 7822257242551085383708) (lf 131403384971407) (lf 131403384971407)) (node (lf 16107839694) (lf 1004418175557320724) (lf 16107839694) (lf 16107839694)) (node (lf 13724936103172250566740) (lf 801717703512834060) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268893319) (lf 11275624488) (lf 1062963868517138500) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 100067235512366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150809) (lf 105014769811498) (lf 14430150809) (lf 14430150809)) (node (lf 68727329235005) (lf 7748542319452104507412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990879889489035404) (lf 16912769148) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094124061) (lf 954868679756578880) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 1098983324787834936) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 945846088681275428) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 101162049536048) (lf 11208417415)) (node (lf 57728185999397) (lf 8855256894083166552088) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688581) (lf 860280996711710732) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 129749620686911) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398541) (lf 3383707) (lf 1098979471933341752) (lf 44533509398541)) (node (lf 62125695688721) (lf 8855392004271011168284) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092925651) (lf 105014366797860) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 1098955282677465100) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253527) (lf 1080971125167358006) (lf 1062958370959196230) (lf 1253527)) (node (lf 35737953558553) (lf 9150539919346505515054) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 108864469516336) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606910172) (lf 747687705076613156) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 85771570872336) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 134153237332028) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 1098969576328527910) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1138699) (lf 3178845) (lf 120952453627952) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1134990677303197720) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114897932) (lf 945832893937762316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991730552880) (lf 6789140486433576091660) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403094675) (lf 734172511369134104) (lf 108856349327420) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 819747496258879528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158341) (lf 1062972118612672548) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 1062926485121990668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 1080971125838446656) (lf 9003074078436385194076) (lf 14698127515)) (node (lf 101717107875993) (lf 9150449851752004452406) (lf 101717107875993) (lf 101717107875993)) (node (lf 51133398229021) (lf 129757338239024) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 990882084149395492) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 9150368766067990708240) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 16643981388) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 129749620613188) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 9003001991155533185062) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 936842186350624810) (lf 1335435)) (node (lf 1026913085091496068) (lf 117657408552976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 136353804124246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 990902975072010314) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167620109) (lf 3375473) (lf 1098992666072973360) (lf 5167620109)) (node (lf 7315365901) (lf 783712102170083356) (lf 7315365901) (lf 7315365901)) (node (lf 5436465229) (lf 105013293056020) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 8707628891700623392780) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537345173) (lf 10940022812) (lf 120953259130940) (lf 10537345173)) (node (lf 101167016476820) (lf 113260972589096) (lf 101167016476820) (lf 101167016476820)) (node (lf 12618104422856248672278) (lf 860285396771553322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 8117396136133673811988) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 14362632278) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 9150449853951027707962) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 122607895085112) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 909817289648930852) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 97860561813552) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 756688305382555672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 115461539487826) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 115461539561554) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301985295) (lf 3473785) (lf 936849882932019256) (lf 5301985295)) (node (lf 1071961176664260750) (lf 864776895462899740) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955422773392) (lf 81370840555540) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980549875) (lf 7674674273965792755724) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642899) (lf 1116999921246863400) (lf 1062970465587003460) (lf 14429642899)) (node (lf 101717107859607) (lf 102266258800686) (lf 101717107859607) (lf 101717107859607)) (node (lf 14363033752) (lf 1062972119015325738) (lf 14363033752) (lf 14363033752)) (node (lf 114852675792889672121417788) (lf 936830093333495828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 6198790635077291409424) (lf 221207) (lf 221207)) (node (lf 8389140541) (lf 1135012667535753280) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 108864469516348) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 9003074047650059616292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11342585991) (lf 3195219) (lf 108856349261872) (lf 11342585991)) (node (lf 12416524455) (lf 8043618169236979400728) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 105012756185100) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 134153237332072) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 3506559) (lf 891813888269008952) (lf 9731956877)) (node (lf 4362477585) (lf 119857237147676) (lf 4362477585) (lf 4362477585)) (node (lf 133604958691475) (lf 122606552907812) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130803) (lf 1062926485121695756) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253525) (lf 864793393975787578) (lf 8707800062571324244042) (lf 1253525)) (node (lf 66524279136281) (lf 136351119769646) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 114354578513968) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 765702100633337892) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 7084306408210998558736) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 963883575726948428) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 111057050353732) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 828753597881057318) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033517067) (lf 3318163) (lf 936857579513495600) (lf 5033517067)) (node (lf 7315267627) (lf 8043735262827291246616) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929432590) (lf 76972794044428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541484) (lf 7453223273088327909388) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 819744752580083736) (lf 6979878972) (lf 14161207443)) (node (lf 12550824083) (lf 9150404808059149271080) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 1004400584578973734) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872496543863466164280) (lf 7748371182666264117268) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111115) (lf 1597516) (lf 14698111115) (lf 14698111115)) (node (lf 12953526425) (lf 1116992771199696950) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 860288695843356722) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 7674647265562168016932) (lf 2023647) (lf 2023647))) (node (node (lf 12953329809) (lf 9150404794865009737744) (lf 12953329809) (lf 12953329809)) (node (lf 6778626117) (lf 7896161339924160348238) (lf 6778626117) (lf 6778626117)) (node (lf 16577781927) (lf 134155384815684) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 93463052156970) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 1062942977795948586) (lf 77978150488493595035746308)) (node (lf 352291) (lf 7600923328666862616592) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 136353267253326) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 1004418178912763974) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624254603) (lf 3260771) (lf 1098987168514752560) (lf 13624254603)) (node (lf 7315365931) (lf 119856968712216) (lf 7315365931) (lf 7315365931)) (node (lf 114912858267791) (lf 1098983321835044876) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 6272640659568023879692) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 878294296783290396) (lf 1062958370958917692) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14295916693) (lf 1004411579695415334) (lf 14295916693) (lf 14295916693)) (node (lf 17249018101) (lf 81367887380500) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129237069845) (lf 13825761358) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115288604825) (lf 117659958689846) (lf 106115288604825) (lf 106115288604825)) (node (lf 139103053766869) (lf 1004411580500721714) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 8707691955289546227748) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1062942977796112426) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 9150666003643397701648) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 180325276237892) (lf 136355548954736) (lf 180325276237892) (lf 180325276237892)) (node (lf 16846250155) (lf 1098989372571549770) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174300680324) (lf 3539313) (lf 1062970465587003440) (lf 79174300680324)) (node (lf 25841409253391) (lf 819740899189112860) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 891817739512496148) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 891789696731316236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295474325) (lf 1135014318951071772) (lf 936859778536783940) (lf 14295474325)) (node (lf 134152767963284) (lf 119858042454056) (lf 134152767963284) (lf 134152767963284)) (node (lf 16577650887) (lf 122606955561002) (lf 16577650887) (lf 16577650887)) (node (lf 9298289549712696230074) (lf 81370840268820) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 1135026963804553306) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078634) (lf 116560715481146) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843877) (lf 1004418177973239864) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 8707755005684329529380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 97863514603568) (lf 4765048839)) (node (lf 31338833174565) (lf 7084333434206809341976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 860268902083624972) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168868) (lf 1099000918718709842) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11745222795) (lf 3375485) (lf 891813885987291192) (lf 11745222795)) (node (lf 3288719377) (lf 9298023790048298139676) (lf 3288719377) (lf 3288719377)) (node (lf 50033618214931) (lf 1099000914557960212) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 891789696731414540) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 1116999921649516590) (lf 7674755370644922777670) (lf 1253401)) (node (lf 7010591510958326464662) (lf 8855301942174068244526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 122607894986800) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 1062930883168501780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778255) (lf 8855121781696298680336) (lf 778255) (lf 778255)) (node (lf 516155) (lf 9150539929242110165056) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 120959097602108) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 91263492030502) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11342651537) (lf 3359063) (lf 6979813424) (lf 11342651537)) (node (lf 102816082649227) (lf 8855301930079440338968) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625501773) (lf 891789698409218060) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722695761) (lf 666609713886167052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233932) (lf 819744752043212816) (lf 7748569360841078079544) (lf 936836693155233932)) (node (lf 62125695639569) (lf 9298275991627431346204) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929188018558074372242) (lf 936838888822538276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 8117477196528920117260) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 9003074068540780544074) (lf 1269787)) (node (lf 11511308765289750265880) (lf 7822257256844736544822) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029609626) (lf 120959097602096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 801730896981262372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 9297915697060171284496) (lf 2214830105) (lf 2214830105)) (node (lf 140750441922720) (lf 14227767372) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443613413) (lf 122609640030276) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 1062940778772791334) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 828755794488393770) (lf 1335429)) (node (lf 1400995) (lf 9298023783451228373008) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 119860995244116) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 122608834904134) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624369291) (lf 3211625) (lf 111057654333488) (lf 13624369291)) (node (lf 7315267621) (lf 138548666662936) (lf 7315267621) (lf 7315267621)) (node (lf 131405532684431) (lf 1004396185324437524) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 765688905688498188) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981044251920580612) (lf 878301993364799516) (lf 111057654333500) (lf 10182981044251920580612)) (node (lf 12013838485) (lf 8855301938875533361192) (lf 12013838485) (lf 12013838485)) (node (lf 16443482325) (lf 91266445205542) (lf 16443482325) (lf 16443482325)) (node (lf 8389615707) (lf 990873288056373268) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 14227767331) (lf 51131384569877) (lf 51131384569877)) (node (lf 9150449853405433495704) (lf 138550679928886) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 138553297944788) (lf 1004423675128807474) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658034801) (lf 936838887815741476) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 8117504234619358806058) (lf 2483200005)) (node (lf 96218610196615) (lf 702645109854011416) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829174317131) (lf 105013293342740) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930637) (lf 114356189388880) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3309941) (lf 1099008059235991600) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 9297978754052024352796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965201) (lf 936853735786283028) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681428) (lf 76972793659404) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5838675991) (lf 878307491728326696) (lf 1098989367538040900) (lf 5838675991)) (node (lf 65424633258023) (lf 9298239969427482083368) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 1004418177033715754) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558077) (lf 990873288056537108) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 990879889489084564) (lf 16107724912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575931) (lf 131953878499386) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 122607895380024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 8117504231320823922724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 3408207) (lf 909828284765110320) (lf 1630343)) (node (lf 57728185999399) (lf 7084369463003828371480) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132727140427) (lf 738667311078342668) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449731119) (lf 1062972122370768988) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3506557) (lf 990893079265837112) (lf 13892968591)) (node (lf 62125695688745) (lf 1134992876326453276) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020455122562727954) (lf 90166329212964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549845) (lf 990868890009960460) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893333) (lf 981891933365026870) (lf 8707800060372300988486) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 1080959575597350958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 12818350128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 747687702660694052) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 6715317483540607893520) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 131954281152576) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 14966128700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 945847186716229670) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92369178378372) (lf 3440987) (lf 111055641018416) (lf 92369178378372)) (node (lf 1053944579064422562) (lf 981868287690899480) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458639373) (lf 936853735249412108) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279995991999184976) (lf 6125057699778824273932) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3422773267) (lf 13087408144) (lf 9002956965054864048184) (lf 3422773267)) (node (lf 11289668611578869858322) (lf 8855220874082240544808) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995625029) (lf 105014367158308) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 936825695286984716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 12886237248) (lf 8707854110164899299410) (lf 10537361555)) (node (lf 16711622839) (lf 7822284278442500816950) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 14966128688) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 891802890870849572) (lf 2105567) (lf 2105567))) (node (node (lf 4362346521) (lf 783705505100316688) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 14630469708) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 6980100164) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 936839988938145830) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 93463052255274) (lf 1335431)) (node (lf 11342749829) (lf 113259361976336) (lf 11342749829) (lf 11342749829)) (node (lf 963883583311200390) (lf 138552693194836) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3178861) (lf 990906273405468720) (lf 1946296333)) (node (lf 4093943821) (lf 92369446043676) (lf 4093943821) (lf 4093943821)) (node (lf 8781650092566125265038) (lf 860285395295158292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 7305676342096147333132) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 963877533110681628) (lf 114356189265980) (lf 10268876947)) (node (lf 16443187365) (lf 11274911784) (lf 16443187365) (lf 16443187365)) (node (lf 1098999269653364884) (lf 1099000915765919782) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599019) (lf 828743699860488212) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 1080980471888609364) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 67623924949035) (lf 7822284280641524072506) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297895580) (lf 105015708975160) (lf 138553297895580) (lf 138553297895580)) (node (lf 17249050865) (lf 1062939679261163556) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1220741) (lf 3211591) (lf 9003001993354556440618) (lf 1220741)) (node (lf 100617059360903) (lf 6420223625954293252120) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 105015709261880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630988) (lf 990907379560972370) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301723147) (lf 3408249) (lf 9003001997752602951730) (lf 5301723147)) (node (lf 131403384938639) (lf 102265050841116) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027440272) (lf 990873288258060308) (lf 14027440272) (lf 14027440272)) (node (lf 139104933028083) (lf 828739301277106188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282175639) (lf 13087604776) (lf 1098992666072973380) (lf 12282175639)) (node (lf 101717107957927) (lf 9150404811357684154414) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711868569) (lf 93465468461098) (lf 16711868569) (lf 16711868569)) (node (lf 68726792364093) (lf 8117477200926966628372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270363) (lf 16913031292) (lf 270363) (lf 270363)) (node (lf 8389107771) (lf 12885524544) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 12818350140) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 8707854084876131860516) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 1062950674377408560) (lf 13355901063)) (node (lf 57728186064937) (lf 9150404799263056248856) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710789) (lf 105012756086796) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 129755190755432) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072140) (lf 3408255) (lf 7453376419664914595896) (lf 82209907429036952849072140)) (node (lf 4362477609) (lf 9150539909450900865052) (lf 4362477609) (lf 4362477609)) (node (lf 118211795902611) (lf 122606552842276) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 909804095509397516) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 1116999922186387510) (lf 1098987168515031110) (lf 10805780629)) (node (lf 66524816023607) (lf 8043744282121173909550) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 108858027065392) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054703836) (lf 8707610890496253411364) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269903) (lf 8855139796094808195088) (lf 1269903) (lf 1269903)) (node (lf 35738222010417) (lf 9298239982621621616704) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 134155384815676) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 828753594928267302) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885787659) (lf 3244381) (lf 6979878960) (lf 2885787659)) (node (lf 3288686629) (lf 7822347312344609701912) (lf 3288686629) (lf 3288686629)) (node (lf 1695823) (lf 990896930777956364) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 738667308729532428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 111055641018428) (lf 12013707411)) (node (lf 12550856883) (lf 7822239234749645635624) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 1098983323445657636) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515496) (lf 9003074034455920082956) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550627475) (lf 1135012670153392192) (lf 1099008059235991656) (lf 12550627475)) (node (lf 136901614297257) (lf 9298023804341949300790) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605853) (lf 134153237332016) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 90166933192740) (lf 2056415) (lf 2056415))) (node (node (lf 12953329821) (lf 9297942718657935556624) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 16912449612) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 129757338239044) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 1062940778773151782) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 93465468174378) (lf 1597579)) (node (lf 1368103) (lf 119856431841296) (lf 1368103) (lf 1368103)) (node (lf 5436399685) (lf 138552827412566) (lf 5436399685) (lf 5436399685)) (node (lf 15906726059) (lf 1004423676739420234) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 3441009) (lf 990907372917112880) (lf 86321394720907)) (node (lf 11068532865974057385996) (lf 95667980976156) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 62127843434573) (lf 122605479100436) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315699) (lf 9002776796880513089548) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525703317) (lf 13087506460) (lf 129749620686908) (lf 117108525703317)) (node (lf 134152768077988) (lf 8855364989270316662824) (lf 134152768077988) (lf 134152768077988)) (node (lf 12618104422856248573974) (lf 860288695306485802) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 828743702276407316) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 14362894422) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109995) (lf 9298023806540972556346) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 936838887815807012) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074183301) (lf 3490121) (lf 97861098684464) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 92369177608216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 120959097626716) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 115455701016658) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956875) (lf 3506553) (lf 945857082320977976) (lf 9731956875)) (node (lf 1071961176664227982) (lf 7822284264148849655836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16107839632) (lf 122605479460884) (lf 16107839632) (lf 16107839632)) (node (lf 16443662549) (lf 8117396131735627300876) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 1134999476013858856) (lf 1098999263142838340) (lf 12282159239)) (node (lf 135802102669479) (lf 9297996778346138517550) (lf 135802102669479) (lf 135802102669479)) (node (lf 136353804877976) (lf 1098983323848310826) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792886373586534460) (lf 8707800032884510294036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221199) (lf 6420151563962208682000) (lf 221199) (lf 221199)) (node (lf 68723839311901) (lf 113262583201856) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 122608834625596) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 765703200144965670) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11342651527) (lf 3227987) (lf 111055640952880) (lf 11342651527)) (node (lf 12416524453) (lf 9150422813661565763608) (lf 12416524453) (lf 12416524453)) (node (lf 59928551710733) (lf 105012756250636) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 134148204068959) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 3539327) (lf 9002902921859335503928) (lf 14026940559)) (node (lf 7583834161) (lf 131951865233436) (lf 7583834161) (lf 7583834161)) (node (lf 133605361377491) (lf 891817740586237988) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 7674737324360576057356) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393365) (lf 102265520750650) (lf 8117513259410799607882) (lf 12416393365)) (node (lf 35737953443865) (lf 138550143057966) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 114362027737136) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007711) (lf 765702101170208804) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 756683907336044560) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268019740704) (lf 13825065036) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693605) (lf 122609103093828) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 8707691956389057855526) (lf 3178789) (lf 3178789)))) (node (node (node (lf 80396297311661228071944203) (lf 3514795) (lf 945864778902454320) (lf 80396297311661228071944203)) (node (lf 4093992997) (lf 116558433779736) (lf 4093992997) (lf 4093992997)) (node (lf 114912858300615) (lf 122604942589964) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507124990160) (lf 7674584201973245181964) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013756563) (lf 878301993096364056) (lf 129749620391996) (lf 12013756563)) (node (lf 16308986035) (lf 7084387486198430908456) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045589) (lf 1004403883113906214) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259417144) (lf 738671709728833556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698373275) (lf 131954482479180) (lf 14698373275) (lf 14698373275)) (node (lf 16711688377) (lf 113261912113206) (lf 16711688377) (lf 16711688377)) (node (lf 68725718491165) (lf 105015306321970) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 828752495416639524) (lf 2023615) (lf 2023615))) (node (node (lf 864779649611399312) (lf 9297978747454954586128) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 5167947781) (lf 116562057658446) (lf 5167947781) (lf 5167947781)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 891806189405732906) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p32893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1c8eb51dd87ee47728d2c3d32349465e2c5919685770f4c15d42c187a60b0224cc5a5093109b6107826c84e3083c138426f841e09ba2b0c5a10ac1112e1fb844a888b0fdc222444387ee110a249c5a5092512462d28490892f169424b434987a20d221a6c3d106990d3e1e8834e89c70fe427143ad879e0eb21d3c3cf074d0e961e783a4847f083411f4241841a0902139c20f04e513ae1fc84ea89cb0fe4272423b841a08ea20dc3f5083514c62d18530868f0f441a3434b87a20d2a183c211060d09d61078274883b0fd420e441987ea106220ac3f50829105e1fa8416888f0fdc223444987ee1122274c3f909d10f8e1e683e287c30f341f045698b4215a22b2c5a10ac9158e2d085628acf16842b3525587ea4952925c379249548ae2f491e6a4230fe49154afd841e48422e6c5cd15f949a60fb91f690830f4442052678cae1a0a3e3c8bb0f8d0af611d823f0bf20af23eac7d5039121ae43f886a901322ec40452658cae19f2931c173035549860fb83e6a4bf07ec1f3525d8f8222ba92dc5fd0e19496631c863b0b9d495e0be8072856f1e1415b81e2a4ab01642ff841ca4a7084438d8715060d494606580c70049493e00885b7015949362df80190479492e1e886e3026e0d2a924cf0f20ca062c756524785b20b6c50552458e32162c3a944e787f2139a921c3d301864692920c20b007248b42d880aca27313e489c523f82fa02fc0f147d1904e1f4291ec71b074d48ee2d1853a95e7194c32885ce949f0f4409b8346917322ec45c4a39949e2bcc51d835714712bce1b1835d15e5293e1b2835b06c2293a88dc45708e23baa52bcf45227e13dc8b844e78d42139a521ca5714852ae65ce8ac5075e2ae2794cf29223613dc88050a3a0f63c4c27b90a289cf040c273523987ee18a42e74afd8b7e006411f43a9879e0ea2534c039009a01a252bca5706be0d5457e4a5796220d645ba4a4394ae290c1a98a68a46f03e42745235802200640345233a45248b2918c5a30a7d48be183802504ce05ec1d5522d809a08fa915c5a10b46138a914c5fd0bf21e12179c20905e52e761da83bb1739489e149829d1ce548961fc80f909cd488e38d83a8a3ab1e5c8ea43e58f320f92910c3f909cd487e01b815d00dd48761a68137243704fc0375219879a07ec1f2521781620ab21d5c3cf075548561e7871b0755484e0b981b0a42318a40488272857f0f4c15f520f879a07dc1f0520da41a3a74749827d1da53a768bd82791d3948367478ea3050e3ac2867c291219d482e15d92098cbe196c2e74ef3a412482c76d84571de5482e904920b08aa3b72905c45b24133ba4773846d1dad481e234846508a644aa902c45d08b244f2901c02d24031774202483190fa20c23e0c87d0f8147fe1b286b0a3fb0fb4237818d236e474c8fdc8330f8720643e147278b6616d439351938bfe464a8fcc0c301cd47de3cc83e6a3eb1e341ed51f383fa0f9a8f8c21d0f2a1e128f7c3f50b4a168c20e47fd91861ff28f6c6310c662fda172c2cf05ca27b28f5c10309d50cce1e48332a3d30cdc8c951e7807a02b28f2c0870889478e2d18141004a05bc0f147f391aa1fca3e6c8cb0f99087638b87150b9d02b6105821c815302a400580ac847b083411e51dd810e111a8c9c20d23250fa684d845721110dce1e6879d06e60fa289ad1e3226a477489351e3a3c6116422b8ef0a3c745742388ee2a3c30f341f451df82d6153a8eec45f08ae3b6224ac5a5019e12528edc0870891476601d80f30049475e389816d073147563288784836b16841e787250f0906ce0d981cb0369474e28080eb022147461af835916d9473e2ec8214a39b02342e085bf0b7609d40bb8024a397038c05251c984061f7c10a51c78e361e12433c86711aa1f128e2c5b70b6210628e1c183022147060a3810ea37f028c0ce81a303c546f607180a6913322cc44c51bb81c2028a8dcc7330d65210637681430695055e42088c31051053e0ab814f03c546de2f080310a0210128dac4f901da04428d9c11123631f8c3dfc89b0f7d46be09786d5235b053437f91ab8f9221fc45f51a98caa1a028d3c1cf039a0afc3bd834ca34b195c15f51a3879204b436b83350dfe1a1640388d5116901ce38c856480e301cc004807081eb0fdc07a467f8cfe1db434240f58c52024422340f381ea03cc0f151a18ffa230c45444958cc212528cfc3d305791d662d2866109311d5e3ab87690eb146762d28494a33704cc0f151998ece19d446988d5113920d646188408f4b1e9441a488f88b641d2430c13903c51eae3d588608f4f1e9c44748018f56200241bc7a7106d225e42188b310bd1fae3f588c50ffd211e42088c3112d1fa646287ea85730f4c15c47af8f5e211a323c8c30fd1050609e81410049190e32385b30c8504d609f813b004904ce09a813300490f9e1e683e6a32f1c640ba8564a32b02c416880d8a327016411f43dd878a0f728c8c05d00c600928c7d18d1d1e0a6c803518d851e0a3413b8e9ca1c739cc7bc82891eb1433e14a827b2041432686490cf08b2438a864c45d08de43228c5c1cf03ae06c28c4c7710ed205cc1d45187a30e19ac3339066a30f41a4336911ea307460c8c2c4a909462f7a8c1cbf3230312ac24e8a16a2ff1dc43b7917d80a201540f1517b853a0a4c1438e8ea2f30a1c14982991eb1) (ReplayFast.packedGroup 6 0x18c488f530d8e1e4c329abc1430a614d5636a86faa6a716ec139535182de06aa9a7cef311b244ac238916281fb040407e81e2a69b134c2a1534b893212d29a4c12703554d1e0d8921302e209ca9a2c03702514d0e005801300dd4d068cf82b90eda197c8f0837b06d248b299fc3cf02e6078a99ec17307554cee3b48682a60309c432c9300a67319840678496a66f0a0466653359ed63a8c1408ffaa63304c498c533387360f7440a881ca6630214997c61f04e14cb601a80a2a63b198498e532b857207741a753298e1e1cf2993cae10afe2fd2992c03700d54c8e2758516a643494415f531f87f20fdc2b1531d819e0afa98dc173035d4c6636d8332a62f125457e9246a5774aec428531582f2078a989c7690eda159c988c1d723394c261b891e10ed61db4984529f82d21c4494f8196a61f1f4439d530d82d61532985c1d70acd22063d38880a60f08b415d82b90ef64c1a984c22d057e4c1e0ee834ca48f033c923482b8f4e20aa93ad27507bd4b5e1e792d6a60b00dc981d21700494c06314919ca5ff03ec01252fd82fe0ea21f4c3e920e14bee2d98270832704240c952f987ba065c3e78822846f08dc1808024a5ef1e7c8f952f582de05c48c852f38142478a978c16f02e20092977c17703c54bb6096814ca5d707f48fb52a5875e4a92427c86d109d4ba6305922ea5cf05cc90a52e58ed61dcc3aa52e38f1a0ef495252e19d5a3a9422a8ea8a5bf098c7fd52dd88b241e296dc6e50f094b66216847b8c9e11ea96bc71f07524b5634d8784a5a707dc968c79f07cd4b3e3d387e08fb31db415f47af8f5e1f62966d2cd08de117483752cda0ea116484652cb82d20ec40cb52c98eea0eaa963c1690e220e6a962c61f04dd4b0e1468e9890c3168c43052c18f3e1a0a95fc8ad10394a960f882dd01364a9208ac11b022a009295ec5890a754aee434851ea5431e4c95052b985720afc32d82728f6f1f1c3db52b78fce20ca2a7c713085a153a95ac3db24eb49d40a652b3826a0d32958c0bd08f94abe3928568a55b07ec1c391e0a55704dc1a552a99cfe3a6413b8eaaa54f0b4405892a587ba1ee406b52a38e3e05dc18283aca5434a2c93b86728fab1f343ea529f8e7a1f463e888d0a53b04dc1a6529b809a08f294cc16500e14a5e3dc83dca52b05d42b352938bfe106a948c1f3023e06b2947c17f0e4a159a946c10903291f2e3e58872a51707ac944c79307b91ee63dc8822a50f030c8cf5285818649b2941c8a10ce94a0683a84651d5949fe01a927d810e02aa93dc4631d4949e638c8566a4ef209445352758f92208a8a3c42d0812451a939c409085149c63229264a4df485c0365205a40a0362936c657233d491e330919e855b193c156523f818601b2919c6450cf948be06c92050ce9489e3d5882ea43b07dc8f052178092012c0f1520b8f5a1f62444c1c9111148163dd88a6a407195424b52018146004c03451fd913616ba8fac6550d05477e27a8f08a3ab3abc85582892009474e32b82baa39f22b439f51bf842248ba15bc3d3056d469e01d91be857b083415e51a387a248728cac3d324153a76106923294870a4474e4a398bc646e246fc35d2345237616b924691b7168491f48d988be481246bc4712405235638b91d491970a6491348c98796485a462ca3914850b9617382e491870f148fa48bb87da4802459c03123f9228e2cd91de90ff07448d3487d8406473a438c03123a50bbe10482ee87bf0f141ef42ab87960aaa21ec3f10879209e0f89194866b0f2419a422b840a08aa113c205044d08a61028228855b0f2c156443987e210e2198c3c906610abe1e582ae85530f2c15442158406085217ac20905e90bc610482f087b70f141ed43d9878a0f62202c3ed080913361f984cc881b0fbc20644c987e61322268c3f309a1132e1f984ca8a9f166c2a7447b8b3e11ea3e9c8270fa520964138824902f209c40b47cb904e1f2a3ddc8270f75072643f81c88f9f21fc3e7484b90fe212a429c87f10a520fe43f88708f7321fc3dc481990fe20fa3e4c87f0f91001e40c80068fcf20643f34805903220123d6c87d0f59216643e885890c721f4431407f914601fa450c8a3114120f6451883c8ff3228c3fc4869917621a241dc8bb107522b646588c890db232c43648499196212240ac8cb10291fc646587f0910b235444247b191aa1ec2426c8d51099204e46a8812900f2354403489b913622b243cc89b10f1203e44d880e90ef22cc43b48439166210a42bc8c510ad1f7646187dc8f47230c3d1485b9186216a3b3c8db0ecd234e46f87669117235c3b3488991ba1d9a443c8d90ecd221646987668b5f221c2d74883910a16ba440c8830b5d1f7644085ae8fb7222c2d747d9911216ba0e4c7db03911f5e3ec81c88fa71f740e447b38fae07223d8c7d3039101fe3d9807e800f1ec400347ad8f5a001a3d4c7a9000d1e8e3d1800687330f1c1cc439b878e0e6a2a8c59b0aa115362cd854c8a3b167428e451f8b3a147a23ec59f08f910de1f8843688770fc421d443587e210d2267c3f3099d495e2d09256a483096c920523d879e48f2039c5a100e529a612d8a6887cb0f341f2522d841a48b291cc20f2471488e1e79222a46f0fe491b51e98bfe47a2935c1fd23f147961fb91e4a3d71a848f551db87ee476a8dbc3ed236d471602791c4a3af)) (q (ReplayFast.packedGroup 6 0x1f9c10a8245048e351230ad3f50b6a170c3438313275a18546398c8718ba13d43598a390e5219146404615a7ea170c34380f706264eb401d861518ca31ac3598c9b1a421cd44518d30993709fc637c2771a9129161ab8363148931ae6ea827f1a7d31961e783d327b9228e0d4851102ba04a230ac03b09da185472284ef27ce394230ac4ed007613d427d93e71c6d10c610993ad19be09249fe803308620c4c9fa8687061621f43f1889b0c2a228a62dc4f50d61228e6398c871146316a30ac4250ee21dfc3868cdf043e098430a48a389ea1f2e37a86b08c2b0f441e6861501c6368c0ae88c48c2b05740384431a7fa337c10993ad043e0f3c1e884311962311c30a84f5198a1a5c183800d0f95185666f8213043e0f3c1e880350c2a331434b83070f97005418684251c6a32ba30ad3ad19621a2401a803319be092443e87e311361ac421284210dea32bc6538c9b01c6013c0b2806a88634ff401983ed19be17cc12493ad040a0f3c1e8887d0fbe1f943f187c11062226c30a8501236e10942108c65086238ac702803501c6013c035814702ca043c6d280e90dea0c1c34386b08863216c0768689236a043c3ee84cd099e1ac435981e7025e10c4387857511461bd43e5814c98cb216c66f820518e631bc63280ed0d12013c3ee84cd099e1464218841708fe31aa30ac03319be092443e87e50f82084c9d6821f079e0f4430a8c73190e03b427b8697021e0c1c0a3800d002a0c3471346158066337c124887d0fca1f0430a8cfb275a0f3c1e88d2d1a7e03b427b869702220c1c0c18425001a006c05280e31a5518560198cdf049221f410993ad0c2a3554722800d002a0c3466f821f084a38ac71ac0e304c201b230ac7e50f82337c2f983cf07a203b427b810f0222051c0c184250c2a0c1c006801b014a38d4186940e9c6b038c71a540f802a003466f821f1c4f098403746158d0e1a5c1f68cdf040a1f7c42d87dd099e185430b85471cc64f1471353fd98be33ec9fe540da7fa502e1e783d30c3e4f72a04c5490875501e16382dd168d501602693eea8071a54910540181da043a9ffc5c304e94f2628785449aab0f3c1e893ad060e1a5c7224cf98de21ac266fccf91aaa337a708c5052441355612d939299bf33e47088cdf1aaa35ac9d382771a6936f62dd863c9aab33e466f8d551a9e0a2c6db4d55a79210846de8d54a7fb348c13f8db6a7f7179c36985c30c794fe62d893f78b7619029fac3cf07a24fce07b8306a7e3038c9f7c03702ba01aa9f6d1ab0295337e9e48cd919be33ba9f5c35317054fa630e91dca7cf05749f2c1a902514f8e2f3874d0da54f862dd86449b7b0a2c6de52cf8d2a03e428692209caf4b3c3074e119c22395c67753dd810a09d29edc009014d395e72b828f1ad538469ed8e111be60a3c6a74e11a7924f742108e10a7bb0f441e9804d048216ec9ee53df884235529eec3cf07a60a3c141826f1a314f6e9e48cd919bf108466f53d9879e0f4c9ebc629012209d29eac7c102214f4e53993cfa79e2df29e8c5bb088d4f3e1aa835d17754f362f18214938327041ab89c2a797218c3f253c987a20f4c9e3c5ff00b209029e2c61d23b54f0e035801301494f060d480aaa77f04742a253bd88fe03d29ddc5212773013c20d53b789da15129dac5210a794ece2878596a7631ca42cb53af8d2a1b4a9d6c3cf07a24eae08186a1060d4ea630e863c96e72f541ae8b729a270d5416282dd13ea019c5264d01941a0b1c5a44cfb879e0f4c9d04cf999f6340468993a704f233e29d3c3cf07a64b12689cd010526344a8ffc68b01d64e9c17988030ffa1f0445491ff021d4e9e1ac835b274b043c92e86b0a7470e4c17a539ba73608529d0c08504d946c6017810f236208529cfc52124494e7634780f109994e6e358939991361f8a9cbc68b0d614e5634a9236a7270f441e99391809a08ea901c4b324054e3e1e3871111094e36403881a89c316f420c84e0a717083c10682ba89c3138429853898f3e4ab29c3c79b0cf94b5634f92d4a70b1c4439e4197813207a40cb53838d761b2c90453818c9a12bc16a8674a6ff187c31e447b817a11ea9bec76b0ef619f29bdc6d5025e147a9bcc1fb07c14dde0bf87250ac9030605f80c100494dd60b8816f26e7018402d80248f731ee41ef53538db604c419a438983fa0e249a953418782098c96348df83fa030c46f9340955704bc36a851c91bf07f406188df26ca4d7c9b68369079a0f9c2e68085041e00d4026922d155600942dd817704e54dc6175936f8d4a0c929b6c1fd07c14dae1bf93538f3a478294fc3b9253d2aae2e6876f0ed245fc0f1823f15564d4a9b4c36907c14d9e09a802505f20d2a9b2c2bf26c71db41f3536185fa0ea28ecc085041e47629afc1fd26bd237e0fe88df26bf0dec1f0535d86ba04b436b833491bf07f446f83e0a6b74d6c14d82951eed4d6e757828f1d014d669ac8ea1051e39d29acc29b052a3da297fcec3051a3e1a5c7cfb921560a3477a4ae1a3da30a431a8bf291bf47cc3ce879f01861db415f878703fa4d0497588de9557083c13392ff0751237e1b4922d0b7616c41be804d043e01bc005803704e618fc9318ae126b62aac5948b8b0c1a237a555c60711be2aac9ac8b8e95c32cac6138c2b15c20b6c31883c120d14d6e5198a8d151e2a2c30393598782) (ReplayFast.packedGroup 6 0x3bc1928cb11146179401984ed00ea327411180eb0fbe1f9442d87c11062044420284ed0a0a143c6e285df1b8d01d601985e5016a1f943e087df0fce228c15386cf0ffa0fb427683d3079a03ac088818f0a1e141471b868f05ea0bcc1c983b9076234c403a8b4a914717940198c971afe02d43f287c11146063c52d4ab185ea21c41dc86b294b7143c6c648a389da044407685051b15177e2ba82ec81df01fc021843118be32840178db7114602d42ef80ef1be5228e6db8d81194203ac01784ed0fca1f04088818f1bd2143c19247db8bc61a2c10a82f30ffa1f7a2d7c7b1103510ce0f592f885db03c434784ce80ff010c03f82ed18b90f0e384854485db0bb467d8d2085db0bb41418dd085db502c6378d208447337c10a82451a9101fe021807f195d01d666f8205079e0f4c11282230fb61e8c308807504e901fe021843100fe0bb2178ccfb1a450bb607782991be503bea0588a280ff0c74192807f04fe33ec68e407f80fe03bc153c27f19f632320e4c61d0c8903be13f84fd09ee03ba0c2c3810a8903be14c8cfb1a7634b469885e70d2a1d3438486d2816b337c10a824504fe02d203fc5e50066337c077827f00fe085412280b599f6346203fc0eb07da337c10283c307a20f4c1e687df0fca1f044188111080a06240c281c907622dbc5a1832d05da089411187dd0f46184421980b518ca01fc61987d683930f3c5d340ef99be0f3c1e98cfb191a0e4c59d82a5192101ee41288c0808710c466c8c4d0b5e334403d8c89188e334c18c8cf714b61a2c2f0803b19aa1de41e787710726010c07480ef01e233a455886b311521ff417881c90352049c3a98ba8839333541c98cd31862141c66f83cf07a60f3459d8b9702522ad415282a703d6051c1c281c895630f3c1e6873519d606a42858ab5077e2e5a021c3930d160bd43fe88a90085296e01d84ed09ea13ec6748ceb01f2057c9f240438d661ca439a8ceb0352010a03dccd519a633440e881d9020e03ac018832500f6060c0d78ab1028e0e1408587bd0ffa2aec52d850919f633a4664868f27452aee3a68aba94b7296c55dcb9d19e52ac638493c894bf0bd440287da94b700c4075940b0bce332436983930d0e1a5417a8ce9100613dc9ea407b99aa01ec27e8ab119d5072666f83cf07860f3419682210392208c581838114b62aec52f4b03879e0f3457f8b0315771e441ef4ab199f633241c9828700861d34679407b99aa0f3c1e68cfb19920e4c02186cf156a0eec5cb4043879e0f340218abb077a2ac2021c3cf079a0eec1e08b9e800f081403d8043000d16be62685af18e633ca63bc5b30b861b4a639ccd5173b33ec1438cc88b5f3344a058cc919be0cac1e783d1079a3354666839307ae2d92218d3ad08622e7466c8c4d19d216bc67b8313061a32246698cd509ee33ec6648c73199a337c1e783d3079a0a941eb8b3916862a6c1dc86cf169531ce66a8cfb199207440ec81af19a6337c1e983cd199a0a941eb850f168516be2188b9d189a16bc623ccfb19911efe41891b68b5f10c49d68b9d19d21a246aa8c4d19b213d462393f519120f3c1e88307001a03a400d80310b5e1efc67993c50a8e133c43287c318e51efe21893ad173a33a46aa8c4d19b2311c9fa8c89079e0f44183800d01d2006c63b8c9b19a916be67484f50d1231dc359877903b2338c2b486170b5e1ca401887bf0f56044426781830aee165467545af87da337c10285af0be633ba63bc03109ea22bc3e08c738222060c0554c4799aa170c6328cc904f233325cecc87173a0c441878d55275a311c62f8db719f638146914c4798e6311c64e8cfb191a09e46484c738ee218ac3bc875118e634d407686890a0200c40e881d918ba06ac64d88a9115e216c3e084cf236a151c0c7859518ed34d667d8d351a420a4c68c4d35850e09f46a44c7398e6371467d8d6304f234b2643c311190e375467d8da4973b0c446d58df9173a32046e88cfb1a7609e46b84b9d9aaa2e7462e93a718aa09e462b4d138dea2ae25ced3a70d4a4eb41e787710efe0f3418783091a2632346968d1f1a4200c46e691b50e1a34d437a8b9c9b9b1a2428087c1115e1ac437a8d349a27344c6cb82791a89344e9158e271a92337c15286a50ee20f443bf83d3079a1c346e686f51692344c59b4e278d4a0f3c3b8877f079a09e46488d630062140434480ed0e1a35ac37a8b9d0d6249740884e0584f2353a6aacd550bc2176c6fccdf31b474e9c6a78db704f2348a6aac4311aaa17746d18dab9cc64e9c6ea8da59aee09e469f4da38bae0c446774d5599b20c446fc4431886217942ef8c5f281a37ca662c01b001a029a653c013014d31ae01a93c28c2b489c26644318c2a10c46238c9119f609dc6464431994e4ff430a843104264eb46588cc518d613dc71e4c6b99be00cc12382150fca1f0401983cf07a231ac1838d5501d2470a635c5c30d2e31946354d55806a0f3c1e883071a57006c0554cc58d4a0d441934cbb8de2150a658cc5d195f0a2c62b4ca7a7fa18542188caf197636ac01993ad061a38f472e8ca7042932be66f824518ae337c1228cfb1a3209fc6a44ca78d1213e407687df0fca1f8c42d87c1113613348da810f0d621acc0f38789235d326e27c8689237118569fa85c30c2a317c6db8c65114709fc69146158616337c01986151162))) (q (q (ReplayFast.packedGroup 6 0x364c5368cbf006213f40758a89914622ea536c5071b15043653688330f8637c45448cbf006204342768ca0951314440864a83809e47ba536c10d09da01046f88d391c46115c45d80310a2232fa52dc50109ea29b465f410d808234e47118df108ae18ac6b787770ede16842c785910306296c63f81a9197e1d440188e051b4a22ec5f28e411066131c3e1810c94b7010414e8dce89cb057c386923a8227168c2d28d34808337c4020811309da34e471185050a26143c7208cbf1c9603b401884550a92139420285a914b6133a272c113008214147208513197e00c407684ed114502ee341863c8083044c05d8e4b0a2202ec72581130a06010463f8cbf1be234e471185a51c8203b4272844d1c62246607184b6916716c49f044e59be200c4730811309da228c8db40bb9be215ac0898d391c4602ec22a81231be2398427685a30b4232fc28b8031236e0fe48f588331b261f0c075810e8227168c2d081131c820fe48f58d8b09ca48446d28d93197e00542de86871cc247bc70788b31c9613fc69c8e231ade16946f8845508122f6a459c5a11bd2163c2c88df10e52060c2f086b324ba21c2089c04118fe168448c8e610d1222cc725858f0b2237c439481830352178427a8cbf006238f408948b39232398469c8e230a9213c445949199cb629f448c8e4a94fb16846d549199a72388c2a488b309de37c2459cd391c4616845f284551be1010672d8d391c4616844598a7d1c9611746f880411b4a39042a484ef17c9010602085051c81010653e85131c9634e47118549017602540ed929109da37c4016807907e235bc2d185a10b4a32fc0c680ed12322b4408687bd08121e8c7078041082d29f63a6850f14f929763a685a10a2a163a459ce611166392c52e8a831511470e22c84049513362c72086891a72388c05d85a11be2116401685e109ea1014417889b0d661ca408e85929507144452ed1c3197e2a245418a5ca38702548dcc1d303b616846c64de98a0237c2650c50328023902544cd391c4611646f84a838316373a459c8b3005a37c2459ce61017622cc5418e410246362a541c0bb024634e47118e611be213ec3bb8ca0916732fc6f884ff031a34e4711845d116646dc6c988331cc61f0c72080ed0219228e451883294fb16842c74a7b8b4216940488629089529d66b18e5a94df1ca42ca4a6d9b16390252ec4ed0a22140c2878cbf1be239047308031236e03b46f440bb8b42297405d87290b2a060c2c784ed0b461444281850f197e37c47208e61006217840768689021a1f044578a6399f2150a05dca631cb602ec5368a6314ba1ddc3b78a750a1e1d42536ca6314ba35bc3bb876f0b42163c53d8a6f14da130c72092110d2a1d4253dce5b017737c470884571c4502de05b80bb0f4529de45c86fe94c7298c52e85a114ee2a243a68e610a2237c46c58a7d09ea390253bcd631c46298c52e85111ade16946c58a7709863902531c5a10b4a358c7118a63151229ec2168a7494c732fc6b18e2314ba16842d2874d1cc2298c6f8850114fa29de536842d14ed298e7308a5d09da140c6f88e410062178407686891c8929765418e4b0b42298c7158a5d03a6076c18c81ae950746e465f8e611c9616845318e2b024e362c6e78e410e6a13c454151b99c9616845318e2b03a6076c08381ae9977168c65d4e638b4616846c04e5d8b4616842d28415082e16ec009844a9ca311bc2024a638eee1dbc53187529c8b043c71ed25d0d652a3e09381ae94bb1dbc52e8a8f0eee1d4a71bc34b069a0bec71ac2350b9d2a3e7258e35151e15cc5384e358b422a1a52ece4b0b4229745318e2b94662a1c2bb8a8e94c7168c3678a6294bb36bc725877703be1dbc2d181d303b61df46e791e1035e049c189834b07522974531c6c50a7d29762d08e2b14c629741d98a889c572a3c5328a530ade0d5c53f86c91519389e36787770ede1d4a69cc5a10b4a479407a8d6318fe34e41448e5a9bf348ac1934de9a3f604326b7cde90f021dbc6fc868301c635bc63f82911b9d37e62d28df9096e38c2708c5a10b4a47946b18c7f08e2396a6fcc5a3143a168c2d28c0109422fb26f4cdf90b4616946008bed093e37a2702c50109ee39846d28e409bf3168c60d4de9896a38c26ead2831041373695f873a9b8b03e42754db7913622426d5c74d0b1d362e2d185a11b1534ee69d8c7e9b4b1a549084d8d835616426c5c0f909c936061fc91ea98a731a492a8c529ac716842d28d558c3a110a69dc5a30b4a10846348d35809e105a696c72502fe0eaa691d2cd25c11a36346871105e933de0fd838b23c133ce106820b04c133be02c929299d71e5c8e34ce986ea0d32671c0fd1c2108a6023822899b301e422e940899a716b42674cd190b61ef2431c86310053286260856b194132c60c591b4995f1c642b04ca18ac2152422e8be4993b15245f24c978c3e1902646c6e90b9d322630e8446990f16ec11e4c738c521122637c70b0f0931962a28b9d189b1e6c3c24c478b1e05d42cb4c318b1e165c5cfc1750ad12e762a286e10a792d0e3ca8544887301e43098438967721f430686b096070cdc11f4abb8706151221cc45f0871296e43288a38f86043a2efc6cd0ea10a9e04780910755088e376935681df16cc2d8847f0832004c22340b5a44e101203fc7e90fc101d6021843100fe) (ReplayFast.packedGroup 6 0x1dbc05b8755030e02dc104831b0b5a399472987371bad16b62d687310e6a374a2d6ce4f0e66372a104c187016e1e043b7867d000a1df418d83150e1a08246bd88d71a8d08260e9876f23c230a43348e651b661bd416f8bd8830f02dc01580050eee1dbc2d185a10b4a312c1048cc31972174c0c38cc70e9e1cc48f28cad07e2184c22d898113062fc42a48cb523d632643458883113216b20c3c0b70056312c65c8cc30b4a16848f28cad08b61ddc3b781d303b60c5c0d78c9f0eaa478439b8bbd07762b3a05bc02b03a6076c05b8c4b007a06bc64f80ab010a323c13c8c94816f1ddc3b780b70c220c6c3a98187000a1dbc3be8d631b8238a439a83150e1a368437a8bfa830f1dbc3be83150e1a1ddc3a98611016e17a400286450b86187c5ed88171bae061c6a048178b422fd437a8ad11b32152439a8bf08c2302dc00287770ede076c3be8dcb06360c3c18a87531ca60ea43868da90dea2e8c1db8bfa816f17a400287770ede29741f880b718f6205c53a922b06360c3c18a82430ea6394c6c78da90c8619142ea868b0dea199430888810c1d02de18d87770ede1d4c52e84550bd2191430f80b694db049c0544a5d9ac600143bb876f0efa387c6e0831b062a1d4c714870d1b421cd446bc6f518551aae2828da4887703c43478a5e830f09e46bd40b783b61ddc1d580050ede1df46938ded1b760c6c18783151bfa1c343a98d851b3a1cd41c986f5176500ae0158d63030e02dc0158a7b0512323a1f6c5091b4902de0c380b700560fb453d828919950fb60c3802b14b600142e98a7b08760a246998d2707da29b469784ef11ae20bc44d8a5d0d121aaa52eca7b06363502355c7310d55061e002802b1cba38542108df6816f00ac53d80b705360a0469e40b79ac600ae608828d0056061c60880b7053635d205bc51114ba02da655c4b51bc5296e2888a5a982300ac0c38c110d4a144405b4ca1896a3862645c0f105e9304660881870056322c6508a5d1af532860c382911bae0c6c66b4c8b99ea0c6c7324c11852a0a746a64ad19c8e1bd46d34a898c3e09ca3e9c421084a044c70147b38b4605942a145ad8c6e19a464a402b800a00ac272c4e5022632aa272c421194908262d185a50be617c46459255195500ae27287b3000a29b401583ed0bae00b423785ad0fa6386c71484ef0d1210144148a890fba080c1048ce5061e3622544c5a30b4a17cc2f88d0924aa37fa3e9c0050bae1f4c237802d09de33640ab84048fa7001453687d28b5b13943d9802b000a29b42d687d38226108470345ad8f661f4c71484e5005600142d6846f005a175c2778405105e226c54447d38f661394015846f0a921f4a21dc15d197500ae00285a31bbe37f401586f10dea2b446ce402b9bfa29b46f384f10a9201e43b7877d18221c340898ddb18fe341410280470616361421d802b062a337221dc3f1000e03c421d4c118b46168460881230a8531fe01b815b04ba3106026806e97cb168c2d28d1724aa385a5edc5a30b423712272c4e514da38ea272ce1f0f66296c0028e5309ca37b422c85d509da1014417889b0d122a2667c8a8895a3057c2a14a898b4605742a144e5805a37b205bc76f0efa139405b4a7584060824676830f1b1d205e2d185a50be617c468692551c151ece3d98a5b102d29be2d0857117dd296e2d1815d0a7921be1468d52902f32b465c8da5196a152422e87d38b422fba3d9c513030d0bb612a887c830f327c1488c94800f15241764005800e061c00285a3028e1b242a147a98b4216948f2468d8dee22e4443454d8d1238f48da40079be2001c7088e23089a38c42d28459123231fa003c0071be110ee3d587a8830f00140a380b78b4614f2003ce61000e13b452d4007800e00c40198cbf19e202dc18a8dae816f00140a3876f0b461df41a880418e1a150a003ce610bc21014417889b000e1a2435880051cc2001c02081070982051c37892310a2e1a242f08405105e226c41987c30b4246d4359818314dd010673080070d1201042f08405105e226c0028147197e061c37886b3016e10ec72541879cc2001c34480410bc21014417889b0d5602dc65f87291c961684288858e816f15243988a751c45001e0208e610bc21014417889b10521ff441980051882168c2cc85a11c820fe48f58d93000e29b465f40078d161f0c2f083ed10e203ac35986b103ce05ac34682f505e615dc2a683b9025a21bc4398809102e1f4c9ae8007258d010673085e1080a20bc44d88330f8620a43fe83ed000a31042d185a1008239041fc91eb1b2608243458a891c9629b465f887101d61ac40f3818705e6168c2cc85a10b4a30646018131155602dc43487b295133984417889b10661f0c2f08a890e52140c2d185a107f247ac6c98d8b0b2632fc0c18870951339842d185a107f247ac6c984cf8d161aca21dc511246101060208e60821b0d948d740418bc21014344882f113600140a385a314c5001669c8e230082184c6f88457021a392c5688e410a9213bc0008a891cc21a242678005000610ec0ab88ba95132b44720810d1c9634e471185491be213bc020800105da364c5448313197d000622b861310be1eac421882f0876000445d4a899be204347258ad11c8213bc69c8e230082115c01880ed15112b460868e4b008234e47118df108ae168c2d083f923d6)) (q (ReplayFast.packedGroup 6 0x448c86286f504ae086467c4da985be0b245a44cf9965a0b7c5884871849a095c7ef441d8b661e0c67c8669052609f44388d751eba0214138866101ea3e346c5841d1f1e22647c54871843221c26d3cec908ae3b126d2cda51f3a117c73c4da588e2115c73e4cf98b661e0c6d285eb1f2e35d413c8f65010a09c43308d8b083a33e47d94da590e208642f64da181f60ea26cfc4591da5366604280a69b27004c035487190e2364c3348d59049a0a4c13e8f4d1a8e3d726acc5b3163235d4149827d1f123d7422b846318963e346ac8f8e9b2721c42d98f971b32364c3368b191aea09e47b2808504e23e8c330844d01ea3eb26cccf97049a3d5c6a382791ec9364e4388fb31f2e35d413c8f651b1f02146c5c0e31adf00d40534d598eea1204153844694d307d40d548718eea1db42f5875114d219b44388b2f049a35bc1498d589adf0b5c16c8bb923e628526acc5b30b62118c23584511fc23b146b790f690e329a433687750eda17ac3a883150b663564580824d052209e41848bd71b1609e42d985b11a8e290c81388712536113433091dd2059356621290fe94d335641498d590cd21dd43b685eb0ea20a5413e8b2f049a29a47f18e891f7e00e404291bc94d3351c6718a6924192cbe58c8635165d29a63ba87810eda29a26b7d29b0cc247726acc7750eda17ac3a885b31ade0a4413c8b0105b609341848bd71ab2362e7468c4b1f8135663ba87810eda351c6718a6914852c063b68b011ab236261848bd69ab31dd43b689e702e63562580caff165e0edc5804aff85be279c9308b13076e2bfa6b7d11921fe10846b74d87809e10625ebc7750eda0ea40e5817307ce35ec16b8bd707822b0a6bdcb2f077a2c3a438cf032076409c80591b70d1603ac41488330ffa1f0c17a83b510e135d66ba829305223a0a6bace77052a3e5a6b7d107090a47126a3c5b30b62351a4f3c2df05c22a4c1f381fd13ce0f044e54a9396260f045494d5986120ea26a9c0eb0c0929a669c80e306da29a26a6c2952231112e3ba82a7074e0ea4138817f0cc2112a6a3c2b3047a004c1384ce399c60a4c13c903299c7446413e901c88770fcc21d454d89f21532355c6ab19c535063ba933a846f084411b47cb8baa1f2a2d3c0330b4d077e01881de971f4d6c5c74d3d83da4bb269dc1f1254d34e69c98e9c9a6700bc10a4d2f805a470a675c3cf19d532c60148cb09a5300b47284d17817a4b622a7c16d0a9d32fe3cf91e0827f04fc65f4a6f8af629ba674c13719d13446283939e8a1b14349ca4d0d818a480a685c79924bd34262d0919694bf297c6884d07a0620a947f74d05851609dc80f4cff8396075c073496d8be217cc7f5496b92da12744b54cfd851609dc80e4cf9884610947cd4cf7801e0044579486f89f221ba20ec5b90b6e16c401a804f0156029c20e80e101ba478a67ac553089133962c48ce499e31b5c1994ced810a02048cf4ce589a633860ba856499b31dec3ba86a315e5335e02b841689c3005409e84e0889718842254cd38bee1062665c05303c5331e8c08a13094a2f7a661ccc3144212a45094cc3895e12ac5f94cbf84660d3265dc25f00e132e621084251f4932d665a8421083e45b265ad157084a4542656c30b035d327e2d280c503c5327610683f50bfe087264cc87710bd32562ce8c1c991f18a4048858b089131ee32c85ce98a7023c2ad84489897021413948db83f2236c9b98c118b424c525fdc79d19ed2fc61d481d5068d2f960f592ca97c30d5c1aa8a8c9133114423c8be090df00bc2a646058d160bca05bc8990c0a337405b886f18c52f6e01791b3042902de44c80b71766108c6f14bb38b4a24625d1c50f0b2118163028a5e960717ac8f34a7584b601b252fca5f016d15262a48cd319b1297e2108d049303097c03748d78b461c240b2853e9133108405b46058bd6043a05bc113016e33843028e031132038c46b828d1ab1226608986051c06169425b40b7822602da302c11309361f4c6ed40b79a0e02dc2d8810f84b600e405640b79506341c026810f0c0a398c53a8a5f1302226467080b704b600e41888be50dea376c567c68901da175c01884f70d6222bc03787c12381226654188991a5209fc6df48999506341c02688990056139446b8ddb27e21f4a44cca8314f637fc087860514ea260412a85d91cc6297c01780ed042a1f943e088311bb613dc08887d3030622640ef8186913300d404291ca8b5713e435841df89ee470a087ca831a0e01340ef877d05d6043c1a5823f1a0e096c6708d59051636fa087ca831a0e226408785ab19c1180e0b2806e821f2b3c07583291a0e097402685a30b4217640178d5904a608543ed87df0fca2f943fe87c10c061a1c3478a5f1b4a13ac276800d021e051c0374acf9a0e31fc2724a7595062b3a302c5a30b4a29d2301c329066e361c07582f28b57341c0b2825f007231022d3c5a70b56180c302939a95a34e6410a4acf9a0e09740268b0294eb361c92a8cfc94bf168c2d28d0b24aa381a52ec6c90a7926062d185a51b3e495467f40038406297c3ee80032391235e2d185a518a5226612e922c9107170c2da864491030214138481789de115464e44e589ca001205bc005016e1392308c6b1041336dc30740b7816e08240d485a10b22144405b45ad8cfa12d2104c02b030f34ec63140b78eee) (q (ReplayFast.packedGroup 6 0x16cc3c187750f0203840428c4b232205dc6d081e280ff393c2dc8d4706f601fc6e74e4f8b72281c10d8277051e084c6a385b11c9e19846c382610566463481c902b01c6108c8194e4f8b72281c10d828d051e0a2c1098d4704c23b4c07180e11cc101fe78185b91a8e0dec03f466981e6051203fcf03059216e410d828d051e0a2c6a38243140e16dc2e885b11e7a0174764866101862c046c38ed301c219a403f802f0cda08547fb8e4f22a901fe2db85d101c603843348ff1229e00bc03f4f3d8b7209746a34d5997a235645b84f27873a078a781c5b9043609dc1478213140e351c1308f030566463481c80e30cda40ca781c76d17e23b2616f82c916893a7636b835d0dfd3a362bc873e9d071b442f64e6181ba018c02e85b90b6e16cc2d887830f021dec33182411cc2464409a834b1cfb03fc0f14e61818a3982732d1cf103919a63c1878101c647643344e618106021c64f8dd3092539769a68544881b17d42064e5b88ae22ea72ac17f02ee13a2729c14d23561bea503c21b140e392a03fc22900fe0852728c1430699393e03f82289c8300cc10a48a5802a01aa40cc81911492cbe77a8e4f1db9281e7208a069433181c5974a079b96198425c821b140e372c145828f0cc2286488c4a079b96198410d828f05160b7c1708a07094612e488c42298bea08a2723c37f17e1351e6a3819b1c8d351e10d8277051e0a2c8108d471fce091459482df1619066e3b691f2833306640db819a8bbf1dd43b685de9c8f086c7238e4a9c9f108477041bd837a0652725c28b051e0a347694e478e5e39063b69261015138f620c80cb057138ee6f880590cc2334a718c5190a8533a62d985b123f233a2714c5450a86140c2984e2382ee4642702c0351c0a00d46cc82b895f72c3c1ab8afa9c3f05540374e1b84ae092c7aa4b618f223862513cb61058e289a6e5cdcb05be0b8416489ec9bd3015411f4dab9b5637a2674cce901cd38660f792b4969f2ee41628b4e9c2b021c0534e119f463a0c22c8fac9c1f012c2984dd79bae0b8416482db13b51cbe39788dd05be0b844ee4e05818e029a701cfb3052a39fa6e2cdc505be0b2416d8ae89b8b371458782c515dd37c602c823c9b6f01546db4de99eca09ec7414d7b818e35ea6d5c29504fa39c25e0c79103de36aa50ccbc11432127450a4a7783de29da5e0c2dd094a2f026ebcdd713c60b0c4f94dd7858e0b645774dd380ae14a420d4dcf979e0b145ad4dcba80e282c16289f29b8b0b5c1618b468e5f1cbc46e89e28cd319a4336866b1e8d19a679f86691e79370636b812d111136fe026804b069d36de19e823e9b671c242f64d938016364a6d7c1430a8536ae9ae938d07b536a63b6877b0d8e1c326c4c52503c529de1ed8a77103d35ee04282b899f3102428f4ce9818a198a5f8c1fd23c11bce07e84ea883b10b48b1421b84361bcc20e82931f2a09f414982950eda0f8c2d987750ef617ac3a8870d21863b4480f8c4b010a09c41598fe5049633a46bd821919f20d5c57d82f717e135ee10c8b0e99d30a4c14a8ed107c619ac16f82e10c62445c0718a0e962708b4674441d883a17ac1498f9493cf120407a441d85261072438c6d70dfd1efe18581aa883b10747ca472f85ba0b64587444b8cc212d220ec5b3062a0a54149827d1da2448487e8f27203e312c18483912166112c34580eb221e0bd422b841c8e5b05cc1d446f3843616dc2d9911f1af621c4379872d04f235d47b2808504e20ad401a87830f020c9c18f80f72322009402591a68e5b086c88f8d7b10e21bcc7c383d71f7a1db41f187750ea216dc2d982791aea3d940428c4b1a8e09c47ab8661056a092c4f38b0e8de7086487883d70ef61db438691771caa39641f187750ea216cc324829104f23bd481c80851a8e09c47fb866104962c1c5898b11161e1cbc39686f3160a1d9c24f87be9af717ac7dc4d598f1e2cba438c21b10e208647dc4bd7890a12d2597c6d70cde1bfc585c8b9113d2c0606182b890e31dd43b687510436447c2db85b304f221c46ba8fbd1eca021462582710cc20ad44f38bd7073a0bf45858d7b05ae2c02585c2791eca35d4042926111be4cb2580c7830f022c3c46e803501c24c0a4f3c2791eca35d404287830eea1e043b682df05c20b6c4f3926102e62c1407a89dd16262c1c1d48fad014207d439a842d03c63edc58581410ad21624273487184f20a442d98b011dea40e416d8d8918951efe450866e883b1efc401421b8b66107410d8669052609f443885eb1aea3dfc7ae808504ae09c415982611ab12bfe0718f8e90e3086c20e827d052619a42d987750eda1dec3a8870d10e235d47cc8f7f1eba021437a825704e22cb4159826090e308643bd876d0e1a09f4149866907c621c412b8b0f165a0d5c1b186f515f6290481181371a8e0d32438c27d052619a48068d471fae0934597421b8eda10741f185b3043617ac7cb8d751f0e09e412b83d71eca021413882b304c22c3c33682e11f66038c4ee421b8eda10741f1877b0e1a086c7cb8f871f7a09e412b83d70dea3d945888bd504c20acc6d4421b843236ac13c87750eda1d441f1821b1af6095c4388d472029086e3b687750ea20f8c2db87830f020b7c17082c905b62bfc4f389dd15d205cc99e81f501860ea413381e301f6086c02580249b571dec3b6870d07c6) (ReplayFast.packedGroup 6 0xd3a941c65b0cbe1dec1fc8af1241208341a7525d802e106292ac74d0c89214e1b68852a42307ac1df88c300f63a0a436c59f0a9e1c4c43641bd83ce06f41ed51c78ca21dd417f91c6a40704240f783bf0afa230c0dec81f10461f1c3e781bca3af04b436b90328aa310b40b6871323ae154426082eb19b147be2a28fb78d9e3eda8f5c2ff25f9473e322867ea39705cc8d551c9908214fa8e3d1ab074e470e0bd8270a383077407351bd8eda46ac8d9c1cb07cd46ae328877507520eac10882ff04e2007c57941958afa06528d3c5c50cc5465e30386fea31b12a450c51818c3218fa8b6c17322c70bdc1d45157841a08441a451518c46220281ac7750eda40d20dec1bd0295453e3ba876d0ea121b6436888aa06b1d44816c6190c8131ee32e8c7a9f5b0bfc1d44e838f121aa437d4d9fa222367c87f4e658022007c0554cf989b23382098c13119f1345e0b9922296c30dac5b0451d91721474672c6a526a92d861168b6089ab1dd43bd84d50d7e1a8a65cc22d0286361c1a78af1044532d611683771ca132b626c86a296c30bec1a446db8eda1dec1c186da95e308441fc86a10b9d21fe1b89309045a21fa4f2c00900260684055497185f60d2a467c03500dd1b6e35c870c8a3b1b6c09887750ef621a4404851c90a70bec955484f86060ea23adc4d50a891c06107820d1601147628e931909820bac35146fd8e021d6c37e447d8c82079603f884f03ca11f40338202909f01fc32b884f05ba11f4859484f909e214c03381e490a701fc23e8202909f01fc32b847d109b40d4859484b8eda1dec36383850e191fee0ba81ac8fbb0ecc38886a90e751f46805867e88fb079423dc76d24bd11d623a82d9058627d223acaf1058e2792217c08904e1079603f81e50c761dd43b6842f0d821d42217c07f03ca18ec3ba876d0a8a1b2c3a841e583ca40b403f865716be0b145e9442b8a9e213c68b440b8ad2075429842af817a04c423e41958e761f440ca42158f120ef40f78e6507fd079603f865703ca40b452441e580fe40b40f28da90407195c86c41e5a05a3a0c03f86550cae16c43ba864921b2090c33f862b0bce17a420582c5176e2f444b88bbf0f1202f424e8d87042a32d414582770d522f0c21782030ff6233c157842b26524e1410f81e503ce2f345cc8261158205fc0938589195a0c92101c49d0c92214c4258203256110ae5e880bd0f121dd43249329270a2f345cc817f1f5a2dc4096835d08fa05345e587c509a621342b4842b08f510be2b9857f179a2b046728542881716c45a28b5d077a0d8c6c38b611f5a04b459a420388f610bc20586350ba219fc10a8cb50d4e080a1ffc3bd06c6230a10ac67f0bd232e2101c203051a1f7423a87df07fe0852524ca49058a2992741d14f1b52453c03f867704323a0c2a24a3b94760b5c1618a46947728dc1628a3a88fb102436d847ca29f01fc32b902d21b12c4658882d705862d22588caf1058a2c4286cd0d905ae0b0c5a250d995da0b14586502da05a4bdc03f50cb8a8644dc2a24fad8a8a3eb42a1503ba1d6436421090ca996b179c65a903aa24703b45ed4f539ea6448a89bc4d30445448e7d882451fdd37060b48dc09ea7094c1268f529d1b1e243548e8c833302741e08109033136ae8c68daaa21f0fec23a50f1809a01aa81dc5e70cee44da816d02d00fe195c81d90b394120b144f849c3937e0b144e1503ba05a01fc32b82dd206b0b1c5a24da9870636a2819d3ed0df540b6038902b8eda40a2805c655096d1cfe25b867e833318d42bf81990fa21cfa4f6d00b20560b5c16189eca057402c4ed82c513b9402e16c82dd058e2ba27f9c2f710813fae0a1834e9b9f15a42818596944340d41528ff280ff1db46e7925f00fd271e5108b2880ff3fac03f8dcf0eda271c5f888df06f6292e52582c31481271e3b689c705b240a45204feb9b9e1db492f807f1b9e1db48058feb20530dec1f1500b97e2237c1bd8ff185b60b2451b4feb85b60b844de4fe79af64ae2510c2d914413f9617089e080ff373c3b683e31b9e0dec03f4fdf9fbe39d413b8e909fbf0a3413d8f5a9f8328841638b5a80ff01fc0a3807080ff01fc6e792eb0c853e7616482e113e93cfe3b68d469b9f373c79f8fc105ae2ca26e7cdcf1e7e3e7223ed2bb08f93e767ce8f9b9f362f3a7cec0671515373e03f8f9d1b9d3e6e16e8a2097230d8c1aa8b909b9f373c7e08f3f00fe051c2f385451f36309c1b187750eda2e2c0968b61077a0eec6148fb715bd373e79f8dce9f5b088c2838fac9f833cfc5e74cb999723ec27dec1f5193d219e433814c9f6f16343a94fad86d60c9a79fc2df1e7e3eb240cc4a30f1e181c337881924e53eb616d8b0c9f4b0fec2bd8eda9e7f0b7c1708a0905920b7c79f8b45094619845df4f3f80fe0b7c2f3877b0eda0b245a28f3f00ce2994315864917a2181c7cd8b7106ba35627cec5e70ef61db479f4f9b8bd23d56116836b04c13d1e814842120493cfe1c1870c997332e47cf4f3d85ee488a781c2f724463b860ea834e9cc304b46784e4f8a4215a26d0c5670ac205e4910451f88121b5428f4a198f1e28626a3c37b17e1281e50382c905be291a503ca67058a292a10dc033080901fe2d8807f0cc216e410d8d47140e0a3c1468e4f1b0e368477a8ee10846112c7784da184ba2c0406185b90b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec397488b80a61062434c19b0332080c3b6925f13d9080e0cd820310d2195c16b82df165121a60cd8203109b0f5486c42038336080c16d819903f24d8c586483f85922bb2411c62304e1080e10181990eda208c5e74203833606643b6820310470df45f842d9811a078a0cdc19b0eda066495682d910460b7c7cd48238eda066495682d910460b8450448238eda0664956819b179d1d6e914824085b3019c0cc4215810602040b181e283371db40cc92ad0cae019c0cd89f0837b07cc08e8381035e019402f816f02e2009410582110639066e32b82c5109906660cc819b042a06f47f88a4a842b06640cd81bd05b24bdc51d41bd837a066c0cc8a48837b3cfc16c419b85b206643b68215033647cc6e2419b842a06f4162819b0eda0b646a38bce8aa30bdc911841d83aa0d2a10ac21505b2066420e8215037a0b1416c876d1a8e2f4220ed2f7162108563ba876d042a47bc20e44d58d9e1d4a20ec2150a8a1dd43b6841d0cee13063678750883b10740cc90d9042a151420e81bd0eb6150c32a82c503ca1b3c3e781990a3a085c10586530aa239940558af30026135417d8309048213023e7cbbf093a2eda2a8c1e505b2085c3298655058a15446c3825b04be288468386f520751d6e0f282d90a8a10740de82c50332150c28e875b1cca079432987830f02038406e805d006a02ac00e808315e6078c26a812b02860bac120826106a22b040f3814d0f8a201c7308b708eb70b1416c81e500c611d42a8c65512d625cc32986551b0e1dec57984e10eb603040e680e68a3b19441378271011a46aa26cc03b0156006c09444c19a0e288437a90bd04f2404223accfd1f1e09e47b0441d85b24bac10ac1bd058a147416c81e5042a2b040cc91cb083a19443228333219e038c906441d8ca207948e7421583ce060c3288655037a0b140f28775111619142a28bd312de25cc5db87890afe2bcc04e8635253e2e6410a84d902fe15a407a83aa842b2edc5df8595179a110c20e41bd833606645ad82d925ee06645ae8215033207940de8b450aa20ebc23a91cb167911d626084748aa32d341b181ef0f2207941ed8823103620fc4098a9f1286251457985cb0b9219545a8876d238e2cf435e92450aa22d62260d1c7153106f60f281e7168a1e441b183bb07b6208c3e781bd1286251457986510caa1dd45a6809d09822f948e38b3c89832d342b5857516b2136492b89c6837b0d8c3c88b4d037a2d4a23ac90912162bca10ac199042a2d721ffc1cd238108560cc8b5f03ca08540cc8789168a07bc1de83ff103a22b423a8775169a2a7c4a189450c6a2bcc67c8b590ae64ca223ac3bd03322d345a986351d1908560cc81e703ca2d144a18b5f128a1e441ff8af3103e208c434883f08ea2d4c5a68635013a15fc94f8215167a1a9417f84c088eb0d8c90142d983321db423a89c305b20b1c161902913790b660cc8475137e270c16c902b146d270e4e182c705ba291a4f8c9f105ba2d1223ac19908ea285c16e884c942f066423a90b293eb004c20c49c5938a27d416e8b48938b0b1c1628a0c88eb06643b6851d205211d228ec88b25d6147416382c30eda40a44f0488b8a3a06644e292f70caa0b1c16183cb03ca1db4324877b144a23bc4768a1713c21e24579859f24c20dec8de89d523c2280c0e693410e2225c440a89fb0dae222a4e2c51d0586066c0cc876d1f82351c594451d83321db428e92eb07c60dec4e249c7888e158228ec76d23e61472260caf319b2135426084d915564c345ab451d833606643b6851d138e4b4c54f49c7a4c22a8228ec51d03ca19240f38b5b0caa46f44f88b5f16a22cd459e87890e22167c05983c91b8127164f882d915d914763b6836907c50cce311826e83370664764819b0cca372c8158dd68333195c0cc8a8b0332271416f8a64837b0eec084857b0379066628e87010666066432b81e5135e32b228ec199138a195c7cd40cb8026032c95c43338332271432b865b0cbe19840f2877b184e26bc4d58c29179e1e2490483bd05ae0d8c0f78b2907b6207c45c89c710121e2432b877b16c22e2c36b812d0666147417584d51835271e3c48c130d523a0c9aa86d7183632e45c54199938e1c040cc82df138a195c0f28973195b15149c19034910f195c816473d83ca40b224fd3ed0dfd066616f89c503ca06644e387010cae460432d86610eea25cc5df8bd3241218c42a28bb7093e33e45e6842d088612d48ae419985be0b6c4e281e5138e1c040cc86610eea1dec5e88ac112e62c345df8bd30f1e0f04904859f0c621afc5b08b7106ba04b439e87110e1e2e649498bcc8e7b1b5c1e487750c921dec4428887118e202439e8cf10aee0bac6568bcc83330b7c4e2819894330d7450c419997a22b045e98bc30f1e1aa40cc8bb6938f0b8416f8a09138b237c4e386571516271c17089c4938f195c4e38c2711be0b8451189c79fca237c32b876d2052271a7f2c8df1fca0b8416d86570cc227844fd9183097a0d74303837b21d53f9616d887f1fc91d6e3ad85308897195c2255015a5960a4c13c9014a597403413e90c4a58f09f47ae52bba19e483295ad35925fd4a9e17f872c99f3162467c529389b20bfc351497586f6478249dd29312ea0b5c49d529385b60b7c4975291841e0834108932aa5071dec0a1928304460fd4904820d0422) (ReplayFast.packedGroup 6 0x299e5338ac095bf038c33f4a5394a62b7a001c06700052f96701828f1de20a347014be19ee20a6c75548998cce22625c5d079212211647584b5b97162d6a5e0c6cd0bd928ce7bb9005050642aa001ca33000528d63c187810ef614f42c88a351b12102a5d7c45108c641ba260cffd05063db2001c0030eea1db42608544853f0a7c5ccd07120fa108484c4b8ba2f2401c13f8f7896e73fec1449068937f0a148bd900683d707ac4df4b5b9ff641a41418f6a968b0d8c5384b0b84c63a5253bc7931baa4a2a533c3b51731294e5f9809d184e2ebc3c881690865291e1058217004928d60ea853d0b22155c2984a2da076109421190c694570d748eb49c7938e28d2506c3b51729271e1b18a2a935b003c00e80aa8ceb181c33a496d97c235641b18a5292d73d0427a8f2e8333299c4e38ac28007019c30c80030cae24240cc864103ea030c38086610cae1dd43b685b70d9a1d4c25a91f900ba018c04f81a916e60092484c2190c81229e3c983de8ce714c42a1467186ae0d8c52844d99d5e1bd475944d59d423fe41408f6887e31e4c33941998006195c3b68d470c32066432042a98d9e0a863a98511064d066633086570c56192410c8da903323d543388ae503d63a34154400380ce000c1038a330a89081e3ba876d1f6d000e0018a330cee19543298d87040e0ffc3ba876d0ef638a426a8544840f000c31d80631466066c28e876d1a8e186473280ab003a2bcc4d68e650c7602ac00e8af30d7a1a1c30c865523ba194c51986770e52136410388a70f9e28b41f88d8705410fc6833905506c62ae2103c4ed0caa194c6c3825d053e400484e90992112081c30b85d50d6625b41f891fc89b31dd43b68e650c7602ac00e8af30d7a1d4c04186190caa4774329859109b215a426f8af114ee097c19048a7a0c2427484c8d1320a10a7e150829e903b477c78642a188461094836429fa0ee107c841400380ce000c30c87750eda19046d486cd17ca1d4a001c0030eda351c30c82430ef619042db85b90432198c6d4807f018a1204242829f141a154409f806301c609bc9b382a1012607547148d23176d0a7e00186190c8201fc6d4849b0eda351c31582430c920dac14f896a80071864001864103ea24243c187750f021db42dc82190cc61b3467480c50ea6027c0d081a903c6464407d8324800718640018da90c81000e001819b0eda351c30c862b0c921dec338836b0aa209bc43842a985521e4c1ef88211142461433942a9984e2e2c5458a47025a49d2001c6190c8208642e8819b0eda351c31586490ef607ac5728003141a09842a8821f114e206c41087f311420aa23f8d055084a412a154cb0b16b62ebc13182a880072b940f582430c920d441b5879107be2084450881d0fe2207c45c880900062c2e3038f3e94671db43bd83831d9125ae5e8835106d625aa510ce23135a084463d49ad85fe388a405c33510160aa2438cbd1179e2d145db8b990952181c13190308ce32f445328b7106ba2f3c5b8878f0c0e21c4585867091fb0d8c1ab88fc8543186424d862b0c921dec0f58ae5053e154413782a0914f1e444d642a18f220a8433988a7104a26b61ef83dd06c60eec51942a197e62b7c5458b5b175e02741b182631d210a7e3158ae51d1a07ac24d86190c56192432085d115ca1e441ef881f103a208440488b90fe2228433980038f222fcc5c58adf15162d6c4d6809d0dae0eec14f8bc11cc209941508a210df6098c2f9868b00052b96324877b1b822b9255bc3bb075e2ada79fc7930ce13bce3b6877b1d931b143864e3786d6455c71b4e3586d6455c0a18e5112e238d2746c36306ae294a711d23d2386488a572c1eb15ca0d446ac855115724a246134dc1904222846138bf50f263702572c3d907be1e4c5724dc1895219ca572c3bb15c92ec63c1878116ae03cc19241eb83de07ac5194aad955a0ecc1df8ab6955b2ec41d88ae289af151426b8542946b2ab41aa8a3496af2d5c1834d5997c22e3226dc17909b52366779934f11b211cc237912c9a0f011c1154cfd8a22151267cc127036533662be928c99731af41924c298f2230a2405c7f9101532b65db857f17a521b62b6886c941b0984026875a93fb2d5c01249f984c2017c120472b820613a237bc8850e561bda20ec2f7083a0ea2206c0470819272601a806a938327244e0836306ba27e24e4ca0d13920d544fe4c8b85f61a8a615c68b1915102e3ba877b081528b653c849d14e128ae5168357145530a63c48bd297cb16342a24bc58206088a3dfc1730f7e0ea25c8c5e70c792dce5ab832496bf1af417d831e96af1e0c3c080fb1cf92d460bd8e22967b097c12d834c96230d2c12e834e95db084407f919095571e441ed490987ea242254fcac117320ee45e94a99a64e30aa53bc7750ad2159c52584e70e9a0c9452ac0f90251292e3ba876d0b0e1352198c12d0661136e26d856892130fdc4848a49818a124a523c791179d136e2b384db0b2d28ee52a835714cd28de5c88b7294431e4453b4a17827e4d9a4f8c5f70829198e2d88662938f04245e249bf94ca079c56049bd8d5244fa4b5cbcf0c0e3562331c5b30cc5242e2bf857717dd13763ba877b0b921a8c26e8024921316fc8d3475b8f061dd43c0876d0eb521a6310844688f71e0c3c08203810602040f1419b8332066c10188690cae)) (q (ReplayFast.packedGroup 6 0x11648474a2da07628b4868841f21b9092e12582571fdd21be2f1886e965b176c64d4af18f3240a24b8c6e712e12b3e3738b6094831b8c65a4a2186ba39824f2c72523d5214e32792b089c31b94270474f8dce214a2fcc71f254d15463768e508a3b17fc6f8447b895e4ba2225c04f1c1d0a0e2328a72840f41548268421209501fe95a90571ed20a6c75040038aa20184103800300fe177c056407f8aa205540ae874f08f6016c03081f900fe3bcc0cd820707ca000c5e0844b0bf2279432b851d0505279615b8ef30ef6468c5e0819b096a27945108e030d9e2b3c123cfd3048e3dda510c6590cc20fe45108333050527960cd877b148212d48038481171517e6073829f018a334a225c05b03f2000c2fc929b08963f8223dc05b00c207e400187830f02037423d81e313ca082c927802526ea34aa567c24f0c1a2b3a4f2c0e301ba016c03081f900fe3bcc0cd829f07ea27f418e474f8aa2016c03f8ef30336412c82a8b2d08420adc826455180fe3bcc0cd820707ca000c3ba876d0ef63acc2a285430e9e13b428c8cfd0a0627942a888c51ca2088c30ac5f91c75154682a8ea12096416482b8f0520a6174c0168471080a0a8634480ed0c29081e0018bb100fe3bcc32483e50f061e043bd82a101be0394103815502ba016c0f18b8d063a03fc10882b717ae0fe435088db09d214d46c042b7890a334a103c7750f021db43bd934315ea23142a285430aa239440a182070bf238ec94d82b70a62134c0c042a180062ec403f8ef30c9218641f2877b177605745c6831d0542194c32a863b1b0e2bc45ebce030d9e145a150c07f00060f945d88bbb02aa07e430c8783054233fc0738c9f01863a32150c07f000619241f28bb11776057418e805b00c205540fc8ef30ef6037423d89fd07f20fd470186cf05412eee779819b0ef623142a18e510bf238ec14f4bb19762057403f8ef30336000c3248b2d0cee186432086cd064d2ec6001807f1de6192475982a10a892e363a6832696af09247e24b2d8fe24142572d057209611c47504a97a26a21c6438846308d6114476b4a739e362a5c5398bba952f0d841b28a6085431dd43b682a094e70d7c539407f80fe000c32b917b25ee1dec54b86cd15c92bd6006801500dd2a5e3ba876d152e1d42572c6bd0d8a33dc0b28af524360e3a54bc07f0cae19dc32986551b0e000c97b90d9053d294e230844f20dd01fe0b28a530d9e1b1403f80030a824bac36286bd0d9a0e3c0a1928322f62cb2529c7750eda01fc3a84a4b8c42110a438c87108a6119489648719dba113477447bf9ea63f3a331c00f002e01ba32fc04f19a501fe03f86cd205901fe001807f0c9300e48ae454da30a12745f9407f8006197c8bd816526862e3430c862b0c924cbc32085b10ba201fc33187bf040e292c224854d09362f5c9758871152e3c3474390a308423dba438cdab1fe115363ba876d0ea614442818207000645ec2b5816506a21ca43248a49009e4ee40378533004e21c41b48a530a9a35647438f61050a39fa2a6cd591d0e428c2128fb51dfe3a042a68fba94a7294c6ac8fe3180a3e3a529cd591e82109451acf951da20a0480f48718ef60e3c781887115ca299c529860720cd1efe3ba876d0ea6197c30c86410cc6031403f85b90b6e16d4001816526862e343c187810a8a14f41b78e4f01ca2f5c2408a350f7e2d5c5d88325033e4c12727c0c50eea33fc07381f50b22393c14f5105883e10948824c058492445a24ed185093a30128c6c5f70912361a8bdc04d1fc945e6290829e90ef1604416c8771059197e30c864100fe197c3308d87096a0a7a771c4551dc542ce2ba8c0e9d0f0a5c13f8e8704923a6a851d0b304fe0a5c74a4fe1a3f23f9277ec4f50a023bf27a0cfe11f12092487e481d9e8220748514dab9b56419a8aec5e9015943be234846f20e1438e1408ffc9e27438c78984fb1e11438e27f84fd20f53f3e7b8909904923f326d5cf6b04923f1a5c6c1651d66279607087830f02000c01a806f242e1dd43b689e50ea52b3e7e98fd51e023f245678fce956f36ac141c283156d2a361b08a8c965b0dbc3ba876d0ef62bd43a84af786ae2bda57dcafb06a60d845c64af595ea0e3a1f8c3f1114d2bd6186834e947b28f4582835515e929065208b2d253a18cc803cb1b160a0d5c57a4b2d8c663c6a141d0e30506463a55bceb11ef20a048034a67956e299a54bcb0d07762a5a57dcbd106b62dc257ccb0d15f20d5c5954a41965a2c3c57d8363253a2902867c66320593fc67f88b2887e349dc1f850b39ebe0a1473c4e87852e09fc74350839f1211647c6502ba4ae32227f8ca9725422c321f2c1fd07c915360c5854c9e4717847dd4f1b947a2c6c1b18b049e2f3c5c79184f51e3524f61938337064924be49e892906ae24ba7f2c5f904793f062838a549f6f3edc28084f721dd3ede86a84f921993e6e023820500fa482a7a0d0a309f214048394d2b801a34aa359c6890d652bae1628aea9e5f05fc9114eb38d9e3aca51acef3070a28d2786d00520ce09fc7bb4eb38d8a1512727c4891c9d3a3633186409c07151429d81390a6137563ba876d0ea2177c35e8af295f72bec5964dc192f612a44d54d898cb2476c5244d5995f22cac594918d162d2fe6306860b17f127f610889fc9a270a247504ce98d121ab2395c6a10e55) (q (ReplayFast.packedGroup 6 0x175431b87331b7103564328dfb0492109433385d50b3e013c14d8cdb0b061a9c6cd86f510b2183c06a889290b3095c6a840d590b20354258487b90ca37ec12484250b3a37ac2338c991bca14845f64865884a108c6ec47db8b3616742a98bea887b10f468846058c3a173a2c0cc751892319c21ec5bd277501f62cf859b00fa185c21e45078c82191432a87970e321e143728c8c849337ec21284231bea3764283858119b609246f2886509e213e46f58ca302ba00dc3028129035246f46304605806e006c8de93c118c109269dd85210b7a17fc27392252442340c6c18ca301d2092401787db0656366c0b2853c8b03013c2ea8d510cda160c6cd86f504ae1604353860f111a1ff442d887b1bca4eec29085bd0bfe139c9108d031b0603a4302487b8b36167434484f909a2328c078830f1b051a9e01c804f0bde17cc20d93bb1a06379412d91bb00dd160602785831b3616046f286038d12132442d88a90f95160e0b288468b0316742908c0c8a0f10942118dd9009e0fd46fd85d509da180c6f285030a0e4eec2908deb194617bc2ff8d030b02366c37a824f1aa219b4307889111361ad439488b28b03170410a8dfb0b3605944238cdb005e092443e87e710f6225445889810d16360c08186a70b02160c234844f030631846ee8c6b119e021c8c846a78bde16ec2ea87290d4e18f4332860e93031754531484780722602301c4ed009e1a24264885b1152211c4328cdb0f96366c12f860290cb211c264885b115221943f38689009e0fd461d85d50b322cec651815d00d646f463080e101ba35448ec82771a49211e264885b115221943f386890baa00dc01c8ca31676336a31bc613086a211c31b518f886a463c42b4b3b805e2cea8e1c0150251085610a8dfaa3830a646dc51bd851a35428d8c85b099146ae2cd858b17dd10de2cf859b086d312663a8c491a22319a8d3c50b246d1816195860490af166c8d544c98b36167434484c8842b16e42db85b30ba216c42cd85990b3a0854212841f188638346c38dd3009e4ee42908e3f09ea1a2426487ab105e334442b80c5236210148db8027005a32f463e814f234d46c6621846508c2113463e8e491c4246c42ad91da99a31674344859b09ea132443287c3028e057465e80312801215e4e4806b18fa009c2328404842b16c42cd859d1bde108c6ec804f277214846f2868923760854038806b0486009c01b80391946336c27c84c9279621f210acdef0846376410a8c610b624ee42908de523761a246c3804f1ba6167c06980c519a2354433691bd10ba215c14684b119b611ac2f48df4a37b166c2ce84d1099203a407684ed268a328a668c689187616e42db859b0b3216740c181f503c64bc40138037194613e42648cd1236908562d893b90a4237948dd8d87009e30ec2dc85b7042a2724062809f03ea4bca8ddc15d02ca14dc29a8ca31b3613e437a8c14842b00d42d893b90a4237943448d87009e374c61d85b90b6e16cc2cf859b0b3216748dd8deb09e2132442e8857042a034c07091b11aa2080c3368025096205e422791db1bb946ee01a85b11b0e013c6e98c3b0b7216dc2d9859b0b32126c8d78215018a03848d8919d1aa2080c32a866d004a05e46104215806a029410a8c6aa363038464f51af806a476c24580870ab646ec0f14b2d8352328c5968db881ab03546a84c998b36167434484f1235e326426451af8b361cc42788580a34b021c012414f8106080c0a780e1139122ee2cd859d09ea1a248d288baa3571cc42c051a7804a038407951a5a44e13228d1c081010e467221ac59f0b36184c21a4e5f84aa34ca21bc079086d37ee72f8dfaa31f20d443a518581f2009272fc4251cbd0bce34782f2a2fb1e641f14a758072013453a517b86664f5c8ce51358d6e1b0463d508f87a21b8c3c2410d83da043281dc657177531ce0488c72a00f04e446d4ff18966030c8d28fd380b23f4a7f7c6e10e193f8e007801d014d3f868be82409fa717fc20c4f498cae46947a482ba9f9f07b48d746998d3a1a643c24fc58dca1e1434e85309ea7031c8cf4f49818e09ca7a0c6930d221e1278dc16504ba01c2789c119024a49421eec1f105ba0ebc1ee4761983e0ecc5d542ad817a0ab237fc6750ec21bfa5abc6df0dba173a0e1c3df0386207c3e38b569e1f1e741bf921c9e071e6c92c86dd0d6e1c32774c4bf262d1ee60f887b89d1b0de494e47b98f720362743c6e3162539863ce8bf096af07b40a64b0f88821262577c7970d05278e29780570835276e4ed8aef13c60b44587424796ae091c12a824f1e91394620a89f113bb17ec3c249db93ba0ba416989da93bb2ba416a89dc9c9f33bc15f866113e138ee9c5802524a2013415f4e0f848a09447ee4df1841a0b026dec053082d19d63c786749b571ee406b4d81a0e2425c27e8f0a9ab3170492e40dba52e036a695c5bd111533de78990752152140478741b78e2206da65ac5b11b792d5e82a8b571ed1326e027806c980b353c9ef8d6a97af41d484f84f71e1d1fce30d863e87370df490e41bf8b1a1d5a0dcc7750ed219f20dbc2c5075e098c3c9864d036e0aac0dc81bf266506de3fa87f3102a206c1cd81b725112f061d792de816f02dc0024bbb8f361a0a5d8c5e509ee03b48d84aad831a06447834a9f955a2a7a5c5ceaf050240125b0d0771d5e) (ReplayFast.packedGroup 6 0x217e9988d729087166c2ce8e211b2238fc07884d110be210c21a807d086e396469b933118f930ce5f784a923523082302c3f70bce1812604c0010bce1144446ce25089a37d2228c45108c6377226fc179004909260eb848b0ad1000624d82490b3e166c0008c0309be141e8ce84e3818a287c2558bee89bf00042cd859f0a0e300a10ac1dd0a610356256897a8003138c124800101aa19541fc821509be22346e08c4889bf0924271800101aa19749dd40d58b3a126c8ce8491018a148461c400181aa138c12482150936137c39083f50002467459d81d7136a2f8e38c8568800309243ba8b9f0936138c3428655000213b4449c5970006330a26fc49b0b3a307c38c856917da075c254919d0caa306a06ac4e3000213b4124849b09be035429d853d070a224c3ba865d0ad2075c9dc8492912746740eb856910b31dcc3b4870c81ab092426f849b042a138c39083f501aa467459d80c5099103560008dfb01aa092444984df0eea2e7c27693b089bf126c10a80d50492000427184ed07f2216429084df0922292432a8c7b11da12bc4d548598b3a126c42c84911492195450e84af183521662ce853b0a7a139c9258b87070a33bc6c88dad0656343a3edc49109261dd498546858ac2158c3ba93108cb305fc957449d8b3e2f7c4c489870b3212741fd879715e630ec3c240018492167c2ce80010cb21a146008bff1812134c2c38cae8d0b30cc32c8249042a1a8c29a85330d091a8e24d8991132a319459d46858936085412486590002151472e8685233a12440eb83f50ac62cec2c389b48d0b196472e85450002092406a87750ac2161c5f18bf68cb3092406a859f0b36167424d8c191806303c29a8533150e308c342919d033635b2000c24901aa08542cf859b093630cc0008c03181e14d42998a8718461f6c59386850926148432c46858b36167c60181cf018a287c2578c2110b20d441b18cbf179919662cd89a30b3e300c4d2875d0926467429387750cb231ec71a86a317120bac74e86851441000600084e381aa09245f184e28003126c10a8249186600048ce8491018a0fd459d84c991da12ac4bd4001842a0924619872901aa37ec2cd865518ca134c7108e3f099237bc8c080011cb1319632a8c4d982612a45f34c4989be31ea619c59d093609242cf8c01186646740628c39943a12ac5f64c338b3a167c6008655185b306c2548bec97c738842268dee967712448ce8521081e075c38e8568965b149c3c247218816124238ec71d0e42173a24fc6552339107e3178e4c84932cb412483f701aa08546fd859f0b3639246f7846109f625ec5f78bdf17ce10fc22085350a66134c28b8a7117ea041c01b87db093e107c0a08b1706ba38345bd85271c6d2cb62ce8bed0492035472484611bdd298e2ce859f1801127e3b181bb038a1d7424f4981818a125a449ce4909f637ba3edc36510b1092612487db111b167c2ce8bed180212a42558c1b1a1a287243dce0d083e37ba3edc2490b3a2fb412483f701aa167c2ce87db0aa6156443d8c010912223471f8893112b12a460d48938b3a267410a859911262d5c626489381aa37ec2a18cd11bdd223606a8771277216642fd8c430f0921ee2dd843f08291f6e124859b0b3a3062124c0d5049237ba31bc59b0a0f1954258cbef09523082124c4b10492141c31b8593811e1122283c4b107ee08546fd859f0b36166424d81cd039e07444d18c030fb6215424b8527081e141c607850109ea32cc0ae81a50b25141e25887db0492144428348598ec606ec0e2875d2359164e2c991f10a8921563bd84890a611f6e258859f0b36300c0e7849b0a42140c24b865518422fbc2c884ad03ea287a31bc4b10492110c31b852109361f6c0f08783092d1f6e31b8525049216640f1808b19e91eae294848b03c518de6fd84b10492166c8ed8449011618dc63a846517dd18de2f084f509921eac417863708ca00b420246378b3230b40f18529083e319a283c0d51bf638fc65e84f509921eac41791b708ca476c63e44b19bf6141c27687db09921eac41785890a2218dc06a8249096216646218cbd236e119420f8c7d1c1a14a48d747db8aa6035471f45079bf6035425885530a0e13d471f45078c6e085406a824909620fdc2cc8be71322118c23287db0a0e39623edc3cf185a3114a0584310d4f30cc61a8ba7072630e2340c4a9182518de06a824909624774271846518f9160e0078021025112c606a8dee8493189430e8621049210fc258858309c6167c5ff85870c6a30222c1c4b109c6118c2cc84ed0b0614dc24e8c3b18c9160e6fd859f180e1aa4604849b093a1e5c34044e38b3e2f7a258c0d51cb1092630e80d51cb209242cd863317dd092630e86251bf6167c2cd85991842300c5f7846308d630ec630824909da140c6f284c90956216c50f88a91a1a2cb429388d50b2909262c787970ea103566fd8249084a219443d80d508a211ac6ee8c61010e138c2588de489c71484281855319ea170c27144b1884a49fc0d48b2d194622a427c91b081ab21ec4328dfb049210942cd859d01aa31842c18ddd0962215442d86371bca1a2426484d109f203c46518d83061e470466d46378a421f6a258c4250b0637740438c3b0cce167c2cc84b101a6013c01a89c9014a058c0aa91ab0342078c6dc848b0e662f8a2c1c4250cce)))) (q (q (ReplayFast.packedGroup 6 0x7e4246854482bf138c05d876900021a542448ce10aca12340eb85c30ee21c1c08a874717221e7c2e585c90a7615143a7900709561d8c50d8a23144a27544fd815f1411138e05d876900021a54244937719c215940ea848d03ae1dc45f38ba10e0e1514271879708a1138e2e585c911b6330a246c6bf00011226000850f017600043a4875f03761d742ce848d17da165c44a8c1f181a1a943cd879f183a2f2c2fc8761091223444128aab06c60d5c542874f170d092624882492339123605d80010d2a1db43b4876b0b32126c20f8249233a156c0bcc7490ee21c1c0bc8596883f085424b41798f5607cc2a240bb800202ec20f848d02f216d428384e30a1e1a8a283c001091a02ec2cd848f00021234287800102f202ec5f385070caa1a02283c6910d2e16647a081b527b21a9a0bcc48d083e02ec000849b0a0e18dc28789910d0a31ec59d843f0b9e1ba40bc887a8d0b02ec000848d0a1e126c2f391a9189918de1fc83f707ea1c82283c48d0176138e000859b091f143c607448d883e02ec000859b0936123460789a3091e210c20786bf0c0a30ca247c48d0b3602ec60780010d7e1234271859b1346269463d848e89c7166c6048bee891f12342cd849b0a0d123620f849b091a1a1429087da891b107c24781d7091a05e43b985230ac9123e21f841f0176000424d887b091e1dcc3ba86930e32138c2dc897b0c8a3112271c3f70002173c3028c450da22f9a247c0bb09c6123c08a8be689c71664000841f09c6126c43d80bb0c0a123c4c844e38d2a15940ea81d910aa3d02247c41f0b32126c269856503aa076442a87850a4e125a233c59d1b9215fc5f6441f883e126c8fa441f8b3a30b2208c357119a22e4741415f86ae484205dc15f0de202ec27680010b36167424d8c190822123c20f8adb08ce1b4c2f3811517d9119e349869519c1107e2ce8c1f09da16642be8c3f083e19547a084670da5107e2ce8c1f18362fb49fd841e891f10440af86f109da000424793e30b8613262f38644891f02ec2ce8411183e26744cf859b1832057c37884ed0b32126c26491a918362fb42cb8c47181230e4256862f0882154c50e8c37018a123a264c0bb0b3a2fb400084ed0822057c37886d30ad6165c623859b0b3a02ec60c80010d2a1a4c5cf84410d22104460f899d133e057c37884ed0b3230e431b8655091a306c256862f143a30dc247c1f5233614fa208c59d0176126c000815f0de210445f6874d23522252208c59b0b3a306438c899d133e13b42cc8411087e2fb42478adb0af63724264937717560ec45e58d0b0a7d13266e4859b0b3a306438c84ed259e139c2af8cb7075204245d58a850762342c5e5448f8e321d542f381751a121a5496785cf18f606bc0e781d113ba125a208cda10d2a1a121edc17f0e4a0ea20afc59d01760f6c56d815f150a325400086c5070a307c20883bf24322f2a208c0bb192a16741ed8adb00021b1460f857d09da165c6e443db8176167464a80010d8a3c3c5e584110b3a2fb41fd8db882bf02ec64a80010b3a057c56d899d133e166c60c86a50ebe16640e081bb0eba1b1c36286b91e1e307c63d8bcb08220f6c0da8bab0912231c4688813104a0e6446182eb06a20d7c1aa8b25170e423c1a482350e39122639d857917d90f6e3718b8717da0d542bc8dcd07b510462ce83bd183d057e2ce86a50ebe07040dd875d0d8a307c1e08c348177057c20880ba88cf179c33d44118b36138a03dc3df00f61be20afc15f017605e442187730a5a09220bcc0c503c207742cc849b0f0a05e41fa840f0002126c264871d0bce19ec66141798a621574248415f8176123c42140bb8176057c24d887b000216640bc85210a4e10448ce897b08ce30ec6f78f410c0a19ec6fa866717e5119e2cc84251c7e310c27787850ab23922228cbf709da2b2c2cb857d07723722208c4ed02be05e4290849b0eea19542448b9f11261a120bcc49b02f102ee24d80bb02f3124c43284968177119c000815f01761c6424d83f50a42149c208888d091211442b4868502fa05e43a68c370049223638c80010b32126c8ce8c450f0a1d340ec856488cf057c05d87190b32126c6e0865507f6125c61d8b2c88c716e42e586d2822b119c23140bb82be126c000888d087e04543818865188a179c05d44639bd6118c726411589da22342a2886502be223422083f709da00042cc849b092e14842938411188a179c36985cb0d263d040ec8c3d1876159427b8597022a30ba622c4670c6e30e661d8463188930de7218df509ee1194660803b1905223624d919d08a2302432a9181111930d62be930f19b1119e23084671be918de2cc87850ab239242128dea82bf126c0af86372339057e0af88978a42210a43dc65d081e125a432c4891087219443d415f89da057c42185450002057c2cd89a3093604e442a8896908700042cd849b1346210c44bc497081e181433d84b090bf36b42128d9a9087268c1fb86c718f5057e00088430d720004276885f0a8a1a5434b859b0b3204e442a8f4107a2337c61a8c2f17120cac0af8c3690bf000434a8599276e04e442a8f41187a13dc61d4843893612548ce86550b36308400086950d2e1a1c25488430cce10943368d8310be166c2ce8ddd1bca318407884d1112e10da42fc59b0b3a217c6ee8de51a4a03c4268889700f9) (ReplayFast.packedGroup 6 0x17ec37693b8848b013c213806f00724d0c46789f30a3a20ec1228a87109a10642dd827105860a3413d8b5d0c1a3d8a426c51d048a031442680e703fa4362426c47f141611641618b4c907720ec97b90d8884f14744f98427164a0df49b6483f8ed62fc241dc83f1651109e42684071756126c2598d3517962efc5748b07160a214c428883b084e14d45844bcb8f3e497a5dfc04f175612cc20c85bb1a6a04e46ac80e301be2d1c426806103f214741fa8bbf0cfa1dc43cb886111b64bc4221859511b22eda5dfc649175b05945114bab909a14745a392c102ca2c3433f864914452e9606284b301cd2e1e3ca870d0d8614f253cc5fb0dc24ee2511ca231c3629e25acc7410c7927ce5ac80e526d64362122cb87048a27ca5c3ce8b04a639ba213c3fb084d2d665ac879b168e1a0a5bfc55d0a2d2d6635f8dc4968f195432f4b3b8c32186c3c24b25964a3712596c2dd16192c9e0e681dd26c92c96397819b13612c7615892ef151127661dd89d8962748242e7861f233d0d061a08f2695df4bc40fa81e301ce027c09a4adb8c32187c9434ad18d8e17b2434d31d10d22b42135c26b0cb64a1a568c0f505751b0634a84e88d6f1adc36085ce955b4c7407a424d955a09341298f56955b3ee41228ff695231e6c0be44db89b616524eac61f13a92a1e5438f4f049a3e82543c253048a3fa2505ca0b04a609147f64a0b9f5609347a849f3849a3a02172c2e513e60b341658a0a93e727cc1718b46950b17842eb90f285eb1a2c17a497187ea08342ff8971232529e65118f4b049a3e12521c67f03362bbc3224a2384a6383a50ec24d1fb527ee3b5877b0d052756544826f01120afa4b8c9710b9d26fe30e890890cf04bc433937a9363030c15f49a380d600e4130499d818a1954259919c91fb187c62548d1a26a1b048f848cd826e37a2465d20d148626fa464c8c9051635d2464c8cb1ef20a5c75848c78dda3faa18bc31706222102461c0e502c6364a460c5eb015922de0f1834b01ca058403848ad88921114643489788fe3f4a222cc73248e11122adc55b033e164244ac22d057d224e3718e8c81b707c41dd809701b50e1e1c3937887e30d5416983f0911f09b4064917a911b13ec694487b8aa61432432c5a325b5217e3cb926690ab4b5418348438b6a18f2410c5e70c81205604e84328feb1a2407693a48fb707d40d747ab946e2a423b0c03723091bfe3c7881f104222e445086fe8e7707541d4473988ae223a390c2c70162035a37cc79f07c51b4638f8fac8d7f07f49b546b38f3e2fc216cc26d01120b62353cf2109ee434a351cfb71e2d1a4e395822285e703c417946919dea1bd477b46858c3a1122340d0fd21f2108c87a46698cd2078a335c5c70b721912333c7730a6118de1de83af174917762ee85d70bc245da2ccc5d71e45141e2e285b70c79138e1078df089bf0f4409d8e7d09631b8c1a5449d85f20d1a246d2f103551226579867c85e3368c6f98d4f052a09f41788c5e855f193c1574467955a399c0c78ea288a337b400284210226382a20fc5e315a21aca1dfc79f0cf90d6628e80cf1fa509262bf8635253d05f65798682822b05f426f407b806a4692000c8430b3a167c03d8c0100021a943b181bb038a1d747e981150a6a14cc53c8c071ca60d441ae855116fd045603d8843022a00046c385bd049202ec2a6424980f6210c2cf8d870b7a2ffc2ce8c010a4e04542cd8c0300020924369871909390926421807b0b3e197c7e9859d1802000424d87090a6e154442f8a7916fe0d641aa8b1d177e351c960918282bf0c441d441158b6201ec6c3884281771e6c3cb86d280f7167408a8bed112e045424d800101761dac3b4876d02be01ec383859d17da0efc5f3897b12fa1dc41248545083e04e4245816311b62184661817502fe1e5c2288ba0877f25ec4be85050492107c21f840f02f31b442e74115800202ec383807b02be1db43b4876b0d4a1d7c0dd875d093605e4282850f04924ddc2b28ce1022a0fdc21f81d503ae179c3a38b910f3e2a7c1df853510f6173c1068211136225bc4da891d069e23f42bf8488877f02ec3cf8a9f0b3a2b6c2338c1e82f3000405d870702be126c0bc87970da6179c33f4179800202ec383807b02be166424d83bf0e92311c3698c090aa614ec3b6876b02f2107a1dfc07b0176000424d9313022a179c3a393a880f7166c05d848d00f6167460c8351077e14d45438363179a1e7c61084af26da287a1dfc59b0176123403d859d18320d44378876b0eca1d7c0e08545077e2e24420855105d6087c2588bcd06c22c9c5898ff316b22eb42718a1f095e0b4461088c90f2e1fd4612881507660e62271c0670a890efe2cd848d00f60d5c2588bcc80f7123405d859b09c60efc61287990f2e2f3403d8c20877f123428388c1104a22d440380bb0ed2166c0dd81c509622f341df8aaa896302ec2cd879f0961138e246850701760004352875f0b3607143ae84b10f2e1e7c61284e31799141e00086a50ec61d7437d44e38ed222d445b8807115a1ce41dfc3bf07662b745d6918922da0bac6788b8880f70004352876303761d74333866b00f5123605d80010b361c1c61144898e764afc555415f82be166c24d80bb0ed61db400086950b3a306420f85c30ee216645f784ab0952287c61080c50f364674224808f0f56)) (q (ReplayFast.packedGroup 6 0x2c9c2988b8e83ef07dc5e7890083ef2ba447b410d8faa25cc47788ff021a1e645a6836903ee4782086c3f507f21824111887f06d2243c4d788dd0f0e1e2c48a898512623c3c086898a8f171e1c3c5920f120d1e2e0f689288f0f1e1c3c5921d124d24a617380b30c9611ea0fbc1f7123d243e1b486f88c1307b446e890f129a256c0fb8f0f12ae1e24907837b1252182496889548c1302cc253864b05ce182491748ff92e61f545d6890f11fe2f3e1be920e975b1f5448f8bad12e52d36934890e8fab25cc3ea8b4c9797167c4c44b4d969a1e7c2db85c524e12d3647780970306007c00880a30b6e171431f89af05c23ac43188b4c8fab25cc5788d0b2469064e3208ab6825f07a44c48963120226542cf80b3078e05a409787d5032504be1fa83f9025a04bc5dfc9530446267a5d6c1f726d12eae4d9878f135d2e3e49b89b3135e24044cf86091f9d2d761bd920e969b18cc4c14b2d8ed20f9a086c60902192ca61fb83f9195d2c162db85c50c891286250898895271e648d992229517247c2bb89a4950f12dc5dd49f3824e145a4b8c2f7063d237633083f507ee033c24c48d183aa07340d748ad87ea0fdc32a84988eab1e5c3aa87750cf91fee1fb934f12f91d6632a84908dfb05d498f45998af215b44d4442985ba0b144724373819e1d6219bd18924c10b8e0f9811d035d0a0e17b84b0848b16c42de848882df05bc08c81ae804f044c12283d3004e2d1c2f688d105061e6c3c287fb24860dca141c04f07ea09140138b4727161bf406185ed11a222b49219193066e01bc01c8ff11fa610a467f8ba503ea0b8c34187970f3e4c5c3fd8599050647a41d4428385062a4c14883d71ce90a0e73b8f8f1efe0a0c7c446fd80e2058c37e48d18bf6109c6c388b7a3264c7237ec2e30dfa009a2ccc2e3048a009c0278599080e490c0e786fda5a22cb44f045998dfa09142f69193004e2d1c2138359115a4e2c2cc8fd308520a2c146828f11a22a2476946fd804e2d1c12283d30226464c21387fb0f0a17b41ac88ad271616647e984290dfa47a47258a890cf20db40388cff07511bf60138b47048a0f4c0899193084e1fec3c28fd30852084c2f686fd0cf24ad237ecff3262d0b8e12286fd116e009c5a38fd308520b8c1098253171d23461a88ff28ff7464c2138b47115a189c3fd42e3848a009c5a388b71fa610a437e88510cfe0efc53a889705c6369470848b78dfa0914013931d24861cfa3fdcb47115a17b49c583d302261fea456d1d306b2467a3fdc3592326050c2cc82731a820e7c1d188b68dfb09140138b4702261bf42dd85fb0bfe3d2467588b288534c748c98427248e033c2f6938b009e0fd4467803508511bf61228d87248e187c98e9193084e17b40678027168e4e2c2cc82730dfa187c7f982728dfb361c98e91e9009e059478d88cf1fe233fc6a083a88c2b07cc3fd42e394260b8c5db45ed99de4c7469a4599809e0fd4005934308530cdc64d43738a6e01c2013c04f048a10a403880c3080e464c7e9924700de00dc1b980270c3e208449e4027809e091421480710186101c8c9859906de47a421388cf1fa6491c30a806f006e237c9a18373004e17b437e847f115a2bf467f81b51e7a1e8237ec8d927920c922ccc245085201c4061804f080e464c037803706e6166449e45ed8bda2c622ccc245085201c40618e4f009e101c8c983d31fa63fcc92386150226109c9a182730c4e1e1446f85988bdb0b7c58245999d661c1c3d04429809e0fd41228429263a08340678cef2326109c923833706da3fcc7744429848a013c7e9840701862ba4397433787a607e4030833710c10dce02780391936030c1b98407a63a334c15f437387a6013c01c806f1936030c72781f910c2082c1fa8fd32326491c213833786da02349b342db8f0a15744f941998e961d143c241798bce2c4a013c2db11ba01c4543919302f2009c0fe8372804f2a1c8c9817906de2a1c7e988dd009e233c1ac833719de464c0a1824507a6044c0f183f50bfe1854213806f006e14840bc85330de2009c923820d080e311c21481b3033110a638387850d8e189c4b84337848a2a1c1ac8fd30c2a464c677814311ba01c4027806f006e14840bc85330de2009c92380e503ea4674314833703321b1c4b841998852095c1288fa10b323bfc7dd8fb5033214041af87f488531a8c60944078f2a23447f74337950e464c1b781788607078c1a083a318de12c20bcca8719de14847e988dd00e2013c03780372326109c12292470c2a17fc1ac820d07a6044c1fa8545066e09a446f8407039605e4181839f0b9e1e143d086cb0a2e1d2c2f6417984d20f4c91187a10f0a1c7c0bc8324880f050c1e981e306820e8c19287851d661e8219bca8719de2374027806f006e464c0a18427048a0cdc1a58351184e3f4c203842909364c5a214c60d085220f445e936f0df90cde46e8071048a237c19b82d717a90cde5439193066e3f4c1229317150e237402788cf112e2f3c5458bf30c1a0d7c76090d108b2439246ec245150e3f4c9238cef2326050c2138359041a0f4c08983f502ca058c95581e301fe02349b988dd15d305949bc4a87848a013c98e8cd3057e030c5d68070941711fc6444245848a01c46eb8bcb13d927ce34c84e890a7109c1a64851896619fa426c797116520ee2908516884f) (q (ReplayFast.packedGroup 6 0x19f49f186a2825f02cc1fc8d09123e25f40598b290ad61e2c0eb8391017a0ca41758bab115a04ba175c0b30f16072c17591f712e504be4778099025d0ca64d983290f221292194cd0b12e60bae1d880b3165215ac3c5816709510b9e05e899485ab0fdc1fc912b22be13dc79b41e98b6e171432040b3934a07a405e80190b7e0fd41fc899512fa15b416a82e7093602cc68689890856251429d85452486088c033823e816725f4173849b13661e4447780b325490b9e4d98791017a26542b68391003e171419489890a9e0bac439864f104a251413983dd250a23ba16ac97d132a15b40868973128a0b541948989085612845e742d5821a251400f83910b8a09d44be856d00220fdc24d842b1312267447783fb014e026c58541e983d225f44d782e7131223745d583c7136626942cd8713143225144c588ef0ece0b5425688a10ce907a64be81e913120b9e5d582e7134a0bae1e389b3017a2864436899485cf192c4d741e9817a0fd41fc84a30ef6380a0cbc3f707f215a4623856082db45bc89e84f522e902f605e89b28263000c4d840bd832e04c41fa83f91432267c111853512a624041ae81e9017a2eac4d78399123e05b43e488bf232d05b629a890103ce0fd41fc822325da254a05ec0bd03de4bdc4b940bd87ee26744c4835d025a0e6c4d2859b15d20b9c403935d043e490c4a280bd0f6205ac0b6891f10fe258a173c81b05ce258c1758399123d0bae97b897307622aaa173c2e7123e4bdc4b983bb15550b9e2c682e683d314d448083f507f2088c4a9835d025a0e6c4d288ef03da07a43e28d3c83d323bc059859b15d2201c3d8847b19e205b41758d1712c5065e098839b07ea0fdc1fe89a511de12bc2048197065225f48a38988832f04c41fe88ef095e10241cd89a5003e1714262856b0b1a247c4be84b7013a05ac0f488dd115a251413881d70e421ed43e68197076a48544b1440988120ff425f4409826226bc4c58bab07fa23bc2578ae90736269436a859d07ea0fdc1fc8607229a456c8b484090a9626248cc819b092112be26384af135d131e250897c898b04c471883f90d9e048c28b43fd82620e6c71889a5028e1ca427683f507ee0fe436781230006128c4c4897d081210b48a4914b1e66449426284c700620ff472244a59a1625ca251c3f507ee2c9a23dc91f15d223bc0b580b30f6110ce57889728737161c59443998b1a0fe436789f285cf1e5c00f80110e3605cc3a9851303661f6c05342cf9fbe1352124c3f707f222149c7870f151507de061889482630e6448f82490a6a267c4db81f7078204c20fbc59d123e26cc50c878915d224dc30681f7135e262c17388ef059e26242519273103220e441e88bd0ded0b3e1fa83f711ba29244a2897d01c60b3c5b042e7931607a405982e708f507de49b860d003200441fa83f702ca01b44ce8989081243741b086b312e504c61248399123e26dc4d9878902624e244b9839b1312019c47784a5129904c612489b3073204c448f89b70f1226bc0fb810d128a019c47781e9016612bc16a9205270107de4c5806711de0ba42578a76826326dc3c48535133e181c4d78131271225cc48f83f707f219640fb89a502d610cc03388ee826326dc3c4891f12c60ee49c4897307362f2c4c4838102d21c441fa84090262147e37a90ba895310cc477439b87ea2374686895506522514477849b1a750e664d9839b049104c625489af271225cc1c0896314322ba42e281310df60d5c4a9806711de12941cc89450c9e209c3dd88d2873308b47a4413194322ba445f88b510d6204c442851f02620e64327812b12a60bac4a2822d068d12a650c8ae91316181c346439b936e2f8c4d2870f0b3628643c48ae912fa0e6c4d7898b0c5e221444e8607095219ba1cdc63512e61e7c1cd463597c618d44d242498492247c4c289a517c7162437e4985849226144d7891f17c618d64be83f710e226744c4842d12fa26dc2db85c507ee191431a83bd2221128624d8329094121c647780b312fa26dc2db801f0b8a00441fb8645014e21c49714be3a5a625ca5e7d2f711dd2efe3cf921c94330fd41fc86d50dae2efa4c2c9b3131626dc48083f507f225f4254862f1432150c3fdc22312a509264db824912f902ce05980b1130909264d987891202079c0c183f907ee15fc3fd85950cb2258c04e82488ff716dc2e286451cca1fea5d6c71b0ea52e3e1fa83f7169b12d425f8b27818a1262574c3c5079604344a24a8b934a288e32c89629317192c3268985931223744a2494785d20b540868973128e23ea4abc6590b2125561fa8d0d11de02644be494797f6251a219c2dd012e10ca4a6c91f01b623ba05ac1db0f09001e01985e508aa02d400348058bca3902179c5e10d160bcc40288b118b51ffe37183488fd30cac17987ff0fd2243a4a0c353128124c60b983a4883f00cc27a841e89a316742cd84d092532fec4b9491580064a1a39dc2f706920d1c3b9873a921f17d46834907863606ca47fc7730ea123de4ad82231341036e16e80da848f288c123487f803e17143eac27125cd1e2e1fb83f917c51e1e367875686530fd41fb875883ef2a2c4db410d821a237c4b9410d92e61f5408681f725a6247a0fbc1f70652247a304c79d07c50ca64778f0f028e0ca400c85bf07ea0fe4907926117560d441bd876b047e) (ReplayFast.packedGroup 6 0x4a1482a824985ba23ca104c209049226bc01185b70b8a1e6c9384209814a0fd4011814d0706431c86885f107f2433412186f10e521b1486a86890baa08243564249803e1714138814d00460e0c052900f209609e485c414d83d224dc0a689af05060b5c124428380461e6c00c85bf047e490c141897305962512141ce4700450926011897317f648d20a6c9af126e00640f48011049201b400c85bf047e0fd4686924312a625141108945014a008c1fa83f913120ab43fb87c710124d4c4cf85370dc214c4480812b03de0532124c97300320044036802300320044037879b07162fc20f4c02306de07a401186e307ea0fe411182e683d326bc011889303d249341bc81370032007c2e2801100da0a0c94241e980460de41c48e87014a0fd4033812f8852081a052c12f120207a418180a50046006400f85c5002224dc1a989532496224c17b924d04e64a1403641e983d226dc18180a506a2008c49b835312a61b8c17541e98b6e0c0c2e287290c7e02943c683c503d204bc01183f507f224dc48089af0a6e182c4c58631133e45cc79f8e5922aa227428d824886070e6403380a510e20c0c09788ef00ce2402181c0d303d2008c00c801f00220fd4053830300d6058c0ae897d0a720e6c14f84b7115a075c3c58d8c8737004400f80a70b6e17141fb8641097e2a5a181c01101a6007c05381e907ee348c4be41e9825e0d4401181e9021a25cc3ce8bf117f6238c16388fa83d30c0c09780230de207a44778947135d07a61cd88dd060607a4011439b88520c0e1cd893707360c0c9268023025e0f1c44982cb12810f1e47c82cb11f50c0e097890106a20f541cd81f901860f4c011801f0b8a16fc49d879b24864a1432b821f0b9a233413986e3060602dc3864283850609ca1cdc067073304bc48043899252008a173c53d0d9226bc0dbc79b0e19065e1c48972825f051c1738351004639844b98355025e065c008801900de0e641cd89af003e171413980231cc225cc4a9930712c625140db89b687330fd41fc87fb0a79065e0a382e706a2008c730897306aa065c1cc839b804614cc5c386e312a50e660118b9d05d5065e01181470f360b9c1a88e6112e60d542db85c507ea0fdc1fc839901c619149c3877b0eea1c341cd853d032e088c2c788d912950e6e3648022873317142db91ce86533fbc29e42eb8f2a3b22173c1470032004403542d58eea1d4a0f4c657150d04be052835512a60d44052835f126e008c17b87ff045a0a0c0ea801f0b8a09c41d240bd94ba1c32059c6e3069902961a889730c12008e4be82e7017a04bc05282e7004626cc05e85c90b6e0fdc1fc81e90da60b542c785970cb225a435480b322c244bc88d84f703523ce20f4c2e7014a07a416a83f707f20ca4894912f09f23cac1758ed721ee0fdc148906e86530fdc1fc832922c2140479a82eb1dca422c148910a86530fdc27a84f71e720bac77590930522444a16ac3f707f244ac8af84f522c907a605282e707ee07a416a831b1f524434145908c83d302941fb874d03d244b487b83f7052641ba175c1a91cc907a61fd82e682d726a4216898c814b0b9c05e80a5025f15ac1cc8b29025d029601183f707f2288c0b582eb11ba07a41738023017a007c2e2896307f60e6c05287d50b2102961fa8d0d003e0044194891f014a25547d2439b85ce26cc05e85c90b6e1b4c2c789bd136d0ca60b982e285d72694216898883d302f42a2416b82d626ba097c12f0af20ca4493416da1923afa0b5c2eb02da0b9c4d980bd07ee0fe432c816b03d20e6c1ee874d078e16449348d1712e60c3418983572096413c22b86a687bb0e6c0f483f907ee196417389b3017a20742c892691a2e25cc185835720b2414c27a904a873707a41fc83f70cb202f42c741e985ce16dc2e281e90c820faa0f4c3f907ee19641cc416b82da16dc2e2816b03d219041fc83f70cb20b9c4d980bd07360f741e384f109860fac4d4894f0b221c6c8b641e987f20fdc32c82e7017a17242db86d303d21c6c1e384c3129e45b448d85910af60faa1e3c3f707f241cc8458457214105ae1fc83f70cb205b44d9878f07ea0f1c38d8953044645b417b899b122e2a4c0b5897287d70fdc853873921190f761fb9093215e115c83d43c782da0b9c4d980bd0b9216dc1fa83f90da6141c47b839b8d5218bc857416d873605b21d8c7730ea50e6e16f82c905c204344b992eb11c90e662b689a482db0b9c05e85c90b6e0fdc1fc86d30a0e0bac32c85990b1e18cc1fc816c85d7008c4b1416b82d615d41dd88148047008c17340b387ee2c148b3402392fa0bac2e485b7017a02cc36983911366008c00c801f0b8a0fac2df83f507ee0fe4354857907320c1c1d8810d04ea09041cd89b305d625f42bc8399076225cc05e80b30b1e165c0cb876924c10ec650c87890fba10444a9439ba2ca45c489f9153216e40dc7fa868f01e2100420185f50c2e3e6a1ccc3f507f2088c05e853a865315ac37e859885d702cc4db412f825e15fc2bd8998825f260c2be8978816702cc1fc8d0905d63994121812f0f16075c0e580bd07ea039c2a28e030a7605943b5877b04462e3c2e6867d0c92091a175c0b307f2342400f8011015604bc059878b03ae072c59480bd0b920fd41fc80e70a8a380c29d806702ca05743b5877b044624cc8f08b8f125e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6034892c8163084410780d3247a02c406a8221075e259206ac211041e034c91e80d48163084410780d3247a02c406ac069075e24aa034c01704160834007824702ca01a2058c791015e0844105820d021a26ac16980b111c207bc1b188a7103e22e40a588e7118e0dac4758ce5063d02c64d5822501aa02c2112c35119e502c605780b105a60c0a110c0d30422082c3628383063d043600e8211041604741d6401d84420434108820f01a648f405782631222082c00e800f044a0eec13f828512ba4bac0518e72844b26b41cd4221821a09e413b83f882cf231c2a1410d8422083c069923d021a08840b3895c8443084410780d3247a02bc00e800f0402028c4748395058e3a3a086c20f041604341da8f5d044226b41e24221841e04341da8ffa84034bac069410d8402034c057810d124219341648225075e244c685832f07ca0dec1b488f512460d44482890d044204b436b880a844b02bc08689210592083c7fd410d8422083c069923d015e4bdc08689128403007400780a3123a0ed41cd41678422083c069923d015e043616283f71ff5034e057810d04c6034c107866b02ce4082086c10d058602bc105820f12ba0b143358b5a82cf083c10580d3015e098c7ae828f0c562d6a086c10d0422083c1d28173135904361cd80d381a60b0c108820f077a0f041fa89311225034e1618211041e25dc06983af0776259c498892481a702bc1618977058a083c069893f021a08844ac83c925be259a086c0af058625dc162839881a70b0c4bb820b01a60d441b5838107060faa069c211041e02bc0b3826312ce0e940b9826501a623c4010820b001e0c7418f810d0d92019c094410d8416084418f831d12ce043428683c912b20b0c4bb80af040208344dd835721623dfc7eb90bf217208942f2843a82cf0b0c4bb8211041a083c7df9009201a0cac4ac8397149e26ec1b1890281a702bc1618977058a083c0698bc112cd034e161897703e202bc05880d3058a0f2c108801d041a083c007810d074a0f240b989a702ce256405189250b360eec04b8e891d6a0cac19685af07b10fe6057820b041a083c7b58f5d054a3d321f5c959120626ec0f787911556052c40f43ad87020c721cbc211041a0ddc3ff42cd8002370a161c2c30b72171c16692f70c7e0e5a161c3ad0b72171c16692f70c7e02bc105820f12720b0c5ad43c98422083410783a7074a1dcc77043ada6be0b321cbc0af0416083c1648b5a859b0b341058211063e0c74197851308c50b361bd82cc872b244404b88e8859b26d41668211041e0f041db896112622472166c935015e23b416689b5072a26ac00e800f25a6028c1cd43958b72171c33286310c7e41a2057c943041a083c58080ae865f3c3c108820b06fe2fec18e831f0d92160a057c0af12860fac20084ba85d3410c1c99000815f250c1f5898707fa24d420089ab0c96167c108820d041e1c049c582b911da0fe43bd876d0eea02bc0eb81cf25220eb44a8896105d225d44b742e987920844106820f05d21e4c0f8904320023f341ca8397065a0cbc4444401841a083c8e943fd9286083410791d312861c04105820d13561efc1fcc8ed12860fac253898687ef0ebc1dd891087eb25dc1db895c87d7033c33084e287bb4b1c7cb439b8416083c1cd83c5078f39dc13d8f5c878b09dc1468e928737082c1079334873308347e3438b82460c8a1c4c3a503962cb41d3410d82fe04321c2c211041e48f2181c7910f710b9e00880c507a2050c3768b11193e2bb404180e685cb2ab4580414b8dae04b43e388091172052c51086fb020e4dc216bc52119dd0b2e01885e123fd0abe1d483a50c4e2202156c7030e0e1e12141c6770cf23d02124ccef0413109c94e41e98dbe18020cbc19714a642342269074832f422484b845520e105ae2339248829b3b2c88a818d1e490436108820f0e4a0eb2052c2e513b5008e2b485630e32165a00fc1430dda38a200ccea920de11c48484011821a0064008806f021a007c052802307f214e449b89950c160e1486890ed09ee057478f410d821a02941fa82070706008a086c01f00460b7c0cb801f05920b8416f810d11c904be0fa9348803f26bc011814d0706007c0978729036e1dec011879b0b6e1714919401f80461b24104801f132e0fec4bf401f80461c1c0978729029a0e0c05285b7003e17141fa8645040e49941389014825f0824011812f0d8a1b244cc83fb130504be0b58023029a0e0c0f480a507ea28b424d8249129226e44ad879b025e3fbc4c682af134109260a6843302d609241628944849302941fa8023029a0e0c103412f814a0fd41fb899d115a073c65f812f12e505ae1048023029a0e0c05286f107f2092414182ad21da05ac54290f3059633a20b5c023029a0e0c05283f7055a439446e86c502d50b2e1518243014a22a445886470fce08a47208fdd04b63e12156c28308420822141c209004605341c18243014a1bc41fa83f921ba436c2eb82830d8a437c34486ad11561e9c30783f5014a0fe486d84f50be6169c7ec825b1f010a0e1fa80a5004605341c183f721ae23740b5c16b130509260868023029a0e0c052801f0b8a0fd41fb83f90cb209cc15689b905064a14124904c855b2374011814d070602941fa878b03ae49b425a8a2c850704341048023029a0e0c05289b90842) (ReplayFast.packedGroup 6 0xa7a360c2190c890fa61f48baf2122113483c46b787a204dc03b46b383f2030c03b46b184ce05ec964919e80ab015402880768d57155c36046a98d121332277c0391181137e0ce807686f30de426f8f4309f63cb226fc4ef09e23cc21bcc96b1e890d0607280df026e0de49258077085a137c1a08429011a0602353c08d00ed10ee1b5843a8d3342ac83c84210cbe421233dceaf1d4a108432f8ea68b6f1dec2fd80170831001600285b68a9f00142a74283800a0a0a156c005055919a60028b1c8c9f001459d42db800a0b6a0ccc00503310d0600283408a37001428d464b800a19a216cc00505b118d60028854829f00140a744df800a137a318c0051f89080e00282028b5b001434c45a5800a3d022d1c0051ca115be0028fe089cb00149374451800a423a201c00519d50fd600292d487db001499f40fd800a03f21b0c00508050cbe00292d683cf001490b41e3800a23520c3c0052451044e0028d3881e700141fa40b7800a03ca03cc0050f0901de00281e2808f001434c86f280571e5c36282eb0ee61b7c2568750800b01e42d285a31a6a00ac0c384510ede1df4272800500621f4c2108bb3008e31a46ff80770a7a48ec0a381650e1a0fb470384f701da228c2f14077805600143e98bb30b4a168c69a842118d2011c6ff84590bae01e42728031030e1144276850f0a060d8470b8e07105220cc417868901da216c3e1889b0f960b8c26691b503ce1ac2015c0771766318c03c8ca5005637f40c384512372140c6f380b7115e1f046588dba816f01dc03c818708a22ecc8dc84ed000a02dc0158dfd0c961ac43e586f10f66367205bc02b1bfa17540024079830e296c22840778c6a378c2d2854c808f1e043b785a51ac616b2015c02b18c61ea46ef818708a21e043b785a5000a18c453e81131bee376c5d98de30cf62262015c077005600a4023407780f201dc2b74047830e11441f68de701da044c6ed80b7008e193c6ce8005049e08141f987a30f5a1f7c3f7832f121e337419583111b091a8e345832b1aa646843e541e783ce219a346c6d107910dde1bb83750a85193e0c384510a1e235a318c1870a1e11422f1c5d703bd152641a885b0a91133e2f184ce8adf377c53d8d268437086c95b880486c3175c018840485c746dc01888a283b720142f292b70435074e1b093ea830f15bc171856b03a6076c0c3864f035d061e2b581d303b62a3c0c342e38ad6076c171856e8b4300d40538577802601b22b7c5770c6215ac7134187830e16845f78bf70ade2f9a327c56b0eee1dbc09387530d8a48c22bbc1870b422fdc5f78577159518ce2e185b50c81061e31981870b4a193c2278455195518ce6b186328c9f061c2d28ddf08c232820c3c7810ede1a0c32785a50b42061c2218ddf0c9e16942d08187088611bc48c8c6c8c9f115422e844f0b4a318c48c8de2830f061c31ac7810ede1a0a0c3c6350c3a16ec0c38a830c9e37fa337c009194d193e31a861d030e00142108dde830f11745d981868c971a243458de71cc6361231ac76f0b66171c2e184888c6716842d291e50c6637dc2398c628c6711b42378c848c6316843188ad3159615b456e46318b4229bc00e8be68c2f15645bf45f79eaa08b4567821704320cb420484e28beb059410345cf8d8e1ae41e445cd97761b6c1fe45cb934601c2266c0ed09ee13322e4cd2d060d171623990788b7f0e0403545b780ae332a0d6c4af035916be048862904e1169e06680248b33028453445838d2a3954911451d8a3a12547e9457f8e321d422bec76f0eda087c66f81e322fe04dc0998ced048115e63bd876d0e19153e2fb89dc80230044548454b80222c4a28dc01115dd05e600881788a0f004435b424580220912271c01126411376008876080f7004403d44c780221c72244c011091104560088114891b0044246417d802205f2262c0111c75130e00892f2895f004497844ad80223c0a254c01116ad129e0088f12894b004495944a3802227f2250c0111ba912760088e3688f7004471a44678022291a231c01116a1111600892f48877004450b41bd802206f2219c01118f510b600888da885700449b9442980224dd2060c011018110460089366881300449044237802208da201c01126091006008925887fb004457943f9802246fa1fbc01123290fd600891f087d700448f1421d8022087209ac011026904ce0088132828300440a043cb80224642012c01100490f2600885ce875b3e74513439b873609dc961439b9ec209ec73f40f581ea11145258f5287330844106836d149d0b3e1c788c5059d0e5e66f8a5f03c502d60ec80b4800f13bc00343958bc22232197c5d91cbd0cb609d849c860700046b042d380023782168c0011c5d0b0e0008e2c84cb00046734263800231c2112c0011c6508860008e008403004415180af24a1052e2e584dc821b36244c040d387aa271a058c6950d5500762bd90b2801f02bc107800f0162098c7fd80af003a034c162926912dd035683184ef20b502c6108820f01a648f44b0400f8422083c069923d001e0ebc4b0400f92de08040074017818a4672007c00f075e005c4b7400f8422083c069923d11d2003c4ae80af05a2082c4af8fe3013601a6747827f1ce5003e00792d30039003e00e80d324d2003a00bc0d324d20072007c0b100d2043400b800f00d5)) (q (ReplayFast.packedGroup 6 0x3ca336c28d05163b44146828b1d8a0a341458425097e3b2a23ac2770516054c923847523a63f4c80c8d050842405a23ac1530cda0a2c13b901702a6491c25c8475084a3412336cadb08fa4a1a211c4030c8907ee5a782df05922d020a9c1fb02a635d4336827905263d9444085bb22a216bc7dc878101c6005c7d98d8708463e9a3d1c1e700d519b60fd81531aea3e5c13e8f5d110216ec8a885af1f2a19b407180171f1e361c2118f8a8cdb07ec0a98d751f2e09f43c08f5c82c309e41498f6482a7054c998816101c611d40fd87f70cda09e42128f628cdb054c998816101c611d40fd87a30fed18fe2d885bb0b7a0044521415382c207ec3f381fb0cda0a4431f83c7265e4e9c044808d0faa039403b81531cf2187c13780130f8e19e433b84b3065e1fec4598419084239ea3fdc61f04de4cbc00d8013001e388c201840106761ba40a247c783f619b414883c7265e1f5473c93a70112023407280770c3e10843e38e7a8fab19b40fd82910f1b39fc2128e788cdb07ec1e3932f011a022400993a70f1a039403b8f890cda12cc2108f8b0a52105a336c1fb078e4cbc3c68f89274e022404680e500ee187c21087c71f150f1e1e38279052239c20b0c1fb0c7e1f5433680950086362c6c9816102a6080a336c1fb0c7e19b40fd863f19aa39dc13d8f5d265e02240468d9302c2054c03b47d583f61f5499884750fee10947ca82791ec51fde7c482791ebd1f560fd87d50fcf3e541488e808fab07ec31f878d0cdb09e41488e710cda4cba3c6c1fb0fb90f1650282c513dd07ee0fd83c501c60f140fd828f04ee0a2c3c68d8f20411efe21091068f1b09dc1459331203e405c2109019009e1e321e2c7bf05160a340fd8ed105160f14147828d1da64cbc04687d509663b140448c5d01ca01dc2108ec70a5234d23eac28b051a0a3c76983c5265e3b1404680890c3e31742108ec701ca01dc3e3cdd30b6219023dfc28b051a0a3c76983c5265e19b431f41fb8eee1efc31f837b03f51efe3bb828f05161f1c3df85af266245444409119223e005c2dd84231b0e441a3dfc27705161efa3e3c77704ee0a2c6e5867f26621efe23a901f084a405a3bbc28b051a3b443bb8eca8f5b1f1c765477d9166361a3bbc28b051a1f1a336c1651b2511e64598240849b08f42fe8403116507ee147828b004e07ec07092f701ba0f9c3b684970cda16bc998830122224464883824d08f2461c58f466d851e09dc145902108ea407c80c93e90cda094c80d8479163d07ee01a8dd725a24b4c0fd92008e7307f4073463f8eee16bc31f87ad1f1a1efc9b687390faa454444080e3002e16ec7c78d870efa3e2a3eac7770f5a35d4997808d011218fc66a87bf1f2a1f5413087e701ca01dc7c487c988421f247c547e78c7e1eb43eecf8f084a3e223eac7ad0c7e009c3e6cf8b08423e223d6c28f0f7e4db43bb85af0c7e1ce43e6933122a222040719111002e16ec88c8d87220e1df623c877d0f591f4e0fc80e68f9b0a3c31f828d1da618fc3df8777265e022476887c504c2023462e87c71d96039403b8ec508423b1c3e4c5ff1ba51f1e2128ec48f8b009c3e1cec708423b123dfc7770f0218fc3e18cd50eee1efc6ba47c38eee1e043e14301806a013418047c38c7e1ddc147828d18ba3b4c3dfd32f011202343decd930f7705540b180768f5b2bac58347a98dea3b52180c881010a16ec180826c8eef1ea431f8f5d04f639dc3d687768f673e3c3d8cf890f4710947ca47778f5218fc7ae827b1cee00d466a87770f4609823d4c63f04ee0f143bb901f04c2013480b878d01c6109423a478d84ee0f1401a8d210f191dde31f87a91eba18fc13d8e770eee1eb67ca8f89084a2bfa3d4c63f04ee0f143bb901f202e1094071901c8c7f1ea413c828b0c7e0a447388f6301c63d842128f5e8f57061c12047a98eee09e4145863f19920a447388261006a1e8e026878d80d6058c3b0c1550e43080c053463f8b5e18fc390899d26da1d841458291266243641308e811fa61e1673d84211cf11c8631f936d0ec2187c137932f0026371439086430e361e5432085b103ca098422882408e4318fc9b687612662187c148872107ae0a2c3c587850c811e2e5a482c917a918fe3b0861f04de4cbc0468089274e003c3bb863f0f16066c3c687970e3618ec130832f0f1f061c1e4478b802609843c7878b17751e3e007877503ca0ff4427875a8f1b18fc37c87610c3e4cc4148872107ae0a2c6808e810dea1324742478b9186364c3c4c15500ed18fe3b0861f26620a4414587211b960f8c8be879d0c7e0eb43c2c5e71d021bd474247618ec223243be87848603003c012824102ee0c04157477d810a09b4007803500ba118c3be82ae8f0b23243c0c0851add1df617e80248ec31d843bbc9ed0df2375a3b7c7970cf91c86390828b04f20a4c1488f5b1f0e4cc473a4767895e01da07bc0f700491d869b690d88e731c8412882571f291c867bf8277051e0a3480690c526623ada38ec7310e6e41aa389c2dd13d11c465f28be121351c3e7b88eab052e4182380c1d103c2039a37ec0fb0289034e0698ac087e728dc51d87aa87df0fbc1f9907e87374aa404a839b1ee20a0480046fb87ae2dda37bc0ed031a00a42a487bd02211bce0bd86d782ee009236ac35506c62df2229cea520e2114c837465f8cbe) (q (ReplayFast.packedGroup 6 0x9e40b080270432003c998825f0d52372c39f85cd07ae066c34187690f2e09dc99e87c48f87038c3e1829304f2058401387c92072338c21290268f9301740078085110209b4313846308cd1f0e071816126624d7c13c80270432003c3e185cd04be1cfc1eb863f148618744ce87cf1b0e1e3a3e3c00f08c60eaa3e1c161266209e40138219205a24242dd861d002e361c2a6878f9e8e40c22dbc5b705d632d48c080171b0d1cfe8079013084a4042354cb5d15e21be4354428b8c8a1c541e44161804e086400781610f1e1f2498e89b10e7e0a2a339c7c31da10a2e01387c90ce6003c10c816113621f1c15f82bb01124c743c784b9051621a454b47c786f61f1a339c00f043205844d88217198a138a26bc4d70ce51e3e3e4800f004e08640b082bf0576075c4ea821709c60bf430f878e8f9b1e6c2e7815989521c320a8c15102b201da3e4c25b004d1f1e1f083e3039e1f623e2c2c70f6505e61eb8179146d1ece50083b7141d0b7632781990c890b1e16e82c716720edc5a5446788ce4d8413647b1a03e09f488f46a98d521ec41638b6307822a823d8c9d7078228a2391d01704fa43fa343c3ab0e46054a23ec68707890b8623e877305d50a2e14582dd05c22ee2157c085055e09b237ec73d04f61bf23d6c08301451ea67df827b1d111e3e91186448f1b15e49c3478b96ee0d745354785801e075c0e784a7035512860078797094219f2211cab90dea3a7a13bc27705ba0b1c5a583c1153509de21182768d230a4c14886908d1b1a3414982911d851cf63d48ed087e70fcc13c82911d211bf680f86f520450fd610f8cdf07ea0d0c32783c8878b0f1416e82c716811aa617082c9139a0f044fb468d9d6e0a548624687a57616bc334cd9f052a369a1f9ceb704f6403216fc3f305be05e2011c0230b21178e59c83b5153505e63c582c902f111f636287950ea105e61ae8b3082c3066c36d840882a7003c10c868c804f009c0a98161010a362c0bc43c7802a13120bcc153078e05e423e82930f6111f67dc84251f450f1e0a981791f1e0a4c7d94153804e054c23e8e0524860f1a23ec02702a611f401a80e31b1636640408ced24da1cf22a4c1d7039e06ba266c52700f111f6013815308fa195c6768d6f250a038402c447d804e054c39e8ced1ade33b401a84c507a6038494388fd0cd205dc07d92230c850f760d381a100ed05860bc816107b90a3e14783bd07762b62211c3bd13b10f1e0618adb08f908de06183d3014205cc68b83ed046e01540a081330df90a3e5e483c1157d0a2e50a82df140909de4e883c1141d016632b8ced006a13141e988fd0cd205dc07d933b0751009e0bc8277004e1f9c0a9805905163fc43c2428b82f209dc01387e702a601647f882910f99009e0bc8d75078e09dc1478e79001e054c02c80c30fce0f4c07284211cf6009c2f68529051601da158c0b707f10a8653c82ea851f05e46ba815300b2030c150828f0fcd0a8639e82be851f05e41488d7504ee3e2402c80e502a6030c1e383d3001e10843e48f8b00ee009c145c08d08c62a2213bc1790fce1e340bc87e705221f720ffc04f1fa6101a02cc1ff02f201641488e811aea0f1c30f815307a639e42108e7b009e17b415b93ef0a4e09dc98e89d5238a108c25c4277801e3c6c25f857d064d07fe0bc805905221e3474041df8b1207fc03b405982f23e547c484211f16013c0a98059263a105c28c817904ee0f1c6ba93bd1f1a3e5473b861f0bae4fbc2908ef91f2203b427b81df1052216c2a486a91f2611d47cc427782f21eca02cc1791f2a1f340bc8f9504ee01642ff8cef0a3205e47c481791aea0f1c30f800f05160f2434393bd1f1a39dc9f793bb1df23e442f1922709990a2e0bc83c71aea4ef473b85e71f323e2484193ef27763be47c88efd054246da13bc7dd02f30a3c1458179051a3b4c88f878f02a60ac498e828b02f20a3c13b9021051a3b4c0428d8b223219fc8c142b1851605e4147911f051a3b4c158878fa1fe1094071911885630a3c145827702f240840a982b1223e0a34769808507a6003c87f8421220e01646778035265a272425787768a3f051403b44758bce495220fc51f221105e623a81791b1e107a2bec5e70d5a19120bcc475083e054c0bc857d24861e022bec17902a6195c3418475083e23f41e9800f056218fc2be477783e621822bec085001e00d40268d99004a02ac07081770986146c8c483ed0afa1bf220fc41f02a605e498e9243096e1dda20fc179051a0a2c0a98ed1083e1ddc7f887c28cdb1eb4768441f85160a34768825302a605e432b84750c3e0f4c007866d0e521e5c42f86ad1daa1f1411884010b5a3b3420f8ec48d5b18ec3cb82830e821e3a336c28b051a3b440a9828b051a11d430f8ec50f8a08bc11885d904a6108476393ef277633bc7358ecd0a3234cc32287df0bce216c3548ed482f311d430f81530cda030c23e817908ea054c33686ad0c86021447e83d3001e038423183cb0cd203ec91146ad856602141e9800f006a038402688cf098a04cc334417982a619b406184750c3e11f4145828d1da2054c33680c30f8a08c42ec828d0516003c12e8eb71d8a00cc32187290c6605e476a86f505da10843f18ec711361ab435a86890a023b346888e6a8f8b0a2c14687c488fb11f415f466d88ea1e0433640f38952) (ReplayFast.packedGroup 6 0x2104677423b80aa08ea2b7c1870add105e1648078878f004c1e34005800a105a343cdaf00ed19ce371836f05d519a615180af07a601e415f82c90bfa08fa32dc6ed0a8518460c3823e8b9b13f41bc45b786f2140452b447d8c361c7c1e443c780120f1a233c8650dd20f22211c3290a8905865b8816117a1107e0f28078883316b428b43f387022aea1e2c03d1b310eb607e922086ff1b541bf4387973a01e21bfc35d16d90df62a7841885931bac37383c8858f04cc03b42bb822a159a14ac62500f10a4e03180aa8523173c30d82ac84fb275415d427b8c3e0f2213bc8650a8508e600d814483cb14ac2a14179811a2a22051c7050e1601e2013c23904ee009c051827d0cfe0abc0bc92bb03ca27b401c80df015a16cc1389343011a1b420f2c3bf0df20dfc0cd417984fa08e413b80270146479c13d81e5077e05e44f6427d847209dc01380a31bae37149b68039015a0df42d9934304e205e495d427b910216cc8f34239801e009c051827b004e028c1e9803914ea490462080ad018608e446686b30b6607948cf808d04e605dc262427b807202b40f284e3057e005491f4277804e028c32441fb8bd219120bcc1fb0f6205e439141fb84f20a4c81c902702f310940718ce282c30d7453240bd8cb610242fc82728147009c10b81610146097c13d92bb0d1a16bc05e817908fa0e1c81483e10df2364c03587690eda1e740e581cf04da013c1d6815f09321cf425e91831a9905e613d8027014602f40b0821726be01740bc867f10a2039406f92bb03f60a546e8911f21fe0b143df41fb98ba0b143394179a57616bc33481fa817b009c12f80a304f61a340b08219001e02f43548dcb094209dc16381730bf212243b4879b02be1a444e240bd804e09f405e827b10a2058405192bb05220a4c64080e501be017410b82c5165d02f69af816104fa019c13d80a305220a4c640802704be4aec12d8179165e039406f800f072e01dc02e806704be096c53c82c90a521da405e439783aa118c16c42c980ee119c2948dd3003616ec0a2873b04dd0b1620b8d870a52473403b4179940e1a340bc82838aa2150a13ec27b0526028c1488ef51de2109476e427b804e097c12d80a302c2085c10c800f0b6e0fcc14183970f52108c16282c9083e108413e804f27de172c1c3816302aa372c24688530cf209ec0158a7905bf193c322427b804e271437e831105be09ec804832b078a026c04e89ce85bf3a4c75a82a506561c4c59842c5814616dc1418423072e009c12d87a90be6097c1f981610432090c007935f00ce017416480e501be107c2eb842104fa0adc2e68077088a214c16f86650966105c6c388b30dd214840158eb303320b14069854509da145c1878611013a2eda308ced51d6a1cf4345861085bf0b7c336ca790bc70bac321442398ba09ec69042c9814616dc14182c887af0f2c060809285930e5c20f866d084a09ec80e42838146009c12f85b707e6096c0b08217001e09e41488c551d360b243548dcb0d0e19e474a84211d2e013c9f785cb02c6123413b802b138a1bd474f82830e82153c20042c9814609e42db82911d363154013825f07e60f5c0b08219001e4d7c033805d0e7e039406f8e9508423a5c2e68077088a118c2f182c90ec212cc6c388b300563acc211476195860ed45cd45cd8a52374c20b85bb0b991cfe05182790b6e0a4474d86879d32109474a45b7804e05849d385af265e187c009808d011209bc0a985b71b261a1c368c8c30f111a1e0b083871b96194c368802704b60864007817d233a1dac3ea86008c7f07cc0d542c5858a291459b8355149916de033802704b6097c0b0861f04de1cec997808d02a6022400d8013274e086464b86530b6e009c0b0932f011a187c13781530432325c007863e8b6f039403b8645028a1ba4201441f9d8a09ec80b43979da209ec80f427d9d8e09ec80c40a382c2009c10b800f0d0e0e5c2db80a3039607540eb87ad010612bc1f6804f04da09f2051c3970b6e058401382170f92372c15780a303ce1d8403542af8ee21e0c33e40a382c6009c1cb85b7042e1a1c6c989c90146013c0d382af04fb1ec4391873f084209f488342af8b6e27240278161004e085c3e489c31b260e5c6e584a104be096c343915104da0abc9c3873b062227143e7841f21721bd488047cfa186447c88e912106c61cc43c5441f8842107a3e4cb5d070e4f0a2dbc3970d0e058401380e30f92338c3d884250e450e5e343809502c2009c10b93310b6e1f3c12d825f0152029c1e280830102364c08e81f3037a1adc0aa8077072e0bc42188d211afe365c1fd8321054a0cac2878b328fab105c0b188608f87069c3e147cf96ba02a22dbc0e30b6d1f161c187c38a8620ec2a245cd896619022dbc687004e086400786810b6e173431f8a431b0e1ece30e899c8b6f1a1c340805d004e097c10c89bf0b6e066c340801727ee361a340c681220a445c21091028e7f407c80b842120310b7e16f8a068d0f058401382170432003c3e186a91b961a1c2508277058e17e424487691b324cf2343c0270e7e1f0c0b086a91b96025410b93310cee19e405480a7198a020c040825f1b2604740f981bd0d6e1a1c163874d064210c431a42c7858e1ecc16283af13d51a1e34392e711651cfe3e181610d52372c39f867e8d530dec354473f8f86)))) (q (q (ReplayFast.packedGroup 6 0x11a422784611dad1f6605b81288fab3b6414090248a3f079c28f457197de2f9c2b88aca8fa740bc1408fae8dd31ba430045678ace15a428192208f9f0f3c18347c982ca091a167c2c502560b3c9169243265d1ece0138ea521c63db2162c2c50cfd1ec600785070ea11eb6004801325f602b200fc01f0a851eae13887a9811a1eec9a14333804e0cca3cec62704dd1d6e5468a648d0f10bc3e993428ce31e6c122937d0cfa1c3432885ce8b4721647f785a28c6f009c62b8d7105363332260c3d102861bb403b83a300f10f5e7509057053a4122199c4c120f10a667b4905705324122162c12b01be03941628039015a16cc19983d7098b038c259c8cb004e2dcc90643d7811a09cc13881770cae1312199c2af03ce387c03b42c581c61efa158c637172a0edc5de412b82560ac433f87ad0bd219143d982b10cfe1eb423c42b181c604ac15882c5066617a497b820b00ba018c12f802b0c8a187c30d861d0f8e0f5c2578a6687af1f1c03183d714ce046453443338f36082c465867d048a49943118823066605ec0a944b1846a1eaa180c26f04da16ec4fa42dd804e34641438d70858b04ac25982b125ee009c033805d04be096c07184b1168e361c8e28d350bf6154416286791166100c4ea8301050a0b747fe4301804e315c750830106f90b7601382851ff2346433882dd08de400a162c12b096612c412d924301be0394071806300ba0ac415782c5119512c6095825b04be4bdc0718067004e081c2a185450aa21a1c33880d3013a0b7e7578ea508423a9a158c02705623524095800f20b612c482e825f14f20b7c0db44b1804e108483342b1804e1ea409592f7004e12cc82d9067056241a433b8679084241747e985e9004e3524033805d04be038c6c38d3506fa41242fd88b30aa20c0638c82dd0ce2355469142b1860241747e9905b04be038c69a90490aa20ac2180c42120b50ac6751806708e219c2095c00f02560ac41c18adf01c62eec30c86530af212b426442b182560e0c3df812b00ba003c13082b1177640ec1ff85790eb612c42f3869700210ac609582610f7e01a430f821b0f36018c02e800f01ca037c2be87b110b21c3411686dd056105067bb8f6f08423db2095c06300ba04ac0a0830104ba009c33f924326623c343d685d10ec219fc4598479098703740708d0d133a4ee4261927c8e7f11e433f45d18f3a4182180c141025619fc06e80e100c60174007802704c2087c66f80590602146c93e85d086034a1410f8cdf0cfe350439f405980b20c023d4d06120ce1e76212905a8ec3009c68c827f19991c3e0138f7104fe40020a0c14106d604ac0348141004e098411685af0ba326743d4441f804e1c3a0a0c0690256050412e85d080d3009c20f8069052e0a147ac4069804e01a22e8d2430f5a1efc2d785d08def10940ed8f768ba3267423cc0271166361c14f4141825635040a042a78d3e0c7a0a0c12b19fe003c0a0924304620e5c4ce9317054e0ea417e83ca872f361c13bc027053d050609587bf00ba09843d684788257038c3df814104360dac095421ba74e1e72095d2f702820974921835101c61efc259802704ee1d844598d870f92038c3df861b0c8a179c2e880df01ca0174033800f0486009c1cb85af265e4b1403b801b07221c941cf8145064a14642a293490a4a33f427686f71a4604ac14b821b1d491d863b9814104ba038c3df867701be039425992f7001e18ec10e871b0e3218044ea8d551a6a107c3b08a6684ef050412e924301c61efc33c867701be0394259805d004e0df413b87c99e1a107c85184211ffe09fc7b7468781ca038c00784452691107e013933484ef019c20f414181c61efc33c867701be0394031805d00ce003c130821f19be05049428adb046208b42be82770c8a16d4193831f056202dc1cf863489ab009c8248ea1052e3da2158c32705620c7a13bc6790cee003c31d821d04ed050607187bf04c2087c66f84b31fa619e433b805d00ce4bdc00784d5046a1eac3e4864f00f2191434385450282150c89b87268d0f098410f8cdf01be0394033800f072e1a1a3e4c0670cb51eae31c863b043a105a26ac21f19be009c12087ab0b6217f4459871b0e320b749628d551a4619c426a47bf804e23247b58ea3053641a23d8c79b19e6098437287030c9e15f2260c02709811eb63cb80030d0505f63cb863b02f91ea67e9829e8f3b009c68c933718ad11362298465089a3aa23c4cff91a26415a3b0c06300ba111404983ea84ef09dc200473f848221343d5412b8a32037c07280770256149439f8a991c5630a470c8cad15811bde7b38f730dee3dea39fd04521521bdc84f4671a7a60dfc3388a6086ff0dfc9e7471f81c21c7a39ec5270921169616492aa85c7140417144198b4a1062296c52d00f11c8e04682728e3f037405b83ca810f021c24c47138c9e190237ec6ed08751bde61588632739107e1078397083d0b1e06e80e1006a10a404f82c68cd71e5c34880788987027c33584c2883f107c03b4141879e018c033868301ca037c25985430cd60504231809300ee35540f281b48dd73c648738ebd21c21bdc8744489889a3b9a16fc79b0d8e1ae436282df09111b9692d870d0dc6090236ac09f09851b469d585168283118c0a080768d53080c0554239802608e2348c54f08361b94200468da78e) (ReplayFast.packedGroup 6 0xda400fc545003e1e1a1b4c3690b6f0f4425a854321961e8424086ed052a112222fc7990b6e0d7c22f93431912120434282b70c861c6460280a28b6f1e64038934308be1a1415b864325d6432c1c7445f856e01c41af80df0f32190c001934a856f0d7c9a180b3056e059c00c833b88fe4f446c342b7809e01bc01b884706be0adc57a934301661e645058d2306760dbc53c85b70c66190c0cc87cf06490cee027806f006e211c1af82b700e202cc3cc8d230c864bac3a6874b0e8a0c941c7833906760f4405a87aa86bf4d0c03880b30f320d942268c890c3a117c1af86991302000c5c885788d3302cc22683650f32013c03780390d310d7e059845f102a01c41ff8701268611341b28c8919fe327c0fe835e88bf01c49a180b3089a0d94644879908be26042e4c0030c85117e9a180b3089a0d94644883b06de117c3428af50f32013c0378847006e16dc319932f0b920c9241dc07107fe1c049a180b3089a0d946448cff193e07f4342838f219601c41ff8701268602cc2268365191233fc64f81fd071e1a143cc8427231a190c0cc8e5d00e5105e1e884168e734454776818b1e751a6634c809100d11a66321844d19121a1441d845f262e0bdc797416782ce4b74758433787b62a4c19b859482cf115c0b345b78d8a190a22fc8b726710b2e001819882cf117c75240b382ce02cc9b68070822716dc83b90ad1e220b2c82340b3804e1a640b381130e7200e40378c410165206e1ce93ff060d19ee9238afd06e5044e0b381130cf51eb637184108d33009c0b3811314e619ee103804f00de00e403f45b7849e3f0c7e48f0105963f520b3c02702cd09ce31385b704e51356027884684eb05cc13a43e79e1613fc84e416782ce0dbc0898739108e490402783c78b9e12cc3d683c7263a1a6414e867a8713013c15b416780e2059c07287390613211c025804f061200e403884d5071e0f3446f83e70f5a1dac1c4881a8e73044c3df416780e22bd4007811302ce1ce441ec0390f7d059e089838f0f7e00e41848c4102cd1ce60608738907341ac783850120b5202e2d78ab68b9f419c405905a86a71c0c383864f17210cfe8258f0509ee414a059c04b01660d4c51e41138c920cfc0388663268620f441c86730f2a0bac08986df0b9e01a241ec33f0c9201c441c836f0f2a044c9a1883c822701c408982bc8b9f187c99785cf0af226c240dc5451c5233e440d433f867e01c49758838909b16f4275484388120afa014cea500523c2219fc649067d135642385430dda36fa19fc33f14e6135219fc33f00e24d0c41c883d800626c441dd32f00d10cfe1c7833f009a0f443cc8839243e24f4389c5e70e8e1c4a41cc7990c850af69c9804d2722030c15e47f58b86210a3ccc05900e11d6e0e681aa80570e0c01545f786d617da2a5c00f0a950fc60f783f0829f02040a7448d801e1232359c02714651ac601391d4849b126c12645838a12160a165c5010595138e9c584e288f71bb423d43f7801e0fda063c0c70d611a7e1e986b289f31e645d643a18d3e0e82095c21f0255114e27c87f487e319341f8414f8026053a208d1570821113622684532112116475545cd860a0ea2068c0d100ed0d6e7b6907905363a920e9c1d316de0d6c5e345778f3e4862279c00b0aed11ae360826086a747441a9435f86be20e2227c24d22b23bb422c9130849b113c126446589e6173489d436586ca3ac493d8eaa86cb0d94838847121350d96235846520f10d7e3ad835f06ca2f4241ccb0d16560d8c51f425384a643aa252d157094905864b6816090670d545c0482996462bdc584482781fe01da1a9ca6106a62942412c00f0181206e9a18af500de150c0f3844b1cba060240cd0eb143a414240ad051209611947504813982e2e9c1d98bc2900f1b4419245b7873e0c9213ac08d04e9141e52b85b722720de2244cdcf0b2909361269207091110069a18663098e1122122c63b0f2e100410e886483c733cc0c38cf30f2e0abc9be82450f1a078c28347ab81ca037c03b44b18f2e087c66f820d0961119e23380788f53027c05080248e7f15542c74113a686044c38d8a888d0f046409280248cd3140427c90fa822f048408b802489d303f427445d182ee10aa261c6b7011e10aa256c3cf100d0b162ac858e830f12b436f82ea8257337c0c3405982560b14324805889832e5c1da8abe849b44c49038eda80b3016412680e30f2e11e601383a38d060b3e32a865e80b301641678761049a0b140718035004e22cc23c829f009e130a167c24d00b2009c78680e30ba1016612680e301c20b1499880592485093616782c50c761e5c034861f043604ac343867701be0e8c02684c10e3619a412644c18f522a221d1c069058a086c16787970d0e037c30f812b24861eaa167c2c500d2187c10d800f02560b3c33c867701ca037c32288b30bce1cfc3d49243078e09cc9168807098201842a18451074621646db80768e7f10bc3d542cfa5ee33fc03486870f363504162821b025622cc39f8ba5018a26740fc87a915fa458c1674687858a187c09592670d0e4cba405c42120b9201e03786f30f751fee00781b1036600dc25747f7822a158a049c1d5012604d23f3c4af0c951f761d783bb15650e861d080ff060d185e30b93c48acf1c942b34469822a164a008c79b13f600442f3870c889f)) (q (ReplayFast.packedGroup 6 0x7a421d0a31f110346068849883d3210c35340b3911207a40594889a1323dc412a905087e304ac120414d829a0fc2442d0c32172109485e457390522b2c571857315b9206e10f8cdf0cf219dc40d863490870fd42d2481b846a0fd21a9c35327f50d6e013835a8d5b18e435640bd841e02f23d6c08d10351ad61b787ac8c6f003c421402b801e00aa2fbc00f0bed188e32e86b489ab059426a421b843618da15ac62305691e1e1b5878681ef084407b427b841e09ea348c76b0d211f0e0f987c28afb08342be4237813e08da1a0c3411125146e1e8851a8b4705b42d14011802219fa261c1f909851ab610686ac817b02f441143f584220fd23d8c7950f610ea657d8af882fb05f433f42ff85fe0ea2440d01705023b1243fc02720c23aac142900090e70ebc55a4625804e1892438c86f0322063c73440d381a6009c0b54739895e06c20a6c14d0e7121be78a90c1031a3ada436c61f1c464b12435ccc501524b9c183470f8e1e41822e2c5c504721a12434caad0b5d0ad615a842e8b8b164c2e2868490cf08b42a842e985d241823ccc76b0f3111f60cc8072875711f41d5452d826e1276164849c8a17142c2964829921620a2432d19d0926197420d486390de42521f3c3e7212d209e2d3843323390536413814c90ab0034452485182ca0e0c00f484f82ca2722423c165003d20fe2948542902b153c9dc4005993e00121f8caa7157a28bc56683f11539202e9e3924710150fde1fb92a31029202e4058fd30b6238f241dc509275d20a65fb85751849209e0c781911cd9205610082b88fcf04943f3452d8b5a14b22b6d31d136212e2159d24718e60dca079c20f04620acc079433d85961d2c3cc40d1819a090200ec56d0039015602a833d01a1202e9238fd307ee34ac15c43a5874a0ada230c4612502425a230d0ef1d4a118475547dd83ae073c0d547d18402467a2d3c0c90b4d1db6028849685ab1db416a47cf81f618d21d8c76b07611e8629085428dd340ac6aa46b5881e1ba20d2cc530d69067e0d2819f00ed14b68d385550a5a15c234ec21d0ea515c62d69224803b00742b8457b8ed61e821d2cd2d0e560e9c1d2869d1ca915b62b8856d0af62b722b1c1750ac5002600491c28f431dcc3bd84668f331dcc3bd877f08cd164e30e85928f0f0db400f475b898e15a20e9c1d310511c963ee8a0d1579159e9be929c87b705fc1ed82fd0acd12ae2558b16812f284c04b8aca8e271c4c5e983c115811c4e1de83bb15c51c365e18b8106ae3052318c1390c611c2e9d587250e551a9e164929c81130224353470197060d545e3435d86ba0d8c5b746d78f36016435dc7d10cf9113e36f844e8d6b120c03b46af881e14f2200d19d0802033420d445d88ba2a5404b89de8cdb41ac834873120c90a9e15384648cc714cc20c9322810f0204043425184a22822312cea11ff20a1482446218cfe402c1df45fb812e034a255c4ab13c1024e1a483470592077430e80928b8b022c03b45b7976e2d145fa45a98a22143c19345078d761b2c1e44465863e4fcc193432f8cae138a04ed239065e2bf204dc465013a026c4e944659592025c50844159fa610521ebc02707ad117e02c84b6882b154420a8cd70bf60d3222ec09d0136272a067c661019d111e20d8013088d113e370841a8897016405440cf819e0b02223c05927b6106a1cec0fb060d06061ce818088871ad42d486ae8533009c14c4401886612421d4c3a70752099c36b43b3a4a61d4a128ca250766280a126c24d089e1004128401d803a2b4a17dc2fb197110062378ee2878f07543ad401f80e2007c467804f01c609da1c7c1150ad10de6349853e86d3009407dc0fb104d0d7e02c864286131c4c32142e580b20b2c32142db8d9e0c9a15bc50706f213fc232416d8efe1dc4386406fa19205b403784551d750aa62f3864f16b1094e1298442852b2fe458c86071635059e0b38ea50b8a41d20b3c16708da11bc7584167a14e11c4756401982ce0062139c4f703b5095e3ca870c84a7188414a4029805200c40168e6684a33b6422e912683d3095c1288fb0836b34d49dc865d002d02ce1298f8280df432475c401f804e02cc038806f02ce006400f803918820b942d784b2803f01bc0598167003207a41af801f15a206d43148ab6836b4d0c19d807115ea198c223844909521204154939304e61c1c36481b50a7a0b6c33d822327210aa64d8880a84e7013490f832680df19243cc81e9003e01bc038835f01be4d0c32180030f2a4d2c342871905d60aa45ce406f803e07a43cc866c803f07a41af80b30f3209cc15b816715ca006401c806f009e01c49a180ad0b66112472e801f0a8620fc22542b78c9209ce0f4835f016609cc0b38ae500324d0c19d87990612007e462801f056d0c2603888df10150ade2db88c484e71e640f4807106be037c9a1864322fa000c139934b0d0a432c462820684e707a41af93430166013c505806f1a4600dc5c641e986120dbc22f82b703d2211c92083c683d30c2438483090e161c1422f8db30166059c00c82b706be1e6425a848104e631fc0f48c0500f21894200427386121c2c382845f1b660dbc059816700320adc9a18071180a01e4312827308020af40f4430980e20d7c072830908be02cc0b38019056e0d7c9a180710f320da41c788df0d33059c405801886d3) (q (ReplayFast.packedGroup 6 0x18e431d800f0cee0ea42bd85ed0cf2491c98e82b3059e19ec118817f01390af667793390579168614587530c890a2e30d828a8adf097400f4349884e0d2229bc03702ba3f02299c04d0a3b00d403644e98dc6095a266c25f108d130e12e8846836b013c2998539036a01aa256c08f0f791276233811288c312fc1f4445fa29e1dba216c1270a8910ae3b588fe8807057400f43f98b3a166c5f543f786e6033c33084cd19dd0f0641684048767098400f439f88ca0c7c17e839f07f10eb62d384a50ef6109c24c427d800a12fa0c0c661092a31cc8cf41778bd205dc443827c82ef00e42f483f70c3e05dc32b864082ef17a41fb861f22ba138c0bb818124461b0217fc5e9001e48ac01e83b3075a23f430f80850e360bfc09880a685ff08bc11882ff07910ece01e85e9076633b43218059014d0ece32b9180875b00f42f48915198a221c3e843ab8c7218ec24e43a987a61e5c03c8403043a08c47a441c383da1e441b181c30f710e5e30e882086f7001400f4359804e2b920a5c14b0a790d2e013905085270014149801e86830164805406d803e0014036433f806e43c2167c5ed06e50b1e22f84b480af14a402b42bda78e1db412041df83be09741c08d931976093c66182bd263a4cbc1cd42bda7f2093c1cb41df8706093c0ef86390f2e18ec143c68314860b3a0efc25d0702364c65d837b0706090c12788b3057a361c98e932f004e15146e984ed050e1134230861d0d0a122c62981de857b093c13b428787361bdc3d9424f849e0a1a14ac00d002a01b2143c4b702ca364c78d931d265e32ec034424f806a19bc2df85a08497348c15887a8848f0ecc192424584f601a2115c3730932075c0e781dd0cce15ba09ac1d7026907e6311824483c3188c263414b818626c40a58636836309c413686270e5905e60fa81b1023204940bc41d3810a4c020c9ccb526fe0eaa0a2c69d17b20f04562405780ae05120c0c01b05fa2a220bdc0590a9901d639a871d215d019e8538733215101862ed85d32159016e2f9822a803b1514002c005023a016c0ec80050c7e025467d8067004e35240718d5f05e201d432484250039016e002805b001e0b1a02dc005023a018402d800503f212320bcc825033d047e3df817900d1044e2a7841a820320641259099049e3f32060c32b05e50076802828721550016060810102aa14dc0fc81e103ae0014013801d053d040600e81f901ce0304013853700c21bfa060c01d02aa059408f853b0202019c030820d0226030c060835927222f141a5411380ce4e4c106805b085a044c11f91930b7a17f40c985308227019c9c9820d023e07e4420869301f6130c28e410182ca4db4033801d020213bc08f81650da2009c29d805902ba05ec8bc881c820305949b6806702ca047c368802702020ea46a24101804e007408080c3018a037414f888b0b7610bc0344101801e1eec0aa805900ce059400e81f901ce080c08f86d1004e0574215810102f60ea419f401d82ba0594033806100b6047c0fc80df003a082c27780ad095a16c42da81810a6e05b49dc83ad03a6009c40e8b21022617d20e9c06700c202b442585b10416490494d8341250d044e449839d022506060338061003a02b42d8820b01be05540b2811f03f214ec0e9939324824a6c40b842d1082060492341d382ca047c368936d023e14ec013806700c2007405685b501be082c277815d02aa059402c817b103a14846028193823e07e421684e882f7009c0e98b210ba2415200ec29501c6055410d87ab003a08340bd82bd068201a200ec0e304360a540b28059048e007410785c70b72064a00ec155004e14dc06f815d00ce047c0fc842d1642164400e87ac902f1eac06f811f102d0a560aa80e304361eac013811f0a76037c0b281f9052a08340bd842d057a164400e88411d5a3dd40c0828120050a5608f80e302aa086c01380df02ca019c02c8247114a164400e90a520ea2c841fd8294914b019c49a842c902f08347e9817b085a0af4349c69310811eb667b80b117ad1ea6831906520b6205c82f40b58e921d0c05a472396f22fa41ab8bb48db71b6c6d484328757003c1d546d18aa2224c29d44298f3214c208fc7ad012a016c368811f02aa003c21482c70f521f6c2188722856717b415947ad80b607e4368811f00c21232391c50302091b46368802701c6018429a86ff853e038c93e81b48bbb177437f91430bb6450237fc5d30baa45122e0c0e3277206d42e0807a8da31b440b28067018a14d469a80df01864db402c8dc5053d1b4602c806700c205740b286d122ba0c9c2f386cf26fe01a2368c06702aa0574007816503f21b441e8842d0f7e13bc190818109651b4602c853900ce0184007805b095a05540ae853502ca07e49b682bd164a1efc27780ad064216c42da83072772301407d46b78da20c821a5c347069617f494d469f84de16ec6e942c199de0b0406789f085531dcc3b482a883030f4435b80fb03011a761de83bb15cd060604681808c1b181c37f460b8c864fe434e45d18c1a182c613434f80ee03ec3d642bd80ce4e4491682bd0d3e16ec391417b82f6174209ac1dd020a169a02ac00f026a01541a748a380320ac2450cb8b1eed22764368068913302a40d387208ec31d846a44895845a4c72446c61d1a45222698b91828fab1f547cf415b82b6) (ReplayFast.packedGroup 6 0x90c00f8005097a460c08042f18486211a16ec325099a0c8215ad3390b5e0ad210dc0271e0d0606021818083b307641ae8a7e83b31c0454041d1868212fa0b6c0430e9a0d4a021ccdf079e07440ec83d1079a0bc424280270af635140b6843118ae350c0218cfb0656324468c82af1aee35241c98b6505ba0eec1de8aa316d61d340d7416d84360254013857b1a8a337c1e781d103b20f441e6857f02da0c446a181ab1a9213841958aa5075e2a8a0b6c027012a15ec6a28485079e07440ec83cd1aee05b437a81ab0b8d15fe013857b1a8a121466f83cf07a20f34187831b1a8635dc0b68d4906561bd45b483af16e9086e04a821a8af713342e8821a89c31384648454b80be0194012452d809e4fba242c0271ad50abe28086a2816b1a5468840238a1e0b1c24280230a7614f4383827d277216c42dd92550cf9008e1638485062a143c29085290a4e103c05a8023055e4f242968fbd055a003c25f87430b1e1d6c2f381b88a5b143c3bc8eb318610abe28783150a420b1c2428527016a008c2438005097e1ddc3bc8c310e9a0aba05ac0b5188d14ae287853b0a7a0b1c13e8655055900862909402802b008400a8119035913e628084f88a0f19a479444f98bc203ac3458ab089c3062c6a4427f84fe0e6a26fc5bd0e9e08fa26bc6890f9512de2c6858b0e5512d63a4859688fb0e1c2cb85910a8a1e542bf43878a1e4ecc3a48743070d1006021871e87b7003c2bd4399873214b21e9c6e71915053e021814e873f032458743699b32021602c8084860b068c02184de857b10cc20042a58efe1a42149c1f50da9099e0078738846f27941ed4181811209c20a6c00f03e61ce20a5c059198d021601380050c86007c042856f029a08b40a5805d00c6053425b8633073d021604280f30299052e002801f04b604c2079d31d058d021611b80f3010a0a4a079c14d046e49ac0798267262e05ec533906081e705341bd8cff0c86030c1e984b701e616c40a586612672225498e82bd03024eec293847c829707fc14f40f386f6083c1e58a8900ba018c1ff8cff01860f4c002861f054a0da40ff84d701e6141c18284e102950da638d834f0b9a152a13acf7103b641c20a6c643192e0da4002861f04e24d0c25b8275258a13e42d79331046e18ac16a886d000a0dac18587c5164e0b1c0bd824d02990da62f485b1000a187c13892c5002621b417b824107650b2e438886f1d7e062c78e42a58f320a9213ac237258a16bc43682750596139c4ab42cba74e12dc0028511192e150c2f482e50e0a0c9a13ad3a70c3e10bc2d79331192e17a417280030a4e126425a854d083d08de002861f041e07d432193a7046e4cc413a8271258a10bc53480770016004c68b92130a220b9417b852b06d108de16580c30c8607d425b861f041e4d1c16a88fd046e0afa165c0050c864e9c2c68b9d05951686107937727ae1fda283c0c30c6d12de2f38c96850b10cc00b427f84fe210c212828484ff12dc851827f052e109474d44b7946a109444042859d023d8c1428a3486670ccc21286b289631f4c776441988323ec42eb8f9e883317642f2913288070c9c08b9324869f4c742ff9338862b11fc16342a7809a01b2143c04d04b601b210ac0351c2907862058b9f09321dcc10a40d19166220c322827b0c3a202c92380d083bf0784233412380b2093c09181de833b2724635804900960f72091c771054d00ae0138059024600ac3cb86390c760a1c127800f0e8a19dc25b809d033a0c548338d4920b61084233881520b90c56578858d14cd06763cb800f082e00ac1e78e2308ce0bf42d48543042e017c0b181550b4e0d3c2bd4123824606743cb805903be093c153c7830d0507e600781f8854b12a42a14123854a19dc18a87410e36048c13084b1054d048e18a87150e361d0431d8059001e08743b982a50cee18e412d8601009e172c2df81230d6d0c5636787970ea50a9631c863b054a1e5c14342a5801e12a436181b6833b06742f68059015216340ec81d1035d067602c80a90b1a18ec31c8797033a194c152419d833a0164054858d14da0b06337800f035e00d4257419d80b229b4054858d198a1e5c0ce86c3248a198a0cec059015207cc0e7800f0c7218ec3cb858d033a29b42a184670e82185c3e18499096e05f2152c00f0a0e16820ceca6d083104a642083f50aa1033e67780cf1b7a0b0203ac1290151019e336807500cd04a60ce811d0346010c01d87a28087010c0d4803b015602a400d80050a2204a2021c09508620bc42e98403054a010c01980271aee350c6b384fb279a1f8c44d84cf0e6a3522152c5f519f6025421885d319be1de41e7877107a60c543a985fd1a8a36d46cb8d1f1afa1cd41528393167d17f667d8cdf079e0f442fe8d771a8634646a4832b07261cd45b545fd99f6337c1e883cd0c460cac2fe82a51a7e348439a86fa8c4735fc13c8d1c8bfb0f441e98b348beb33ec6988d6704f2371a201c243080517b602c87830ee21a0c33793f08ba70c6c2e8ccfb004e1d822e3cab91a9116fe1e485b9846a1a9a27ec4fd006204448fd84048b57272402683b2892700f419342b589220ad424943698fce1f62108c21127b202441b4457b8de6485223ac091002d08e611c808887531a242d542cf91723a720bfc74d0a1e11d444188b30c320a449f1409d87a6))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec27884ff1bca09ac11584730e6215ac04a859f0b36328c14d8cdb0322161443a88350512349405e84391bb902f629b815d01220c3c00f918b0362096c10c80bd057d06460c88db8852f148423f8a6284d701f40138d7284c711cc42b42218b36154c5f740ef8a2213842b891a70a46155403c407d856203bc11585e100fa08b427d825104561784077807d045a13d422c82210b3a098c6598bed0a4232f42108ca884c709a411585e101de01f411684f509da09ac01382630cee35b46b2850b0571098e25f800504c501f603e8264851b057400f83f3084509ae33c874b0c8503be077826a84c72e74172422181de09ac115807d01de099413185d504420ac2132c02718b1098e63e826504c63882132c5011bdd098e6f785e104590886280822c81df01f411580ef04c60b4c168828d0e520c7c16187450e96003c166861d0842088414b82650bd24634027849c851b187432285e904ca0a3418140ef804e0bb407782f4863f166c1ca846f09f621da17acd6d05723542176c61d0c8235b402c808b1aa20cec15cc4211aad08b622c843702ae34ba114c421045a38220efc46703be156426385550bfe08a203ec0270606038c03e42b1804e3542135c0271ab509460138d6883d7009c649407d804e01f206bc4fb0a0232da03ec07d097e0c0a03ec02700b201f410a8d5a80fb009c1358059015208ac9698d511ada346c04a80010b36071c3ae807d108a226c06b8bef143e2f341fd81eb25c61bd422140d784d2009c13580590152352c9698d510cf2025431580010376071c9228d2d0562094422a80d71ad21ed42c48849221e204a135c0271b1e0c0a134c0270605099e01c828684b3115c21a422d8676022e04584ac8457009c6bc4229844608aa0a4c65504521dcc3a0871b0c9202743ce8149036e09641c681f90a7908a631d86390caa003c03c8467095214ea0a4d2e70c7601643a287410c9205243378cc500ea093c16e81bd1036172a0a4d3bf0365036606c87b70291081e20d848b07d507fe0e8867d097d07c60aa82031b1507be37a8e5705d907ae0f88daa826300d40d084bc81e7003c032805f0799032e0078487009e0f32063c37b0bda2d4c0638027019600141e140cb8196412402e83d5077a0ebc0798131122a096c042829881e7030c1478ba903ea081c1f681ff080e33bc2078dd2819717dc00285f4818f2d4c2f68005015e03cc063802701960d4411640cb8186032c98e82b902f60214828825f0e21032e002856f04b641440bd9247010a01fa063c0af0bda2d4c07980c30486017403180e1018e4c744d88027080e3f9c6bd817b09460e441e58fcd213a410c83e80e905ea1fac11440c781c2030c00280c700c61764079856f04b6032c6768661025b009c32f40cb81960f2a079c1ef018e0014096856f01e504b61ea800503d6126c02c8267004e264c4c78a7f182641641ec881f0c1a151429e880914822e042bc812d004e4a1c4d88085043e415c19883350bb618b49cb868b0db247f2133c005045b17d400288670a79032e07d8322818f031c0fa81ef018600142fb80cb045e09a404f87fb0ade096c18f84650d360b943df40cb8186009c06584070b9d031e06180c683df030c1ea81ef0bf60a3c11680c7818e0174134422d87aa030c15c8085004e3f9c57e88a283df030c0028059043e08c4116822f03de07d41aa82690016006c135809f02e2099c2b7825b0a3e11942da83df067a1efa1efc7f50f7d09a6222826886ab087c118822d03de08bc06180c702e609a60fa86870b320b7407d802483df0eec1ea828f0bfa1c6c002805915aa28c4554879303de009c1aa83df122a207c042826910121ec49ae8ad68bfb0eec43945fb818626c415c8085229d17d64198a7e84a701e438c82528bdb17d42f686bf178517d6378801c8bdb2f1c46f8b548a5717ec4e04043808614aa1c3c043070d11f6021847c873b010c1ce41df8086077a2ecc0430fb108e602182388ba7010c3de41f9808607e20cec043033912b602184ac8113010c044449d808612720bfc04302fd0a46021829087ef010c1fb4179808605e2089c043022508ae021822a8ba3010c44c4055808601521a9c04306a5171602185c48ae3010c2b8433d80860cf2285c0430a15067e021819e8b9b010c3e741a5808606922e3c0430c610f7602183dc81f7010c07d429380860a4a154c04305510b9602182e484a7010c129430980860c222dfc0430f55119e02184668a3f010c28f45b380861aa20a8c04302a116b6021866a86fb010c1be45918086184211dc043047515fe02186ac8afb010c3bb457b808615f2023c043008d153e021854e855b010c156454d8086193a0ccc043033113f6021864a85b3010c16c44e5808618d2101c0430405138602185ac897b010c2724485808630421f5c04310c103f602180fc86c3010c1b041e78086079a0f6c04307d502de02180b680f3010c03c4077808601da06cc1ed01b110c612d817687a341a4751847120b5052e0a5854c879f010c14881b68147010c05143cd808607cc3b3435d8086003c20080dd01c20f2c07d82dc869f03ac27e4341a4720d3c2d740b18086148405843258486007c3e4832185e20c9498e80390486007c0028295065e0c82192c0430486007c0b18039015a16cc0aa818122ba001439084b28643) (ReplayFast.packedGroup 6 0x16745f68027008602f41348265005a00043b2875d0aa61564240847f04462dec1568bf5012e2fcc25f86070cea001444f82cf14e1025e02c80968133035c02182b104ca00b404c80d900b20fec2878a1a81b309a425f8269058e001402180bd04d200b406c8481070d036613282b108e2116405e802d1c4a1d349d940d7817a2b2c15880bd008600b41fd850f15a5010e05e826905620994021805901ae2b2c237807d0452392206bc265004e03a406c40738a4601e2021c59f01de2f7c0778bf3017a2b2c016807300862f9c0c88561195e0aa48f680d68087099405e8097000a29c4565802700860424649407381de09a413280bd012e0014565802d087e120423f839701ae2b8438c8073055a1512039c59d17da25ec01681910d9601cc0ea842881df00b403e839702ad03a60c68d6881b3009c0218c9281af010c1328cc1031a393205ec043036609a40168027016a008c6ab40b5804e04846b6404b856200b42cd8bef07f6123a021c269058e049402180b500fa00b413282b108b211c4712874d188e165c074826903be003c2f3804b0eb6103c0f040b5805a02f407480430b3e2f7c4bd80d7016a49e406c86950d9a10ca06cc1d70b3e2f7c01686951a22126205ac0e90086035c9478ba1024a2f9c083802d0d4a1d7c0e081bb0eba2fdc0a8802d017a1a5409280d7004e25ec2cf8bdf01f248940748043020e00040dd81c5038e4a540ba811b0eea29c405a8b2701b2284a05ac02d016a02f206bc97b0b3e2f7c09280ef0b2e035c06680c90d0d035e01680bd0d2a049491280f90b3e2f7c4bd80e90aae03bc2cb811b0086041c0cf852f028612645bd84330d8e035a08dc57d0236169a077c0bd12f6167c5ef802d0d2a1d343a480ef0bbe10ca05ec12501d2010c0838269005a167c05e8bdf17ce05b40ca87430ad2075c011840b09310656083804301d204945f3816d0b3e2f7c05e8269005a165c01181e082db19645d0802d0d4a1d7c0e081bb0eba32bc2b18bf702a3065456540e9808600b42cd80e90a2a01f45f740e98b36303c158809587f62fba03ec2b104ca11642378e1c8087010c03e81570b3e2f7c021807d02ae02f40b68269005a166c240848308fe0254074850d04462e22074c0bd020e00b43528763037607143ae8b7b044621042ae855f055a05441a88bf5206629c204ac26909061204021807d02ae00b404a850d0aba157c07440d797ea00b435281bb0eba035a074c107005a1a940dd875d055a05445fa80d7945629c204ac26908fe1204021807d02ae02f4083802d0d4a06ec3ae8095073e035c298876b0dc22fd45158a71000a07fa06bc04300fa055c4bd80bd03aa073409e8360812b010c03e81570b362fba03ec02d0a2600b4134861d012a179c03e8695244a14342ae800f08ce0ff4816407d805a09a430e807d012b179c3a386790c7901f61588269005a010c03e848103be18742f380d70e82003c233407d8c3a179c3748644808709a401685150ab607ac24184810086041c158815101d2025430e83fb00f903a601686a50b3606ec3ae8bef14e22dec2ac8a2b055a2fd204ac02d04d207ac24185150ab6054423f887b02da0ac413284711c26390c6ca80e910ba20dc04a8d15003e096c3df41eb858e09a20cac3b90329010e016887b0a2a09a402181eb062a088a0f5c2b10b3e16745fe83fb17b9010e016887b0a2a09a4158859b0b3a11fc111804307f20fec60541df8b3a2fb41fd8c0c808721ec23f82230ab2010a0b6c3130059055e158826508e211bc72641258a2600b2090c421056103c602c824f08d503a634780f109a1035e30e84c9005901f601685e70b3e16740b6874d0cee19e44c8858f17fe077c606404b8d2a1d341a993e30e7e19dc156403f80763852016c125007e00b403e822b01ae31846fa8deb009603a410a8ddc81d3116c8c7404b81ae00fc6f5802d18c2049411584ff09e2328c0258de481af049401f822b044203a427d84f501ae38e4025d3ef0a6e012c024830481d30884092803f01d2048403a8cb6824301f401f8e4d024a00c409082151c3903a611081eb00fa08ac0188157024a396401a822b0062055c007826900fa1084709804f00d6051c0aa816502c6080c6d880250c0603a472182e3052e08920f5c125044201d40f5422588aa3892110c22b024a00fc016807d190631e423684fb1932215c1108875006200cc3d28c4f14ea314404a8580824b00fc1128125045a0944016807d190631f4115846d193210842c0425181c609a2116c269005a038c63c41578bc2055a112c107007e09a4115812501ae00c4071822184561784016807d190631e40abc46d0782215a092c269005a038c630403f807e09a401a80e3033a05542e8412184b2055c72d403f84ca00b6016807d044a0a74166402d845609ac158802d08e222ec090822b04d600fc158802d0bb611c4202882f10f2098c0928297044206c670484211c91049601685db08e21014417887904c608b40928e1c8323166c2ce8bed09a62fba092c50317cd00fe158822b04d600b423888bb0a02048401f81ea8243009c6b240bd8b3a2fb204ac59f0b3a103201fc26b08e2025427681210a7a149413580bd1f8200fc013829b199d0486163800f01f2166c09085a702a2155c5f740bd81f2067c00782c7024a169a04ac2510456)) (q (ReplayFast.packedGroup 6 0x6dc7f788590af21b7c36e8571014a17a40ac827b267a18745cf8c31004e092a065c351003e0c6c02c833f04c1030e00783510ce102fe3a1874900f102f6042861f265e023421785d2816b109421090610712417204ec0d1013a172c057c0490931027602c804f0b95025e48380d2812b016400580a8810f016401a404b9ee209cc7854035806a012a02ad03f20e63f243f4906c80a704ac11e405186860982003cfb1226642d48b59169000e456a009c2a3015e1022005c053012a002c35e8055010e0474009831d012e0274028878110d5027608e81f325ca23442a4931b04060e7401a8411009a0d3204bc11d03e6025400580870e9a0b02009c08700264a6204ac05500a607cc08e863f24c6047a02ac01309de002a029ceb3001500fe130804d07e1000600087d68027002c367800b0d8a151408e801300770f1c3ee80f2802700d4043804a8017002c02a858d00260474029874b0652002c2c693bf0027004c02a803b064e086481a8087013a49a40098dcb0016163402a832705ba12dc40e803b042e00fc3a58be7097e0fa470a8364807f015401f82e1010e00ec02a800b002600fc16e8673097e02749348dcb0b1a0c9c25b881d042e242404b861d089a2f9a01fc03f0076015419382190026002c2c680950ea21c5c23d83990a7d02569fc81290a7500fe043809d24d2004c6e5800b0b1a015419382dd096e207401d8217007e242404b861d097e330c2268723069500fe043809d24d2004c6e5800b0b1a015416e84b7103a02543a884e50f3a0e84662863f03b21e22009c00b0b1a01543cb832708be004c05e8682802700ec02a845f03c61e5c0cd80b48017015400583270eae002c009809d007e021c16a81b3007a0b7404b8797198a139201fd2e7266206ca009c00b00760ec44688b3c80171d5c16a80c3010e02fc01f80cb0016004c8d1814d264900fe24b8491007e462a065c00f009e1a1a05fc087017e12fa061c127017e021c04e92691b9612ec8c190cf0076090c00781bd16860ec484e909720e213ec30582530bd2065c13a40bf80aa00ec043879705aa1a0c33e802b014a02f60a482c6814b5014130409d813a00ec007875705aa029410c82ff02ee462c118919f043a1d4c3cb8c96814b015401d809d05aa06f4043800f064e129c15f822f1b261a1a04ec087014a027401d40a5814a125409680a5092a021c42f918300aa02f419381a9083d02f60528495010e00ec42f9183017a086405f8785192e467a05fc02720c2426c14e8eaa817b00f466282ff078a08048a7919e814b162c647924701e9027625f82c7013a117a02ac0a500aa06cc2c680bc814b00ec05280bf0b1a061205fc03b06d60e0426680a500aa1d5c2a482d50a8a201c38d933d2662097415f40bd814a061401d40b58cee0e8a052c3830075025638d875080ab00ec09383f280a304dc01a85d08077014401d800f003e04740f9863f03660b74193935102e2163425b80390c92009421582e1009e380a029c2e10a8901460298051010e093c18584cd0076107c02a885f11390156266805300a2021c127803b0616345c444889c80a7133401d87bf00a600ec2668087049e18e4007817d10be17e4137806880a70b7401d81b3096e133404392690e52060c028824f0e5e330c02a4051807613343df403b806a021c01d81a7026100ee02982dd00a2133401d80870eae025404bc3690c6621aa04ac797198a091a02acf711e16218c84e405382b6014604380750076021c93482dd064e48ac3ab81bf229e0f140d0858b034e12dc97380510b9a467c1ce8797047602942e18321103a476c2308b1480a30c9c9158757010e07742e8403b810e003c01d81d7039e077401a805300a217440d74051810206a434383b100a21292029c035007602040e781d7010e003c02981a902320c2c25383b10b4e0152029c36f06da00d401d8081039e075c00782dd035e0be42c5858d004a014c1bc403b812e025401d8492812b003c04a8097095e028405a8143017a06a42c682dd0a7e0d1417540bd82862344093853c816b0f7403b8757034637e2050c1370799025e1b7836d085a133404382dd05f624f419c82f71fce009c1ee93a10eae093c043800f02fa330c38740958cde021e04380e3012a025c2c68005003e02843a5874d051902860028cfd01330e0c170409783ea001400f805d0ff502560fa8005003e018c02e848c810f025467f8a6903ea025407380bf01860dec0318cff03ce0ffc04380f71a2e0b6443f409581ba07d41bd805d013e028400781ed088a100400287db0b1a14f2043c1f5010605ec1bd805d018a027c05081f5001e100422281ed0fb621942c591db021a16ec9dc408381ce03140bd407d84b63dc2039c54d0c8900b604382c680470164016879b08f1008628280208003009c05a80010606355c071802301c6003c039803502664cb406582c680e7013c4e4404b8046029a021c0e3005b362c011c0810106174a000c2b10b36000404a859b0002303c2cd8001056209945f7846f004609a42cd859f0002300c23f82b1005a143c0d840238b3600045f7804b00f900060218269005a008c04c8043017a09a401680010a1215542cb84b500e6000c0e840738b3a01cc5f640018002167c04c8bdf0b3a2fb405e826904ca102c5938097097d000604c859f17be) (q (ReplayFast.packedGroup 6 0xe4036807d1f9a012c008906100b6051c22990950d42040c29093ab09d6009469a8441046d016e027806d0b964db402d809f014a051454f857910b206d417e87c709c616ba052c2a102c1027e0ec82a1051d016e25781f514d2027c0744045a0e2015c785829f009e175c02d8165099a21441868f712086418443e80eb0fbe2f6c42d818f008a425c427850f01c203742a080b10a324e7484a405ba0a200841098039062201b403e80111f99015e14f852d02ba015c84e83190a260c4c18d80c707660a8c346829e80af057400f805d00b200dc838805b20a233cc37a829f014a3dc403e830f1f9a410c1a4832b05e6425407c84dd1f82015c0a7817102f10296828821310fa0ecc3f182d71136135c84a405b899a0c2c7b89061208621f434587e31136133c51c872900b5006e2618fcd064a17cc00d90710a0200c42f0906109aa3dc443e87e30fc2226c3d384430c1e1ca4399866500b7190c84d401b80960c9483885010062013c2f086f109aa05947b8801f10fa1f7c3f287e3001e41843fe87c1113613e4821805b03163aac4e480e101d2006c02b820280b7448c3d0909480970c9402587870041012e838842120fa1354027855110a609242e5813b0b820ffa022ceab03164182010c0211ee241c440287e31136011484e87df10b617940838b9927764ee484a851901da13dc02584cb17b6151c0c185751746425a022d09920a241c47b885e50dea0ea45cc93bb2129008684c90511ee241c440287e311361f9441885e5006217bc010909d0dea07bc8db850108861994394862f196a426a010cf7120e22e6402785ff04c20ecc0368147001a2ec40109094802342648218011213a0abc838401186a2087c130800120c200442f99043065603ac121850f20e200c4210907d0692011411382a300b6200c177839105d2223c180405b80621f0408883bb076a2dbc19b8b66808b03ac3f787ed0f82200408883b505dd00062f5801104b63f3412f9051048613b483884f7212a1a5400086f110764f8c005917d0b0603cc0844001a0c241c401890990bae410c6ae8001028e4ed414f4001865603ac2f98367101a204440786470ffa1f04448805b044e0bbc085860f008a02e432681690726062400087f9055500460838d8104be414484c825b1f9a410c06890970656041c830818f0022002c367917d15521cec0614011a0c2096c7e6825f20a2410c19580d300221cec1a380a511a22a7a008d05100222e4c55781bd16ba29641b1878a802341842f5909720a21cdc84d80ef00220ef41db8aa515460f8437c81cb0325004684b90610e6e426c0de8cf900222d7417f933105520e9c17483bd16c903be55493fb037a0042069c7ff0d9218245b783bd17090346083909d07ce1a8a05ec74101a102961b883e307c21dac0e68b1080933b64777842114f23b7a004c0ef017a002c054917d014a00245c68217086201ac024804f01a614ac01382de81a72e342f4874d01de45f4007874b03c63bcc0ac8dcb0c3a126408d400981de002c992851100110296077874d01ee02942f48118814b034c8be80f701de1d2c3a6810d0c32187c30e80a5260e372c2dd800f1b2621549dc8119042e096c1d6811b89720a7a08ccd93001e0ecc1198402821b034c07b80ef001e04344848b5e821b0b2409f83c9046a172a084c0270e4a4182069c0f70016003c3a587450e9a18ec31c802b082e0ff423d8b5f07a6085c06940f781de1d3407b826104664fbc49e40f78bd2042407b80ef19861d2c25f85e90016032c00781e90c3e02a443f41098c320e6207bc137001e0eaa077c74b00b202f41f280850e9a03dc07780f5021a04242d1814b0d021e3c13c829e821b02f41f2800301ee03bc0cc80f500b2190430e8a79169903be0018199000a0164077865a81ef17a43a580050e9a16a421140f5800a058205ec0bd0e961d14516854f1b0e03dc05e80f5021217a42d48545000a330c1a541098c664fe4007902d0c82066430e873d057903de05e80f5001e1d2c3a2863b0c72290c07b865508ce28b42d68413277103de0a59050817b03dc33b863b001e18e40cc8799012a0b1c07a853b0b0e0acc05e862481ef12fc0018199097e001407a85450a8607942c38527169a164c2df40f5801e1d2c3a6857904ae13a47f7818701ea14e42c38a79145a12fc5a680e50b8903d65ce827d14f228b2079c36524fe0fa2077c6430dc60c2427440e98796037407d40e789ce15449d540d9852616ca061c5fd098101be03780c281af002c32140d394aa139c16e40d18e8e01e2065c00f0b6216ec2dc40c385962b2a052c551046a04a204ec0a5064d0046013801f0186002c1a88011013a032c2fb805901a2098411993251392364c42a832304da0d0c55b87b3114210941cd881b0cee19e403c87271cba108c2c4851681a3007c00880c30a861bb40a18b3c8197030c06581b922d9032e0b980c3013a007c1a8916d0e7625c430d823502a5030e1a88bbf0022058204ec01106a22efc0b0809d024e0d441898011239102761a8809d00b216ac0d980112791027600883170a850046008800f06a216d42e185bd0f99004600880c3001622ca008c0c300b2003c1a880110cee0f3c38186e30196007c00583270bd21b0430e809d058d032e09383510016007c06180230f362efc02c800f0196) (ReplayFast.packedGroup 6 0x236428b8be680870b1c107837b000a01640218b4d00a201640218b4d0b7e0b1c107837b02861b6c1bd805d058e01640218b4d0cba0dcc1208075041e018c0208775071e11dc00580850032038c002854503360fbc04485732102429c7e8908d21524294756909f0be20184102861308721a243d74089841e0dec02e806301c6039409381ac80eb01640218b4d0eea010400580e3091204bc61840518db6150a021c5bf00820b1c005801906f6017403180e301be03940028dd3107e14a42dd85ff00ea1abc021851100a208e4138405186ee216424684888087145c27e83770ffe0c3c1d94041841e00641bd805d00c6037c072800500b203f41e5808d01120104292851f0a860ddc2bc8859169a0aec4f1852f1099002e021800300160214072800500b211f42c3851118e62d3404a80510ada15bc13382da812b0214107837b000a118c2df8099107d014634f82d88087021400c87568083140c021401d8032037c00287730eea0afc2b7804080330dec00c803d0706007200cc01900a2007604a801c80a30dec02e806301be0394042835f00061d1c1ed80bd012e0c4402885cc812f03941af800b06f6018c06f80050d9e17640428af10012179c00c8cf301c60c741338093012e189200cc0190d8a0d7a00cc0e30f7e0394071837b00c6017436286c9004e12cc133831b10d2123400c859700b50256071850f0a26016c071808f804e059a045d06520920354386408389da039c15b4081953e0e94147404b9056183a01ec03d00b2211c02583811392048a025c03d00b219bc025407584624c72025c03d0246211a01ec04b004e00f425f804b80960214423825f01c601a2025c075108e018c025927d004205ec2e4801680eb211c12f808504fd01be30f818080db013c089403b823a00ea02bc2f9020900462d788230021014e0d9806e809b2cf400f4043800a16fc292853c807b330c000402d80b202a401e8059014e364c02c803d014e0204007866f095e010c02681f307d6014c2de84470059014e01e8059001e19bc05380810142014c0dc8d99267a331403a830705ba2c0c10c8053008619f405d850f0379014e005804d004600f402c800f0cf248ac45988830d8219bc053854d095e020402981f307d60284377405380b200f46c980a6809b19fc2f48043007a1a0c3cb80590cfe38540078cc51106209c0a5802080871944225800b008607ec33f4037893600da00ac49b01050036006801480930dd406540318ee60a92009d07f1f96421c0609040800f007c4238649000e057419340078026190c003806c8027016400f8165001e004c003817f006a0124192824d162d004e00385e7003e00c4009867702ca0b1c008808b039100c628e800f003e059400383250026009c0bf80491a462c5a009c37b097d001e00f8005000e004c33c84be8027179c00f804d000a001c04f8165012a004c30d857b0fe5004e10685e70256014c302827b07ee0b1a003c027009a179c00f80050a66027c0038707011e14d46778001198e13bc15a8068800f007c002809f0a6613bc02685e702ca0254009815d041a05fc459807d00ae4a6c11f828b0c0a04a41fa84ed0a0a033c2b0824d0062001c3758b170832095425887d51efa3bec414834e812b08342de8095047d027e026853304ce1d043a385910256003c2f380712532091404ac5c30d2e1692036c37b253213bc013874d0bce01c401a815d012a022c691806c812b325c034408f89be1b4a03ec00f0bce22cc322829118ed012602c8325095601c40aa816302ba13cc30e808b191211240e485b10bce085404781b7012a185422e807d009102560d289fa811f016410a861d09e61124644807102aa058c0ae808f02ea18540f3820719ea4af40d289fb0a61023e595802700b2117426c8ea08117003c0c3808b191219540fc8869011e00ac29d408b80b2022a047c02700b2003c0c3865503f202540058325165614ec312845d0d9e136203ec02708fe0b7a03bc39d05b9004e0098fe480db009c005816b1595016e013816b03662b2a02bc8b304f5012e02c80d6808b12fc00040338b4e0094019919c806f26040bd4033811e01da018c49b19861d64663402f816e0f2a010c0270001006e01390668023013c057400180423c2c000816505e2007c84c825f1ee200bc0089071000205940108f0b09da140484e87090a820084785907109ee45e484a4001a0a2008478590710036426401c80332086000484e82af050e3f32000c0211e1600cc838801b00724264000801f000a058c01884ed09ee360484a82950d5612f2018d071213200c40088a75020100068388031048600040084033803600cc188909c806741c40108f0b2132006c01c80310a02004412182a70201008601b815d003e0084022909d00ba003c8388057095e00cc27d909703520ffc0bc403380963dc40ae801f20e200cc84c82430021015e0258f7102ba007c022909d20e200cc84c82430a6e425427a80108097057400f8045213a4264133825f1f9a4144838829f0dea0c3c821832b05e610f484a404586320c6c00d402182ba00dc035804f053d006e7b8801b02ba007c1d98cf3009a0a7c99285ff1ba600847558281200202143884021829e100200dc0b300423c2a008d0710bae015c785829f009e011484e801b20a2008437a820b0426)))) (q (q (ReplayFast.packedGroup 5 0x1bcc0af400d8cfe001e009800f007a010432a80430cf2003431d8639030e008c003802b006214ec2e381f90272119c2bf84290e3248dc38582dc80470034007803d030e1514015801e801b010402186790caa004c01e804706e61264066800d1166008c3b9802f0482114432d402f80b2172a011c0130082011c32a8499008600f406680c900b2003c01f85e90bce100a006c0410caa004c0238499019203340078117001a14e403e82dd002601040238373007a195424c80c9019a003c08b800700ca003435a88b313f217a429c807d10b20904011854b03ae040c17e875b186200ec2b98083005d003602086550026011c24c80c9001e00f40668117000e152c03280430cf2073c8f081dd03ae0dcc44188b300de07c402485e9021e00fc145832d0dde14d42918c310da60034019404993f21bf417c80570a7614141c540478c3a19142f38059007a001c2f4809c8087004c13b404180260b1c13b4031807a01240f44013802600c43be40338102009c04540138026099c2ff803100b200d444180330bce0912019c0590026099c02793ef007a0c9a009c0070caa00c400986790066186c0784013800e00f40098260806701e4293806c8027004c9dd80311165004e009803900b2013c00785e927de00c409a81c9093d004e01c803d00b2013c2e581550caa003c0b1803304124fbc01880fb091603fc081865517760c446a092c105fa00b40d58a9f110a004c38684db0a2d00fe33c8072806300c432a863b001e00f40278007005616b40c38c9d03f214ea018c79700b2003c01e804f000e00d40c393ef005600c41be8cd3082a34d437c87450e82094c2908053056e1c32017c059007a026c76786f9051d00966148357155e036c4ff401984ce4c740bd40138a0e086a005c66103ed0026013800906f60e0c01282eb0dbe1b7467986730032216406f800b0af2467c3ca803f04320f24071802f01ca173402e86e50dc2113c3788243000a01641638b4d087e171402386250d62004c02a402581c6002c02c86430965004e21080128013009c02c80090c860092004c00b01c60104259800906f6018c071800b0082189467992eb00d2099c2f4830f012603d2004c00506f6002400c80e300b20c9c02d888d1211010601e84b2805f002c1bd838508c64852012c00b098900760ed81408017083c00c837b00ba018c06f80e5000a002c108809118e6279c3148469004a00bc242813d0a8600742ac80a310d2099c191401d81be083c1bd806300ba00940728485027a03f42d085650ed20072005c00b010a083c00c837b00ba018c07180df01ca01040218445022a02342ca802f056e) (ReplayFast.packedGroup 4 0x5c3ba8033003602d482d40258b5e09fa00accf300ba018c010817b018a009c00287f10a8620fc07a81fd01b207f400a40218012008200ed31d0055004e00e8011000e159c0068087000e20f404380070f7e00440ae80870022004c0f9803b24c61f7405684ef0b6a01da009c0110aee009400980110aee001c22f87128027003c00384ef00be06e42508013153d00960128027000e00a49be905b20ce02d428780bf0b2d00a6043801d0062009c00386650bba0c9482d90671f8e0f44014883920d617cc20286f50095009624d80110aee021c0188027000e00bc016803f000e01640b580670f1a2b9c0128ac6807f086c188905b20ce41941e8903d02d6175c1a7402f800e1d52016c0110aee1c4a00ec08704ce001c3df4011804600740168007005e001c02c937d1b26007401c8267094a2154197806b00561aec53880110f3e0dfc312401d80b201c4006800704c216ac020801d112e00fc2db807e807f001c01f401d80b216ac003801d005f00bc047401d8a8a13b402c8071048616ac0038027003a0d6a020c059000e188201fc02f11b100c60038299005a0f5a017c02f006100ce0b0841d153d00c602c8007033a0d62017c05900e2001c35d879f00464df40b0813f00d64c9401c93c9064d00ae0a582c70041008e00386d68027)) (q (ReplayFast.packedGroup 3 0x9c00480010016000c1bd805902f600dc6e086da8017000c004805914f2178c005800f0af200840bd80170f7e12cc00c85ae801f002c0078059000629e42f18027001200040bd86b90d8e12cc1a082848017003c0018a7906f60174031802700120384000817b05d61b6c00b91a300f602ac1ae816f055a143c1624003804e002400087f100160f940028003050603d2001c00b004e0024106826706f6018c1f28001002a05ec07a8cef0a4e0b9c0708009000610ec23a80688017001400f800b002b002413b400b8012018c010817b018a33cc02e80150a36109c0058027000a1fc42a1883f05ce013407081fd004a) (q (ReplayFast.packedGroup 2 0x29c45db800103862fd2007c007001d0046013869880030004509400f8caa0efa004c03900020024035804f04ee00240008cbb002212fa005c1650025002601381650026000a002c0010069000e0008cc300890006001803d099a1efc0138009000600040bd8005003e097498e80c503a6133401e83328007) (ReplayFast.packedGroup 1 0x9c0018013108e0014000801304ba0072000c02700160024011800d0936001c015800f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32893 : (runProg 6 (evenMask 217) (s32893,get4 s32893 0) p32893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h48 h68 h86 h88 h90 h94 h98 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R Z7404 u88 88),(R u1 Z4 1)⟩,⟨Z811,Z4838,Z811,Z811⟩,⟨Z1729,(R (R Z5824 u48 48) u112 112),Z1729,Z1729⟩,⟨(R Z2645 u116 116),Z6575,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R Z7535 u88 88),(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),Z5040,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2006,Z6094,Z2006,Z2006⟩,⟨(R Z2909 u88 88),(R Z6914 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4108 u48 48) u112 112),(R (R Z7696 u94 94) u98 98),(R u65 Z450 65)⟩,⟨Z1273,Z5255,Z1273,Z1273⟩,⟨Z2156,(R Z6250 u94 94),Z2156,Z2156⟩,⟨(R Z3097 u44 44),(R Z7054 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z669,(R Z4617 u102 102),Z669,Z669⟩,⟨(R u90 Z1434 90),(R (R Z5634 u48 48) u112 112),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2369 u48 48),(R Z6410 u98 98),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3260 127),Z7229,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R Z7442 u94 94),(R u65 Z31 65)⟩,⟨Z922,(R (R Z4898 u48 48) u112 112),Z922,Z922⟩,⟨(R u36 Z1821 36),(R (R Z5863 u48 48) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2738 113),(R Z6619 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z3829,(R Z7555 u88 88),Z284⟩,⟨(R u22 Z1102 22),Z5099,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2034,(R Z6130 u98 98),Z2034,Z2034⟩,⟨(R u113 Z2958 113),(R Z6947 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4178,(R (R Z7731 u94 94) u116 116),(R u90 Z499 90)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z5294 u48 48) u112 112),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u108 Z2217 108),(R Z6306 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),Z7116,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z706,Z4692,Z706,Z706⟩,⟨Z1492,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6464,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u112 112),(R (R Z7254 u98 98) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z7492 u88 88),Z88⟩,⟨Z969,Z4934,Z969,Z969⟩,⟨Z1912,(R Z5942 u116 116),Z1912,Z1912⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6664 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3864,(R Z7639 u94 94),(R u79 Z331 79)⟩,⟨Z1181,(R (R Z5144 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2083,Z6163,Z2083,Z2083⟩,⟨Z3002,(R Z6979 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4320,(R (R Z7766 u98 98) u116 116),(R u79 Z556 79)⟩,⟨Z1381,(R Z5455 u102 102),Z1381,Z1381⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6348,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3208,Z7159,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z734 15),Z4738,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u22 Z1520 22),Z5729,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2533 113),(R Z6504 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z7305,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3703,(R (R Z7515 u88 88) u94 94),(R u68 Z178 68)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5003 u102 102),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1935,(R Z6063 u98 98),Z1935,Z1935⟩,⟨(R u127 Z2852 127),(R Z6708 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u68 Z390 68),Z3974,Z7660,(R u68 Z390 68)⟩,⟨(R u22 Z1198 22),(R (R Z5188 u48 48) u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2125,Z6200,Z2125,Z2125⟩,⟨(R u127 Z3050 127),Z7007,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z4498 u48 48) u112 112),Z7807,(R u68 Z608 68)⟩,⟨Z1412,Z5506,Z1412,Z1412⟩,⟨Z2342,(R Z6375 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7195,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4780 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5793 u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6543 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R (R Z7343 u94 94) u98 98),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7412 u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4855 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1770 36),(R (R Z5834 u48 48) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2665,Z6587,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R Z7539 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1086 22),Z5050,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2015,Z6102,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z6921 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z472,Z4130,(R Z7704 u94 94),Z472⟩,⟨(R u90 Z1316 90),Z5261,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2168,Z6264,Z2168,Z2168⟩,⟨(R u108 Z3113 108),(R (R Z7085 u88 88) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z683,(R (R Z4636 u48 48) u112 112),Z683,Z683⟩,⟨Z1438,(R (R Z5643 u48 48) u112 112),Z1438,Z1438⟩,⟨Z2381,Z6420,Z2381,Z2381⟩,⟨(R u63 Z3265 63),(R (R Z7238 u94 94) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7454,(R u1 Z40 1)⟩,⟨Z940,Z4902,Z940,Z940⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R Z5870 u48 48) u112 112),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u113 Z2745 113),Z6628,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3842,(R Z7563 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1151,Z5120,Z1151,Z1151⟩,⟨(R u36 Z2042 36),Z6135,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2977,(R Z6951 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z507,Z4204,(R Z7742 u98 98),Z507⟩,⟨Z1341,(R (R Z5307 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u108 Z2224 108),Z6316,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3177,(R Z7127 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨(R Z1496 u94 94),Z5692,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2511 49),Z6480,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,Z7268,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3672,(R (R Z7501 u88 88) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z974,(R (R Z4962 u48 48) u112 112),Z974,Z974⟩,⟨(R Z1922 u102 102),Z6031,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,(R Z6691 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3874,(R Z7644 u98 98),(R u79 Z341 79)⟩,⟨(R u22 Z1186 22),(R Z5158 u102 102),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2104,Z6174,Z2104,Z2104⟩,⟨(R u90 Z3007 90),(R Z6984 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4368,Z7770,(R (R Z587 u4 4) u44 44)⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨Z2300,(R (R Z6358 u88 88) u94 94),Z2300,Z2300⟩,⟨Z3215,(R Z7174 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z741 15),Z4749,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5737,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6519 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R (R Z7310 u88 88) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3719,(R (R Z7520 u88 88) u94 94),(R u68 Z188 68)⟩,⟨Z1064,Z5010,Z1064,Z1064⟩,⟨Z1939,Z6068,Z1939,Z1939⟩,⟨Z2872,Z6889,Z2872,Z2872⟩⟩,⟨⟨Z406,Z4002,Z7669,Z406⟩,⟨Z1202,Z5211,Z1202,Z1202⟩,⟨Z2134,Z6210,Z2134,Z2134⟩,⟨(R u127 Z3061 127),Z7014,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R Z7820 u116 116),(R u15 Z621 15)⟩,⟨(R u90 Z1421 90),Z5596,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2347,(R Z6387 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z7203 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4800,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),(R Z5800 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2574 113),(R Z6554 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3498,(R (R Z7359 u98 98) u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,Z7427,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4869 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5845,Z1809,Z1809⟩,⟨Z2700,Z6594,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R Z7544 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1090 22),Z5054,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2024,(R Z6114 u88 88),Z2024,Z2024⟩,⟨(R u113 Z2940 113),Z6934,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4142,(R Z7710 u94 94),(R Z484 u26 26)⟩,⟨(R u90 Z1323 90),Z5266,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2175 108),(R Z6284 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3128 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R (R Z4658 u48 48) u112 112),Z691,Z691⟩,⟨Z1447,Z5650,Z1447,Z1447⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6439 u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R Z7242 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R Z7471 u116 116),(R u1 Z44 1)⟩,⟨Z950,Z4914,Z950,Z950⟩,⟨Z1879,Z5887,Z1879,Z1879⟩,⟨(R u22 Z2768 22),(R Z6644 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3849,(R Z7567 u94 94),(R u15 Z308 15)⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨(R Z2054 u48 48),Z6146,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2989 u26 26),(R Z6957 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4224,(R Z7750 u98 98),(R u15 Z531 15)⟩,⟨Z1362,Z5432,Z1362,Z1362⟩,⟨Z2241,Z6334,Z2241,Z2241⟩,⟨Z3194,(R Z7136 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4714 u48 48) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1503,(R (R Z5704 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6487,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z7275 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R Z7505 u88 88),(R u65 Z126 65)⟩,⟨Z981,(R Z4982 u102 102),Z981,Z981⟩,⟨Z1927,Z6039,Z1927,Z1927⟩,⟨(R u127 Z2834 127),Z6698,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3879,(R (R Z7649 u98 98) u116 116),Z349⟩,⟨Z1190,Z5167,Z1190,Z1190⟩,⟨Z2109,Z6182,Z2109,Z2109⟩,⟨(R u90 Z3011 90),(R (R Z6989 u94 94) u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4454 u48 48) u112 112),Z7781,(R u108 Z595 108)⟩,⟨Z1394,(R (R Z5484 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2321,(R (R Z6363 u88 88) u98 98),Z2321,Z2321⟩,⟨(R Z3225 u94 94),Z7180,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4757,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5748 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6526 u94 94),Z2541,Z2541⟩,⟨Z3458,(R Z7316 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3739,(R (R Z7524 u88 88) u98 98),(R (R u68 Z192 68) u100 100)⟩,⟨(R Z1072 u86 86),(R (R (R Z5025 u48 48) u102 102) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1943,Z6075,Z1943,Z1943⟩,⟨Z2881,Z6902,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z426 1),Z4046,(R Z7685 u116 116),(R u1 Z426 1)⟩,⟨(R Z1257 u26 26),Z5220,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2142,(R Z6224 u116 116),Z2142,Z2142⟩,⟨Z3071,Z7020,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4539 u48 48) u112 112),Z7839,(R u79 Z646 79)⟩,⟨Z1425,(R (R Z5604 u48 48) u112 112),Z1425,Z1425⟩,⟨Z2355,(R Z6394 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R Z7208 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4809 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5810 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,Z7381,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7435 u94 94),(R u65 Z27 65)⟩,⟨(R u90 Z905 90),Z4880,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1814 u100 100),(R (R Z5853 u48 48) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),Z6604,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z262,Z3813,(R (R Z7549 u88 88) u116 116),Z262⟩,⟨(R u22 Z1094 22),Z5090,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6939,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4169,(R Z7716 u94 94),(R u90 Z491 90)⟩,⟨(R u90 Z1330 90),(R Z5282 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2189,(R Z6294 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7111,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,Z4672,Z696,Z696⟩,⟨Z1470,(R (R Z5659 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2401,(R Z6452 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R Z7247 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3652,(R Z7486 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨Z961,Z4924,Z961,Z961⟩,⟨Z1894,(R Z5911 u94 94),Z1894,Z1894⟩,⟨Z2781,Z6659,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z317 15),Z3860,(R (R Z7633 u94 94) u98 98),(R u15 Z317 15)⟩,⟨(R Z1176 u88 88),Z5136,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6156,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z2995 90),(R Z6972 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4242,(R Z7755 u98 98),(R u79 Z545 79)⟩,⟨Z1370,Z5443,Z1370,Z1370⟩,⟨(R u108 Z2284 108),(R Z6340 u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3199,Z7151,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,(R Z5722 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2529 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z7290 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R Z7511 u88 88),(R u65 Z130 65)⟩,⟨Z998,Z4990,Z998,Z998⟩,⟨Z1931,(R Z6047 u88 88),Z1931,Z1931⟩,⟨(R u127 Z2846 127),(R Z6703 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z378 u4 4),Z3883,Z7653,(R Z378 u4 4)⟩,⟨(R u22 Z1194 22),Z5177,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2115,(R Z6194 u98 98),Z2115,Z2115⟩,⟨(R u63 Z3036 63),(R Z6994 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4466,Z7799,(R u108 Z604 108)⟩,⟨Z1402,(R (R Z5499 u48 48) u112 112),Z1402,Z1402⟩,⟨Z2329,(R Z6368 u88 88),Z2329,Z2329⟩,⟨(R Z3229 u94 94),(R Z7188 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4767,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1627,Z5752,Z1627,Z1627⟩,⟨(R u49 Z2545 49),(R Z6535 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,Z7334,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3746,(R (R Z7529 u88 88) u98 98),(R u1 Z201 1)⟩,⟨(R u22 Z1078 22),(R (R Z5032 u48 48) u112 112),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1978,Z6087,Z1978,Z1978⟩,⟨Z2899,(R Z6907 u98 98),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z441 65),Z4056,(R (R Z7690 u94 94) u98 98),(R u65 Z441 65)⟩,⟨(R u90 Z1264 90),(R (R Z5243 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2146,Z6234,Z2146,Z2146⟩,⟨Z3093,(R Z7042 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z657 79),(R Z4596 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1430,(R Z5618 u102 102),Z1430,Z1430⟩,⟨Z2365,(R Z6399 u88 88),Z2365,Z2365⟩,⟨(R u127 Z3256 127),(R Z7213 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4827,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5814 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6566 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R Z7399 u88 88),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z7407 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4845 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1730,(R (R Z5828 u48 48) u112 112),Z1730,Z1730⟩,⟨(R u36 Z2655 36),Z6576,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R (R Z7536 u88 88) u116 116),(R u65 Z225 65)⟩,⟨(R u22 Z1083 22),Z5041,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2007,Z6095,Z2007,Z2007⟩,⟨(R (R Z2910 u88 88) u116 116),Z6915,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4118,(R Z7698 u94 94),(R u65 Z452 65)⟩,⟨Z1274,Z5256,Z1274,Z1274⟩,⟨(R u108 Z2163 108),(R Z6255 u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3100 108),Z7080,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z671,(R Z4620 u102 102),Z671,Z671⟩,⟨(R u90 Z1435 90),Z5636,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2371 u48 48),(R Z6411 u98 98),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3261 127),Z7231,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7443 u94 94),(R u65 Z32 65)⟩,⟨Z934,(R (R Z4899 u48 48) u112 112),Z934,Z934⟩,⟨(R u36 Z1824 36),(R (R Z5864 u48 48) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2739 113),(R Z6620 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R Z7556 u88 88),(R Z294 u86 86)⟩,⟨Z1129,Z5115,Z1129,Z1129⟩,⟨(R u36 Z2036 36),(R Z6131 u98 98),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2961,(R (R Z6948 u88 88) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u90 Z501 90),Z4182,(R Z7732 u94 94),(R u90 Z501 90)⟩,⟨(R u90 Z1338 90),Z5296,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 Z2218 108),(R Z6310 u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3165 127),Z7117,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,(R (R Z4694 u48 48) u112 112),Z708,Z708⟩,⟨Z1493,(R Z5678 u102 102),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6466,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z7255 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R Z7494 u88 88),(R u1 Z100 1)⟩,⟨Z970,Z4935,Z970,Z970⟩,⟨(R Z1918 u102 102),(R Z5943 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6667,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3866,(R (R Z7640 u94 94) u116 116),(R u79 Z334 79)⟩,⟨(R u22 Z1183 22),Z5145,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2084,Z6164,Z2084,Z2084⟩,⟨Z3003,Z6980,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4354 u48 48) u112 112),(R (R Z7767 u98 98) u116 116),(R u79 Z557 79)⟩,⟨Z1382,Z5457,Z1382,Z1382⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6350 u88 88),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3209,Z7162,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z735 15),Z4740,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1553,(R (R Z5734 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2534 113),(R Z6507 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7307 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3704,(R (R Z7516 u88 88) u94 94),(R u68 Z179 68)⟩,⟨(R u22 Z1025 22),Z5007,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1936,(R Z6064 u98 98),Z1936,Z1936⟩,⟨Z2855,Z6710,Z2855,Z2855⟩⟩,⟨⟨(R u68 Z392 68),Z3976,Z7663,(R u68 Z392 68)⟩,⟨Z1199,(R (R Z5189 u48 48) u112 112),Z1199,Z1199⟩,⟨Z2130,Z6202,Z2130,Z2130⟩,⟨(R u127 Z3051 127),Z7009,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R (R Z4500 u48 48) u112 112),Z7813,(R u108 (R u68 Z609 68) 108)⟩,⟨Z1413,Z5507,Z1413,Z1413⟩,⟨Z2343,(R Z6378 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3242 63),(R Z7199 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4781,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5795 u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2550 49),(R Z6544 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R Z7346 u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7421,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4856,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1771 36),Z5838,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2666 36),Z6588,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R Z7540 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1087 22),(R (R Z5051 u48 48) u112 112),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2016,Z6108,Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z6929 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z480 u26 26),Z4132,(R Z7706 u94 94),(R Z480 u26 26)⟩,⟨(R u90 Z1317 90),Z5263,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2169,Z6272,Z2169,Z2169⟩,⟨(R u108 Z3116 108),(R Z7088 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z688,Z4644,Z688,Z688⟩,⟨Z1439,(R (R Z5647 u48 48) u112 112),Z1439,Z1439⟩,⟨Z2384,Z6426,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7239 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7459,(R u1 Z41 1)⟩,⟨Z941,Z4908,Z941,Z941⟩,⟨Z1871,(R (R Z5871 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2753,Z6630,Z2753,Z2753⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3843,(R (R Z7564 u88 88) u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1153,(R (R Z5123 u48 48) u112 112),Z1153,Z1153⟩,⟨(R u36 Z2043 36),Z6136,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2986,(R Z6952 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z512,Z4206,(R Z7744 u98 98),Z512⟩,⟨Z1343,(R (R Z5308 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u108 Z2225 108),Z6322,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3182,(R Z7129 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4710 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1497 u94 94),(R (R Z5694 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2515 49),(R Z6482 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z7269 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R (R Z7502 u88 88) u98 98),(R u68 (R u65 Z116 65) 68)⟩,⟨Z975,Z4963,Z975,Z975⟩,⟨Z1923,Z6032,Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6692 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R Z7645 u98 98),(R u79 Z343 79)⟩,⟨Z1187,(R (R (R Z5161 u48 48) u102 102) u112 112),Z1187,Z1187⟩,⟨Z2105,Z6176,Z2105,Z2105⟩,⟨Z3008,(R Z6985 u94 94),Z3008,Z3008⟩⟩,⟨⟨(R Z588 u44 44),(R Z4436 u102 102),Z7775,(R Z588 u44 44)⟩,⟨Z1390,Z5463,Z1390,Z1390⟩,⟨Z2312,(R (R Z6359 u88 88) u94 94),Z2312,Z2312⟩,⟨Z3217,Z7176,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),Z4751,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5739 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6520 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,(R Z7311 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3722,(R (R Z7521 u88 88) u94 94),(R (R u68 Z189 68) u100 100)⟩,⟨Z1065,Z5011,Z1065,Z1065⟩,⟨Z1940,Z6070,Z1940,Z1940⟩,⟨Z2875,(R Z6890 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z414 1),Z4026,(R Z7670 u116 116),(R u1 Z414 1)⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨Z2135,Z6218,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z7015,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4518 u102 102),(R Z7827 u116 116),(R u15 Z622 15)⟩,⟨(R u90 Z1422 90),Z5597,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2348,(R (R Z6390 u88 88) u116 116),Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R (R Z7204 u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4801,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1659,(R Z5802 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2576 113),(R Z6555 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3500,Z7363,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7431 u116 116),(R u65 Z24 65)⟩,⟨Z864,(R (R (R Z4872 u48 48) u102 102) u112 112),Z864,Z864⟩,⟨Z1810,(R (R Z5847 u48 48) u112 112),Z1810,Z1810⟩,⟨(R u49 Z2706 49),Z6595,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3799,(R Z7545 u88 88),Z244⟩,⟨(R u22 Z1091 22),Z5062,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2025,(R Z6115 u88 88),Z2025,Z2025⟩,⟨(R u113 Z2943 113),(R Z6935 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4146,(R Z7711 u94 94),(R Z485 u26 26)⟩,⟨(R u90 Z1324 90),Z5267,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2178 108),Z6286,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3140 63),(R Z7094 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z693,(R (R Z4659 u48 48) u112 112),Z693,Z693⟩,⟨Z1452,Z5652,Z1452,Z1452⟩,⟨(R Z2397 u112 112),(R Z6440 u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3273 63),(R Z7244 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7472,(R u1 Z45 1)⟩,⟨Z951,(R (R Z4917 u48 48) u112 112),Z951,Z951⟩,⟨Z1881,Z5895,Z1881,Z1881⟩,⟨(R u22 Z2769 22),Z6647,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R (R Z7585 u94 94) u116 116),(R u15 Z309 15)⟩,⟨Z1168,(R Z5129 u102 102),Z1168,Z1168⟩,⟨Z2066,Z6147,Z2066,Z2066⟩,⟨(R Z2990 u26 26),(R Z6958 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),Z4228,(R (R Z7751 u98 98) u116 116),(R u79 Z539 79)⟩,⟨Z1364,Z5436,Z1364,Z1364⟩,⟨(R u108 Z2271 108),Z6336,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3195,Z7137,Z3195,Z3195⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4716 u48 48) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1504,Z5707,Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z6488,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3366,Z7276,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R Z7506 u88 88),(R u65 Z127 65)⟩,⟨Z983,(R (R Z4987 u48 48) u112 112),Z983,Z983⟩,⟨Z1928,Z6040,Z1928,Z1928⟩,⟨(R u127 Z2837 127),Z6700,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3880,(R Z7650 u98 98),Z353⟩,⟨Z1191,(R (R Z5174 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2110,Z6186,Z2110,Z2110⟩,⟨Z3012,(R Z6990 u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4456 u48 48) u112 112),Z7793,(R u68 Z599 68)⟩,⟨Z1399,(R (R Z5490 u48 48) u112 112),Z1399,Z1399⟩,⟨Z2326,(R (R Z6364 u88 88) u98 98),Z2326,Z2326⟩,⟨(R Z3226 u94 94),Z7181,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4761,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5749 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6528 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R (R Z7317 u88 88) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z3741,(R (R Z7525 u88 88) u98 98),(R (R u68 Z193 68) u100 100)⟩,⟨(R Z1074 u86 86),(R Z5027 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1944,Z6078,Z1944,Z1944⟩,⟨Z2883,(R Z6903 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R Z7686 u116 116),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),Z5236,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2143,Z6226,Z2143,Z2143⟩,⟨Z3075,Z7032,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4540 u48 48) u112 112),(R Z7840 u116 116),(R u79 Z647 79)⟩,⟨Z1427,Z5605,Z1427,Z1427⟩,⟨Z2356,(R Z6395 u88 88),Z2356,Z2356⟩,⟨(R u127 Z3253 127),(R Z7209 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4810,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6562 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7382,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7436 u94 94),(R u65 Z28 65)⟩,⟨(R u90 Z910 90),(R (R Z4885 u48 48) u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1815 u100 100),(R (R Z5857 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z6608,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3823,(R Z7550 u88 88),(R u22 Z263 22)⟩,⟨(R u22 Z1095 22),Z5091,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R Z6943 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z496,Z4172,(R Z7722 u94 94),Z496⟩,⟨(R u90 Z1334 90),(R Z5283 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2203,(R Z6295 u88 88),Z2203,Z2203⟩,⟨(R u127 Z3154 127),Z7112,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,Z4676,Z697,Z697⟩,⟨Z1471,Z5660,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6455 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7248 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,Z7488,(R u65 Z66 65)⟩,⟨Z964,Z4926,Z964,Z964⟩,⟨Z1896,(R Z5915 u98 98),Z1896,Z1896⟩,⟨Z2790,Z6660,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z318 15),Z3861,(R Z7634 u94 94),(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),Z5137,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6158 u116 116),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2997,Z6974,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z550 79),Z4244,(R Z7758 u98 98),(R u79 Z550 79)⟩,⟨Z1371,Z5447,Z1371,Z1371⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6342,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3200,Z7154,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),Z4730,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u22 Z1514 22),(R Z5723 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2530 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R Z7291 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3697,(R (R (R Z7512 u88 88) u94 94) u98 98),(R u68 Z172 68)⟩,⟨(R u68 Z999 68),Z4991,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1932,Z6054,Z1932,Z1932⟩,⟨(R u127 Z2847 127),(R Z6704 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z379 u4 4),Z3884,Z7654,(R Z379 u4 4)⟩,⟨(R u22 Z1195 22),(R (R Z5179 u48 48) u112 112),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2116,(R Z6195 u98 98),Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R Z6997 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u68 Z605 68),Z4468,(R Z7800 u116 116),(R u68 Z605 68)⟩,⟨Z1403,(R (R Z5503 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2330,(R Z6371 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z7190,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4769,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,(R Z5789 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R Z6536 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,Z7336,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3749,(R (R Z7530 u88 88) u98 98),(R u1 Z206 1)⟩,⟨(R u22 Z1079 22),Z5035,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2001,Z6088,Z2001,Z2001⟩,⟨(R Z2906 u116 116),Z6908,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4064,(R (R Z7691 u94 94) u98 98),(R u65 Z446 65)⟩,⟨(R u90 Z1265 90),Z5244,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2153,(R Z6238 u88 88),Z2153,Z2153⟩,⟨(R Z3094 u44 44),Z7046,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1431 90),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2366,(R Z6400 u88 88),Z2366,Z2366⟩,⟨(R u127 Z3257 127),(R Z7214 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4834 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u36 Z1723 36),(R Z5816 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2634 113),(R Z6567 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R (R Z7400 u88 88) u94 94),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3561,(R (R Z7408 u88 88) u116 116),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4850 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1737,(R (R Z5832 u48 48) u112 112),Z1737,Z1737⟩,⟨(R u36 Z2657 36),Z6578,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R Z7537 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1084 22),(R (R Z5043 u48 48) u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2009,Z6096,Z2009,Z2009⟩,⟨(R (R Z2911 u88 88) u116 116),Z6916,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z455,Z4122,(R (R Z7702 u94 94) u116 116),Z455⟩,⟨Z1280,(R Z5259 u102 102),Z1280,Z1280⟩,⟨(R u108 Z2165 108),(R Z6256 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),(R Z7083 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z677,Z4628,Z677,Z677⟩,⟨(R u90 Z1436 90),Z5637,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2372 u48 48),(R Z6412 u98 98),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3263 127),(R Z7235 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7446 u98 98),(R u65 Z34 65)⟩,⟨Z935,(R (R Z4900 u48 48) u112 112),Z935,Z935⟩,⟨(R u36 Z1830 36),(R (R Z5865 u48 48) u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2743 113),Z6623,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3831,(R (R Z7561 u88 88) u116 116),(R Z295 u102 102)⟩,⟨Z1130,Z5116,Z1130,Z1130⟩,⟨(R u36 Z2037 36),(R Z6132 u98 98),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2965,(R (R Z6949 u88 88) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u90 Z502 90),Z4186,(R Z7733 u98 98),(R u90 Z502 90)⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z5299 u48 48) u112 112),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u108 Z2219 108),(R Z6311 u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3166 127),(R Z7121 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,(R (R Z4696 u48 48) u112 112),Z710,Z710⟩,⟨(R Z1494 u94 94),(R Z5679 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6470,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,Z7258,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3666,(R Z7497 u88 88),(R u1 Z102 1)⟩,⟨Z971,Z4953,Z971,Z971⟩,⟨(R Z1919 u102 102),Z5947,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6670,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3868,(R Z7641 u94 94),(R u79 Z335 79)⟩,⟨(R u22 Z1184 22),Z5146,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2095,Z6166,Z2095,Z2095⟩,⟨(R u90 Z3004 90),(R (R Z6982 u94 94) u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z562,(R (R Z4356 u48 48) u112 112),(R Z7768 u98 98),Z562⟩,⟨Z1383,(R (R Z5460 u48 48) u112 112),Z1383,Z1383⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z6354 u88 88),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3211,Z7169,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4747 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5735,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6510 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R Z7308 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3706,(R (R Z7518 u88 88) u94 94),(R u68 Z181 68)⟩,⟨(R u22 Z1027 22),(R (R Z5008 u48 48) u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1937,Z6066,Z1937,Z1937⟩,⟨Z2859,Z6712,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z397 68),Z3992,(R Z7664 u116 116),(R u68 Z397 68)⟩,⟨Z1200,Z5190,Z1200,Z1200⟩,⟨Z2131,Z6204,Z2131,Z2131⟩,⟨(R u127 Z3056 127),Z7010,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4506,Z7814,(R u108 (R u68 Z611 68) 108)⟩,⟨Z1414,Z5587,Z1414,Z1414⟩,⟨Z2344,(R Z6379 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3244 63),Z7200,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z758,Z4782,Z758,Z758⟩,⟨(R Z1655 u94 94),(R Z5797 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2551 49),(R Z6547 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R (R Z7350 u94 94) u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R Z7423 u94 94),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4857,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R (R Z5839 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u36 Z2667 36),(R Z6591 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R Z7542 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1088 22),(R (R Z5052 u48 48) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2019,Z6110,Z2019,Z2019⟩,⟨(R u49 Z2930 49),Z6930,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z481,Z4138,(R Z7708 u94 94),Z481⟩,⟨(R u90 Z1318 90),(R (R Z5264 u48 48) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2172,Z6280,Z2172,Z2172⟩,⟨(R Z3119 u116 116),(R Z7089 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨Z1440,(R (R Z5648 u48 48) u112 112),Z1440,Z1440⟩,⟨Z2393,Z6434,Z2393,Z2393⟩,⟨(R u63 Z3268 63),(R Z7240 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7466,(R u1 Z42 1)⟩,⟨Z948,Z4910,Z948,Z948⟩,⟨Z1873,Z5879,Z1873,Z1873⟩,⟨(R u22 Z2757 22),Z6639,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3847,(R (R Z7565 u88 88) u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1154,Z5125,Z1154,Z1154⟩,⟨Z2046,Z6140,Z2046,Z2046⟩,⟨(R Z2987 u26 26),(R Z6955 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4210,(R Z7746 u98 98),(R u15 Z518 15)⟩,⟨Z1355,Z5310,Z1355,Z1355⟩,⟨Z2229,Z6326,Z2229,Z2229⟩,⟨Z3184,(R Z7131 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z719,(R (R Z4711 u48 48) u112 112),Z719,Z719⟩,⟨Z1499,(R (R Z5698 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z6483 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7270,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3680,(R Z7503 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z977,Z4964,Z977,Z977⟩,⟨Z1925,Z6034,Z1925,Z1925⟩,⟨(R u63 Z2815 63),Z6695,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3876,(R Z7646 u98 98),(R u79 Z344 79)⟩,⟨Z1188,(R Z5162 u102 102),Z1188,Z1188⟩,⟨Z2107,(R Z6178 u88 88),Z2107,Z2107⟩,⟨(R u90 Z3009 90),(R Z6986 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4440,(R Z7779 u116 116),(R (R Z590 u4 4) u44 44)⟩,⟨Z1392,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1392,Z1392⟩,⟨Z2318,(R (R Z6360 u88 88) u94 94),Z2318,Z2318⟩,⟨Z3220,(R Z7177 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),Z4753,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5743 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2539 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,(R Z7313 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3735,(R (R Z7522 u88 88) u98 98),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1070 u86 86),(R Z5022 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1941,Z6072,Z1941,Z1941⟩,⟨Z2878,Z6894,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4034 u48 48) u112 112),(R Z7675 u116 116),(R u1 Z415 1)⟩,⟨Z1248,(R (R Z5218 u48 48) u112 112),Z1248,Z1248⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨(R u127 Z3063 127),Z7018,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4522,(R Z7831 u116 116),(R u15 Z634 15)⟩,⟨(R u90 Z1423 90),(R Z5599 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2353,(R (R Z6391 u88 88) u116 116),Z2353,Z2353⟩,⟨(R u127 Z3250 127),(R (R Z7205 u88 88) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4802,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6556 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3503,(R Z7374 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7432,(R u65 Z25 65)⟩,⟨(R Z888 u26 26),(R Z4873 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1812 u100 100),(R (R Z5848 u48 48) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),Z6596,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3800,(R Z7546 u88 88),Z247⟩,⟨(R u22 Z1092 22),(R Z5064 u102 102),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2027,(R Z6116 u88 88),Z2027,Z2027⟩,⟨(R u113 Z2946 113),(R Z6936 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z486,Z4160,(R Z7714 u94 94),Z486⟩,⟨(R u90 Z1328 90),(R Z5278 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2181,Z6287,Z2181,Z2181⟩,⟨(R u127 Z3151 127),(R Z7107 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,(R (R Z4660 u48 48) u112 112),Z694,Z694⟩,⟨Z1464,(R Z5654 u102 102),Z1464,Z1464⟩,⟨(R (R Z2398 u102 102) u112 112),Z6443,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3291 127),(R (R Z7245 u94 94) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,Z7473,(R u68 (R u65 Z62 65) 68)⟩,⟨Z952,Z4919,Z952,Z952⟩,⟨Z1892,Z5903,Z1892,Z1892⟩,⟨(R u22 Z2773 22),Z6650,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u15 Z314 15),Z3858,(R Z7615 u116 116),(R u15 Z314 15)⟩,⟨Z1171,Z5131,Z1171,Z1171⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6148,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z2991 u26 26),(R Z6960 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4238 u48 48) u112 112),(R Z7752 u98 98),(R u79 Z543 79)⟩,⟨Z1366,(R (R Z5439 u48 48) u112 112),Z1366,Z1366⟩,⟨(R u108 Z2272 108),(R Z6338 u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3196,Z7146,Z3196,Z3196⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4718 u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u22 Z1508 22),(R Z5718 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2527 113),Z6490,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,(R Z7280 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R (R Z7509 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z985,Z4988,Z985,Z985⟩,⟨Z1929,Z6042,Z1929,Z1929⟩,⟨(R u127 Z2840 127),(R Z6701 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z369,Z3881,(R Z7651 u98 98),Z369⟩,⟨Z1192,Z5175,Z1192,Z1192⟩,⟨Z2112,(R Z6190 u94 94),Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R Z6991 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4460,(R Z7794 u116 116),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1400,Z5492,Z1400,Z1400⟩,⟨Z2327,(R Z6366 u88 88),Z2327,Z2327⟩,⟨(R Z3227 u94 94),(R Z7185 u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4764 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,Z5750,Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R Z6530 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,(R Z7319 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z194,Z3742,(R (R Z7527 u88 88) u98 98),Z194⟩,⟨Z1075,(R Z5028 u102 102),Z1075,Z1075⟩,⟨Z1950,Z6079,Z1950,Z1950⟩,⟨Z2884,Z6905,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z437 65),Z4050,(R (R Z7688 u94 94) u98 98),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R Z5238 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2144,Z6228,Z2144,Z2144⟩,⟨Z3086,(R Z7034 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),Z4544,Z7851,(R u79 Z648 79)⟩,⟨Z1428,Z5606,Z1428,Z1428⟩,⟨Z2357,(R Z6396 u88 88),Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R Z7211 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4811,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6563 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,Z7394,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7437 u94 94),(R u65 Z29 65)⟩,⟨(R Z913 u86 86),(R (R Z4890 u48 48) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1817,(R (R Z5858 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6615,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3826,(R Z7551 u88 88),(R u22 Z267 22)⟩,⟨(R u22 Z1096 22),(R Z5093 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u36 Z2031 36),(R Z6126 u94 94),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2955 113),Z6944,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4174 u48 48) u112 112),(R (R Z7727 u94 94) u116 116),(R u90 Z497 90)⟩,⟨(R (R u90 Z1335 90) u94 94),(R (R Z5288 u48 48) u112 112),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R Z2212 u44 44),Z6298,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z7114,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,(R (R Z4678 u48 48) u112 112),Z702,Z702⟩,⟨Z1490,Z5661,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6456 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7249 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R (R Z7490 u88 88) u94 94),(R u65 Z67 65)⟩,⟨Z966,(R Z4928 u102 102),Z966,Z966⟩,⟨Z1897,Z5931,Z1897,Z1897⟩,⟨(R Z2800 u102 102),(R Z6662 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3862,(R Z7636 u94 94),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R Z5139 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6159 u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u90 Z2998 90),Z6975,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4248,(R Z7764 u98 98),(R u79 Z551 79)⟩,⟨Z1375,(R (R Z5450 u48 48) u112 112),Z1375,Z1375⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6344,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3201,(R Z7155 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),Z4734,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1515 22),(R Z5724 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2531 113),(R Z6498 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z7292,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3699,(R (R Z7513 u88 88) u94 94),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),Z4997,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,(R Z6058 u94 94),Z1933,Z1933⟩,⟨(R u127 Z2849 127),(R Z6706 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u68 Z380 68),Z3885,(R Z7657 u116 116),(R u68 Z380 68)⟩,⟨(R u22 Z1196 22),(R (R Z5183 u48 48) u112 112),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2119,(R Z6196 u98 98),Z2119,Z2119⟩,⟨(R u127 Z3045 127),(R Z6999 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4470,Z7801,(R u108 (R u68 Z606 68) 108)⟩,⟨Z1404,(R (R Z5504 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2338,(R Z6373 u88 88),Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R Z7191 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4773,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1630,(R Z5790 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2547 49),(R Z6539 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R Z7340 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3756,(R Z7532 u88 88),(R u1 Z213 1)⟩,⟨(R u22 Z1080 22),Z5037,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2002,(R Z6091 u116 116),Z2002,Z2002⟩,⟨(R (R Z2907 u88 88) u116 116),Z6909,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4070,(R (R (R Z7694 u94 94) u98 98) u116 116),(R u65 Z447 65)⟩,⟨(R u90 Z1267 90),Z5245,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2154,Z6244,Z2154,Z2154⟩,⟨(R Z3095 u44 44),Z7047,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1432 90),(R Z5623 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2367,Z6402,Z2367,Z2367⟩,⟨(R u127 Z3258 127),Z7220,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4836,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1724 36),Z5817,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2635 113),(R Z6568 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7401 u88 88) u98 98),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7409 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4851,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,(R (R Z5833 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u36 Z2664 36),Z6580,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R Z7538 u88 88),(R u65 Z227 65)⟩,⟨(R u22 Z1085 22),(R (R Z5047 u48 48) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2010,Z6098,Z2010,Z2010⟩,⟨Z2912,Z6917,Z2912,Z2912⟩⟩,⟨⟨Z459,Z4124,(R Z7703 u94 94),Z459⟩,⟨Z1287,Z5260,Z1287,Z1287⟩,⟨(R u108 Z2166 108),Z6260,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3109 108),(R (R Z7084 u88 88) u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z678,(R (R Z4634 u48 48) u112 112),Z678,Z678⟩,⟨Z1437,(R (R Z5639 u48 48) u112 112),Z1437,Z1437⟩,⟨Z2380,Z6416,Z2380,Z2380⟩,⟨Z3264,Z7236,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7451 u98 98),Z35⟩,⟨Z939,Z4901,Z939,Z939⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R Z5869 u48 48) u112 112),(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,⟨(R u113 Z2744 113),Z6626,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3832,(R Z7562 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1141,(R Z5118 u102 102),Z1141,Z1141⟩,⟨Z2040,Z6134,Z2040,Z2040⟩,⟨Z2966,(R Z6950 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u90 Z504 90),Z4188,(R Z7741 u98 98),(R u90 Z504 90)⟩,⟨(R (R u90 Z1340 90) u94 94),(R (R Z5303 u48 48) u112 112),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u108 Z2223 108),(R Z6312 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3175,(R (R Z7125 u94 94) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z712,Z4706,Z712,Z712⟩,⟨(R Z1495 u94 94),(R (R Z5689 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2509 49),Z6472,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z7263,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R (R Z7498 u88 88) u116 116),(R u1 Z104 1)⟩,⟨Z972,Z4955,Z972,Z972⟩,⟨(R Z1920 u102 102),Z6030,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6672,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3873,(R Z7643 u98 98),(R u79 Z340 79)⟩,⟨(R u22 Z1185 22),Z5147,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2096,Z6168,Z2096,Z2096⟩,⟨(R u90 Z3006 90),(R Z6983 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z565,Z4364,Z7769,Z565⟩,⟨Z1388,Z5461,Z1388,Z1388⟩,⟨Z2295,(R Z6356 u88 88),Z2295,Z2295⟩,⟨Z3214,(R Z7170 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z739 15),Z4748,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5736,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6518 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R (R Z7309 u88 88) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3716,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u68 Z184 68)⟩,⟨Z1063,Z5009,Z1063,Z1063⟩,⟨Z1938,Z6067,Z1938,Z1938⟩,⟨Z2871,(R Z6887 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z403 u88 88),Z3998,Z7667,(R Z403 u88 88)⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨Z2133,Z6207,Z2133,Z2133⟩,⟨(R u127 Z3057 127),Z7012,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,Z4510,Z7817,Z618⟩,⟨(R Z1418 u26 26),Z5591,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2345,(R Z6386 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z7202 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4783,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z5798 u48 48) u102 102) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2572 113),(R Z6548 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R Z7351 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R Z7424 u98 98),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4858,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,(R (R Z5843 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2669,(R Z6592 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z238 65),Z3794,(R (R Z7543 u88 88) u116 116),(R u65 Z238 65)⟩,⟨(R u22 Z1089 22),(R (R Z5053 u48 48) u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2022,Z6112,Z2022,Z2022⟩,⟨(R u49 Z2932 49),(R Z6932 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4140,(R (R Z7709 u94 94) u116 116),(R Z483 u26 26)⟩,⟨(R u90 Z1322 90),Z5265,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2174 108),(R Z6283 u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3127 63),(R Z7091 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R (R Z4657 u48 48) u112 112),Z690,Z690⟩,⟨Z1445,(R (R Z5649 u48 48) u112 112),Z1445,Z1445⟩,⟨(R (R Z2395 u102 102) u112 112),Z6436,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R Z7241 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7470,(R u1 Z43 1)⟩,⟨Z949,(R Z4912 u102 102),Z949,Z949⟩,⟨Z1874,Z5883,Z1874,Z1874⟩,⟨Z2767,(R Z6643 u116 116),Z2767,Z2767⟩⟩,⟨⟨Z300,Z3848,(R Z7566 u88 88),Z300⟩,⟨Z1155,Z5126,Z1155,Z1155⟩,⟨(R u36 Z2049 36),Z6142,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2988 u26 26),(R (R Z6956 u88 88) u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4212,(R Z7747 u98 98),(R u15 Z519 15)⟩,⟨Z1356,Z5311,Z1356,Z1356⟩,⟨Z2230,Z6328,Z2230,Z2230⟩,⟨Z3190,(R Z7133 u98 98),Z3190,Z3190⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4712 u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u22 Z1502 22),(R (R Z5702 u48 48) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2524 49),(R Z6484 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7274,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,(R Z7504 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z979,Z4980,Z979,Z979⟩,⟨Z1926,Z6035,Z1926,Z1926⟩,⟨(R u63 Z2826 63),Z6696,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R Z7648 u98 98),(R u79 Z346 79)⟩,⟨Z1189,(R Z5164 u102 102),Z1189,Z1189⟩,⟨Z2108,(R Z6179 u88 88),Z2108,Z2108⟩,⟨(R u90 Z3010 90),(R Z6988 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u68 Z593 68),Z4452,Z7780,(R u68 Z593 68)⟩,⟨Z1393,(R Z5478 u102 102),Z1393,Z1393⟩,⟨Z2319,(R (R Z6362 u88 88) u98 98),Z2319,Z2319⟩,⟨Z3224,(R Z7178 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),Z4755,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5747 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7314 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3737,(R (R Z7523 u88 88) u98 98),(R (R u68 Z191 68) u100 100)⟩,⟨(R Z1071 u86 86),(R Z5024 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1942,Z6074,Z1942,Z1942⟩,⟨Z2880,Z6901,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4036 u48 48) u112 112),Z7677,(R u1 Z423 1)⟩,⟨(R Z1256 u26 26),Z5219,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2141,(R Z6222 u116 116),Z2141,Z2141⟩,⟨Z3068,(R Z7019 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4538 u48 48) u112 112),Z7838,(R u79 Z645 79)⟩,⟨(R u90 Z1424 90),Z5601,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2354,(R (R Z6392 u88 88) u116 116),Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R Z7206 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4804 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R (R Z6559 u98 98) u116 116),Z2594,Z2594⟩,⟨Z3505,(R Z7380 u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R (R Z7434 u94 94) u98 98),(R u65 Z26 65)⟩,⟨(R u90 Z904 90),(R (R Z4879 u48 48) u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1813 u100 100),(R (R Z5849 u48 48) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3810,(R Z7548 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1093 22),(R (R Z5069 u48 48) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2028,Z6118,Z2028,Z2028⟩,⟨(R u113 Z2947 113),Z6937,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4168,(R (R Z7715 u94 94) u116 116),(R u90 Z488 90)⟩,⟨(R u90 Z1329 90),(R (R (R Z5281 u48 48) u102 102) u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2187 u98 98),Z6292,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3152 127),(R Z7108 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,Z4664,Z695,Z695⟩,⟨Z1465,Z5656,Z1465,Z1465⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6450 u94 94),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7246 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,Z7485,(R u68 (R u65 Z63 65) 68)⟩,⟨Z960,Z4922,Z960,Z960⟩,⟨Z1893,Z5907,Z1893,Z1893⟩,⟨Z2774,Z6658,Z2774,Z2774⟩⟩,⟨⟨(R u15 Z315 15),Z3859,Z7629,(R u15 Z315 15)⟩,⟨Z1174,(R (R Z5134 u48 48) u112 112),Z1174,Z1174⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6155,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2992,(R Z6971 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4240 u48 48) u112 112),(R Z7753 u98 98),(R u79 Z544 79)⟩,⟨Z1369,Z5441,Z1369,Z1369⟩,⟨(R u108 Z2278 108),(R Z6339 u116 116),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3197,Z7148,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4720 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1509 22),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2528 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,Z7288,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R Z7510 u88 88),(R u65 Z129 65)⟩,⟨Z988,Z4989,Z988,Z988⟩,⟨Z1930,(R Z6046 u88 88),Z1930,Z1930⟩,⟨(R u127 Z2841 127),(R Z6702 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z377,Z3882,Z7652,Z377⟩,⟨(R u22 Z1193 22),Z5176,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2113,(R Z6192 u94 94),Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R Z6993 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u68 Z602 68),Z4464,(R Z7795 u116 116),(R u68 Z602 68)⟩,⟨Z1401,Z5494,Z1401,Z1401⟩,⟨Z2328,(R Z6367 u88 88),Z2328,Z2328⟩,⟨(R Z3228 u94 94),Z7186,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4765,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1617,Z5751,Z1617,Z1617⟩,⟨(R u49 Z2544 49),(R Z6532 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z7332 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3745,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u1 Z200 1)⟩,⟨(R u22 Z1077 22),Z5029,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1977,Z6086,Z1977,Z1977⟩,⟨Z2888,(R Z6906 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z440 65),Z4052,(R (R Z7689 u94 94) u98 98),(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),Z5240,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2145,Z6230,Z2145,Z2145⟩,⟨(R Z3092 u44 44),Z7036,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4550,(R Z7852 u116 116),(R u79 Z656 79)⟩,⟨Z1429,Z5607,Z1429,Z1429⟩,⟨Z2358,(R Z6398 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4812,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5813 u48 48) u102 102) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6564 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R Z7395 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7441 u94 94) u116 116),(R u65 Z30 65)⟩,⟨Z917,(R (R Z4894 u48 48) u112 112),Z917,Z917⟩,⟨(R u36 Z1819 36),(R (R Z5859 u48 48) u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2733 113),Z6616,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z275,Z3828,(R Z7553 u88 88),Z275⟩,⟨(R u22 Z1100 22),(R (R Z5098 u48 48) u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2033,(R Z6128 u94 94),Z2033,Z2033⟩,⟨(R u113 Z2956 113),Z6945,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z498,(R (R Z4176 u48 48) u112 112),(R (R Z7730 u94 94) u116 116),Z498⟩,⟨(R (R u90 Z1336 90) u94 94),Z5289,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R Z2214 u44 44),Z6302,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7115 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,(R (R Z4680 u48 48) u112 112),Z704,Z704⟩,⟨Z1491,Z5662,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7250 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R (R Z7491 u88 88) u98 98),(R u65 Z69 65)⟩,⟨Z967,(R (R Z4933 u48 48) u112 112),Z967,Z967⟩,⟨Z1911,Z5939,Z1911,Z1911⟩,⟨(R Z2801 u86 86),(R Z6663 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,(R Z7637 u94 94),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),Z5141,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6160 u116 116),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z3001 90),Z6978,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4250,(R Z7765 u98 98),(R u79 Z555 79)⟩,⟨Z1376,Z5453,Z1376,Z1376⟩,⟨(R (R u108 Z2291 108) u112 112),Z6346,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3203,Z7156,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z732 15),Z4736,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1516,(R (R Z5728 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R Z6500 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R Z7296 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3701,(R (R Z7514 u88 88) u94 94),(R u68 Z175 68)⟩,⟨(R u68 Z1010 68),Z5000,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1934,(R Z6062 u98 98),Z1934,Z1934⟩,⟨(R u127 Z2850 127),(R Z6707 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u68 Z386 68),Z3886,Z7659,(R u68 Z386 68)⟩,⟨(R u22 Z1197 22),(R (R Z5187 u48 48) u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2121,Z6198,Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z7002,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4478 u102 102),Z7804,(R u108 Z607 108)⟩,⟨Z1411,(R (R Z5505 u48 48) u112 112),Z1411,Z1411⟩,⟨Z2339,(R Z6374 u88 88),Z2339,Z2339⟩,⟨(R u63 Z3239 63),(R Z7192 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4775 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1631,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1631,Z1631⟩,⟨(R u49 Z2548 49),(R Z6540 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,Z7341,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z218,Z3763,(R Z7533 u88 88),Z218⟩,⟨(R u22 Z1081 22),(R (R Z5038 u48 48) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2004,(R Z6092 u116 116),Z2004,Z2004⟩,⟨(R (R Z2908 u88 88) u116 116),Z6910,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4072,(R (R Z7695 u94 94) u98 98),(R u65 Z449 65)⟩,⟨(R u90 Z1268 90),Z5247,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2155,Z6248,Z2155,Z2155⟩,⟨(R Z3096 u44 44),(R Z7050 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4612 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1433 90),(R (R Z5628 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2368,(R Z6406 u94 94),Z2368,Z2368⟩,⟨(R u127 Z3259 127),(R Z7227 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z810 u112 112),Z4837,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u36 Z1725 36),(R (R Z5819 u48 48) u112 112),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R Z7402 u88 88),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32893 ok32893)
