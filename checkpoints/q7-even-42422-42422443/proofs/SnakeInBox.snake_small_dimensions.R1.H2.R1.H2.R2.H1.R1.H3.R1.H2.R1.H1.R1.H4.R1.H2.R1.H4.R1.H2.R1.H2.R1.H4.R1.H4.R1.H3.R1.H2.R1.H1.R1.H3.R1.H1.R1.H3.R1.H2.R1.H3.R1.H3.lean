import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s28653 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178861) (lf 9002947957855609290808) (lf 90117)) (node (lf 1376388) (lf 783712100559470620) (lf 1376388) (lf 1376388)) (node (lf 100949364644900102929432590) (lf 131955757547606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 1098993765584724050) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 878304193193394216) (lf 13624270987) (lf 13624270987)) (node (lf 12684992653) (lf 100066832859176) (lf 12684992653) (lf 12684992653)) (node (lf 51132995510293) (lf 76972189679628) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 666609713886167052) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 1117005970372755534) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 837765192095268910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 1004413778718703654) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 7748461254658811691028) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 927820693310439440) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150084252) (lf 13825065012) (lf 138551150084252) (lf 138551150084252)) (node (lf 7852630117) (lf 909828286174543928) (lf 7852630117) (lf 7852630117)) (node (lf 3178809) (lf 891816085010481200) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3252619) (lf 936852083834486844) (lf 1089541)) (node (lf 1035927981128999046) (lf 1008892084880834588) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6510223439) (lf 8265123242996786741326) (lf 6510223439) (lf 6510223439)) (node (lf 66528305913909) (lf 7674512142180183867400) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 702640716170477700) (lf 107214061076526) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703087) (lf 9298167911833444024360) (lf 7583703087) (lf 7583703087)) (node (lf 16443416725) (lf 945832893937762316) (lf 16443416725) (lf 16443416725)) (node (lf 68727329366109) (lf 936825693676109836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659591) (lf 1135043458626453624) (lf 5838659591) (lf 5838659591)) (node (lf 16711622839) (lf 7600896323561772761134) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1004413778987139114) (lf 139103322218715) (lf 139103322218715)) (node (lf 3285391) (lf 882796790993518630) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939732) (lf 102264245534736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 1080981565829988404) (lf 1614019) (lf 1614019)) (node (lf 16711999657) (lf 909832140706365500) (lf 16711999657) (lf 16711999657)) (node (lf 3227973) (lf 1098987168514752560) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3408255) (lf 9002920943954426413126) (lf 1613957)) (node (lf 12416524425) (lf 117658213859356) (lf 12416524425) (lf 12416524425)) (node (lf 123159329751184) (lf 1004384089891045384) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147479) (lf 882780298319101960) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 1597492) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 1135001672419278892) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101255893) (lf 860288693830090772) (lf 15101255893) (lf 15101255893)) (node (lf 1139548161054572732) (lf 7748515293456293724172) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416360585) (lf 6715371526736136437776) (lf 12416360585) (lf 12416360585)) (node (lf 102816351084699) (lf 8855364992568851546158) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 111057050353712) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 1098971775351783466) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 7896134284241535614992) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 9150566945342316298294) (lf 118211393151111) (lf 118211393151111)) (node (lf 1126030764498567338) (lf 1004417079266902084) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211601) (lf 9002839868166017318962) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740061023700435124228) (lf 1008913528579162128) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944578930204810) (lf 8855211866882985787432) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410953375891) (lf 1004417075240370184) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693419988264583224) (lf 828737105475076104) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 936828446616682632) (lf 1080971125435793466) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325524332597) (lf 136350985551916) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 1098983322371915796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 828743699055116308) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 9297933711458680799248) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 9150666020136072118318) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474257) (lf 1004403883919212594) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408175) (lf 828760191729549360) (lf 3408175) (lf 3408175))) (node (node (lf 270353) (lf 9150566924451595370512) (lf 270353) (lf 270353)) (node (lf 12175328513094792527882) (lf 9298239979323086733370) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 108858899685446) (lf 16040943823) (lf 16040943823)) (node (lf 3539291) (lf 846777892263657528) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 9003002001051137835064) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 7600842270470639566876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967751) (lf 131956025983066) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 134153237332076) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 963877533915988008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 116559507521576) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916741) (lf 860288693293219852) (lf 14295916741) (lf 14295916741)) (node (lf 8255135803) (lf 9002677717688710758412) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 1008923977362178134) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3825655861) (lf 963865983540690990) (lf 3825655861) (lf 3825655861)) (node (lf 51133398294557) (lf 990883183862710310) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056881) (lf 7748515297854340235284) (lf 1056881) (lf 1056881))) (node (node (lf 121506572230797) (lf 1008885487811067920) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094107697) (lf 15033172020) (lf 4094107697) (lf 4094107697)) (node (lf 6912794663) (lf 990896933730746424) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 990895278289027120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 9003002003250161090620) (lf 1409392645)) (node (lf 26940786663433) (lf 100066027552796) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412305) (lf 8265123246295321624660) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434528969722038816768052) (lf 6567788562548890320904) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 774704907479523460) (lf 927848737299611694) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583703085) (lf 6862972516317008347180) (lf 7583703085) (lf 7583703085)) (node (lf 9003002017000365523092) (lf 76973062479884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658288700) (lf 6936804511016068513804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1499287) (lf 6715317483540607893520) (lf 1499287) (lf 1499287)) (node (lf 33539064487979) (lf 8855274920576303972398) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 1098983323848310826) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 9002812839971183280166) (lf 3227913) (lf 3227913))) (node (node (lf 270363) (lf 8264979093723850162192) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 9150422830154240180278) (lf 1613893) (lf 1613893)) (node (lf 16108011688) (lf 945860937725395004) (lf 16108011688) (lf 16108011688)) (node (lf 3162439) (lf 990906273405468720) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 878287698908119056) (lf 8117513257211776352326) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 136349911810076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430928) (lf 105012487651336) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130791) (lf 74774038839304) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 123158389325876) (lf 18143082815497) (lf 18143082815497)) (node (lf 102266796662930) (lf 8264961094718503436332) (lf 102266796662930) (lf 102266796662930)) (node (lf 1843415) (lf 882810540257738772) (lf 1843415) (lf 1843415)) (node (lf 1056879) (lf 891789699281633292) (lf 1056879) (lf 1056879))) (node (node (lf 1515681) (lf 9150341744470226436112) (lf 1515681) (lf 1515681)) (node (lf 7010609527555859234970) (lf 8855392014166615818286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 122609505796144) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 7674674290458467172394) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 9298086833846011674640) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 116560715481146) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429734148749317144620) (lf 1004423676336767044) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277139) (lf 9002857882564526833714) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11342520453) (lf 878297595318222876) (lf 11342520453) (lf 11342520453)) (node (lf 26941055131661) (lf 6715398561528040243240) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 74774039224328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130805) (lf 7674692286165279014920) (lf 16712130805) (lf 16712130805))) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530132) (lf 8855364991469339918380) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139083) (lf 105014500917286) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 909808493555744788) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 927841584031383604) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 882803389875388466) (lf 843877) (lf 843877)) (node (lf 3227955) (lf 990889780730806320) (lf 3227955) (lf 3227955))) (node (node (lf 10805813393) (lf 9298167898639304491024) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 123159127523406) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 945866978798223434) (lf 16040714415) (lf 16040714415)) (node (lf 3293533) (lf 7748515317645549535288) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 8117450201319434911804) (lf 1597573)) (node (lf 96218610196615) (lf 9150368772665060474908) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 136354475212896) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 6936606350433440595976) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652990688889487364) (lf 878297596391964716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 131952670539816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785941) (lf 1004406080392364044) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 6789167508031340363788) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295408787) (lf 1008926176385433690) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136297) (lf 6863008546213539004462) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 1099000915765919782) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 9002920916466635718676) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506840682637) (lf 7600878292670588829712) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441222253529727024) (lf 954876376337989684) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1892519) (lf 1098983324787834936) (lf 1892519) (lf 1892519)) (node (lf 3408193) (lf 936856480001851440) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 9002920942854914785348) (lf 10000343173)) (node (lf 12416524455) (lf 7600896313666168111132) (lf 12416524455) (lf 12416524455)) (node (lf 7583965201) (lf 9298239996915272777818) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 7674593206973476683784) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 1008901980485435427) (lf 5301985295) (lf 5301985295)) (node (lf 91882494582086001678942224) (lf 7895990184446622285868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134471) (lf 860278798225293332) (lf 14430134471) (lf 14430134471)) (node (lf 141304224719069) (lf 7674674273965792755724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159239) (lf 7822122127965194256400) (lf 12282159239) (lf 12282159239)) (node (lf 11585104750433446281242) (lf 116559910174766) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232520916) (lf 105015708942384) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326221) (lf 9002839861568947552294) (lf 3326221) (lf 3326221))) (node (node (lf 221207) (lf 116557896908816) (lf 221207) (lf 221207)) (node (lf 14228693186) (lf 131953610063926) (lf 14228693186) (lf 14228693186)) (node (lf 7315742795) (lf 103361341546556) (lf 7315742795) (lf 7315742795)) (node (lf 3457353) (lf 115455969345584) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 107212047810576) (lf 9003002010946742485066) (lf 11208351879)) (node (lf 129204361732267) (lf 6420241649148895789096) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 860288693024784392) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 9002812823478508863496) (lf 16577781975) (lf 16577781975))) (node (node (lf 44533509398537) (lf 13087719478) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620322962) (lf 7822257251347178405932) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2040021) (lf 1004411578487455764) (lf 2040021) (lf 2040021)) (node (lf 1007711) (lf 936825695555420172) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 6862963493724590800912) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 9150548926545760272430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695248) (lf 120959097602096) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211559) (lf 9002839863767970807850) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 8855391997673941401616) (lf 1826967) (lf 1826967)) (node (lf 4765294601) (lf 136351925076026) (lf 4765294601) (lf 4765294601)) (node (lf 1957999) (lf 1098986069003329604) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 9002947954557074407474) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2885787659) (lf 963877533110681628) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 8855220874082240544808) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 860268902083624972) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 7748515291257270468616) (lf 17249018101) (lf 17249018101))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 11437233557518980268054) (lf 9150539918246993887276) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 120410684874907) (lf 860288695038050342) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 1098959680723877908) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569877) (lf 8043564121643404345360) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 1080963973643681844) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 990896933328093234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 882806686598234160) (lf 3391797) (lf 3391797))) (node (node (lf 15100813457) (lf 92369446043676) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 117661971955796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279995991998988336) (lf 1099000918181838922) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408225) (lf 7674737348549831868472) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 7748524327043827548220) (lf 1204363)) (node (lf 100617059360903) (lf 927827290380206108) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297806) (lf 138555109113976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159701) (lf 6124985639985762959368) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95118293049483) (lf 1008913530458210348) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 8265096200508301541416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482325) (lf 909804096918732812) (lf 16443482325) (lf 16443482325)) (node (lf 16846250171) (lf 828739301008605196) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408773) (lf 1117015865977405536) (lf 14295408773) (lf 14295408773)) (node (lf 8120639529) (lf 8264961095818015064110) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726983196) (lf 1004403883382341674) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3162371) (lf 9003001981259928535060) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730837) (lf 8264961079325340647440) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 1135020364117164084) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1004410481660166204) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 1098986069003108400) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155205) (lf 3441021) (lf 8117513256112264724548) (lf 1155205)) (node (lf 11342766217) (lf 8855274910680699322396) (lf 11342766217) (lf 11342766217)) (node (lf 123709085573265) (lf 120959097626716) (lf 123709085573265) (lf 123709085573265)) (node (lf 136355885498580) (lf 7674611221371986198536) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 13892722831) (lf 1116999921649516590) (lf 13892722831) (lf 13892722831)) (node (lf 32439150206995) (lf 9297942734051098345516) (lf 32439150206995) (lf 32439150206995)) (node (lf 14430036119) (lf 1004396185324437524) (lf 14430036119) (lf 14430036119)) (node (lf 1153060609606975708) (lf 7674692288364302270476) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237129) (lf 9297861653864642740240) (lf 1237129) (lf 1237129)) (node (lf 138001394393267) (lf 136351119769646) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763703452) (lf 107764957872176) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178773) (lf 882798990016774186) (lf 3178773) (lf 3178773))) (node (node (lf 10551960966120767406094) (lf 131951059927056) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1630279) (lf 9150512902146787754038) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 891820484734795844) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 134148204101680) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 927848735286345744) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 94569274638376) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 882810539452432392) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 7453313342881852227592) (lf 2039929) (lf 2039929))) (node (node (lf 114908697043081) (lf 1116999922186387510) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834773) (lf 117659287601196) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 945837291984273428) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889000144529899614) (lf 747678905225494548) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10537361547) (lf 7895981161854204739600) (lf 10537361547) (lf 10537361547)) (node (lf 4094124061) (lf 9298140893534214635566) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450596896) (lf 134153237332016) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195179) (lf 9002857878166480322602) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 8265105194513416765456) (lf 1318945) (lf 1318945)) (node (lf 180325276237832) (lf 8043744288718243676218) (lf 180325276237832) (lf 180325276237832)) (node (lf 16175194347) (lf 1004417079401119814) (lf 16175194347) (lf 16175194347)) (node (lf 3359067) (lf 7453331383668640809016) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10403029131) (lf 1135014318951071772) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 927833887449972776) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158341) (lf 747674510333100044) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114361) (lf 936823496532164616) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013723795) (lf 954876383787122766) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8855446056262632734764) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 882810541465698342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 9002812830075578630164) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280084) (lf 9297942718657935556624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 981886979388424244) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990891) (lf 1004406083345154104) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 945857082320945200) (lf 3408183) (lf 3408183))) (node (node (lf 11611218053) (lf 94568469331996) (lf 11611218053) (lf 11611218053)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 990907379560972370) (lf 140753663541456) (lf 140753663541456)) (node (lf 3514795) (lf 9002902921859335503928) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 8117513249515194957880) (lf 155653)) (node (lf 1409156) (lf 6715398554930970476572) (lf 1409156) (lf 1409156)) (node (lf 114912858300615) (lf 136353804124246) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 1099000918718709842) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 13087604776) (lf 11476885643) (lf 11476885643)) (node (lf 103365704237196) (lf 7822239234749645635624) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327672045589) (lf 860285394758287372) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 7231790286609372577804) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 1135020368882270286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 11677368366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 936853736994242598) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 8117396136133673811988) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186389) (lf 954842291477315600) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 14227767348) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 1004413779926663224) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 909830483788398640) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3375481) (lf 9002947960054632546364) (lf 872488965)) (node (lf 1035927981531652230) (lf 1080949679992504348) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7583965263) (lf 9150593980134220103758) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 7748299118475156291592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774698310208405636) (lf 878301994572759086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688721) (lf 9298275998224501112872) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330671253) (lf 1004418175020449804) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366077) (lf 990868890009862156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 6198808649475800924176) (lf 5838921751) (lf 5838921751)) (node (lf 16711622825) (lf 7822257252446690033710) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 936842187357421610) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293443) (lf 891803990382477350) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 7600896307069098344464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 1135024762163740724) (lf 1630403) (lf 1630403)) (node (lf 16712081577) (lf 909830485197799484) (lf 16712081577) (lf 16712081577)) (node (lf 3260741) (lf 936859778536783920) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 7748569368537659473990) (lf 2617319431)) (node (lf 1400875) (lf 119857237147676) (lf 1400875) (lf 1400875)) (node (lf 131955422773392) (lf 860278797419986952) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147447) (lf 891787497708060680) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 113262784528436) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 6863008545114027376684) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711868629) (lf 1004403881905946644) (lf 16711868629) (lf 16711868629)) (node (lf 1153060609204125884) (lf 882782500026875916) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1220745) (lf 92368640737296) (lf 1220745) (lf 1220745)) (node (lf 138001260109995) (lf 9150512897748741242926) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 122609103093808) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 9002812842170206535722) (lf 3440925) (lf 3440925))) (node (node (lf 1826977) (lf 8043708236831480463376) (lf 1826977) (lf 1826977)) (node (lf 127007486173319) (lf 9150593966940080570422) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930605) (lf 945863686705791044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162451) (lf 7231970451485188653106) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9731907719) (lf 1080971122617221136) (lf 9731907719) (lf 9731907719)) (node (lf 1053944579064422538) (lf 9150359772062875484200) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092909203) (lf 945830694914506760) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693423836756623416) (lf 9002839845076273135624) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 936836693155233932) (lf 1135014320964337722) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 1098959680724262932) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 846758097833033748) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 783705503489703952) (lf 12550627467) (lf 12550627467)) (node (lf 4094074925) (lf 9298239972726016966702) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 860290894866645042) (lf 17248821457) (lf 17248821457)) (node (lf 3211569) (lf 846774590507466800) (lf 3211569) (lf 3211569))) (node (node (lf 6509830161) (lf 9298140877041540218896) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 116562057658446) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943791) (lf 1098987168514957382) (lf 16040943791) (lf 16040943791)) (node (lf 3178845) (lf 9002857885863061717048) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1098979471933669432) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 7822203199355556839452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 136354072559706) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 134155384815724) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 981891932425502760) (lf 1155085) (lf 1155085)) (node (lf 11142328842871013457934) (lf 117659019165736) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16443416787) (lf 1004403881369075724) (lf 16443416787) (lf 16443416787)) (node (lf 16980599027) (lf 6789149493632830849036) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981059645083369476) (lf 1080981571400237142) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136309) (lf 1008901980485484590) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 105014501408806) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056865) (lf 8117450179329202356244) (lf 1056865) (lf 1056865))) (node (node (lf 121508719730843) (lf 1080943082922737680) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825606689) (lf 16107044916) (lf 3825606689) (lf 3825606689)) (node (lf 1958119) (lf 105015709368376) (lf 1958119) (lf 1958119)) (node (lf 3522875) (lf 103361341259824) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 1098981670956924988) (lf 4630618117)) (node (lf 31338833174537) (lf 9150404801462079504412) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 8855446078252865290324) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676543674628493180980) (lf 6936723444023752441864) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 954870335063883822) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 95669054717996) (lf 3288670225) (lf 3288670225)) (node (lf 12618104422856248672326) (lf 1098983321835044876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139105067245789) (lf 7231952416195958210572) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1761431) (lf 6862891436130552741904) (lf 1761431) (lf 1761431)) (node (lf 32439015923739) (lf 9150422825756193669166) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218709) (lf 1099000916034355242) (lf 139103322218709) (lf 139103322218709)) (node (lf 3178765) (lf 6936804525309719674918) (lf 3178765) (lf 3178765))) (node (node (lf 270359) (lf 9150422809263519252496) (lf 270359) (lf 270359)) (node (lf 6778691653) (lf 116560447045686) (lf 6778691653) (lf 6778691653)) (node (lf 16644882600) (lf 1004418178241675324) (lf 16644882600) (lf 16644882600)) (node (lf 3211591) (lf 114356457701424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 878294295977984016) (lf 9002956972751445442630) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 138548935098396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1098953083654111240) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175837705) (lf 131954482479156) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053390700723) (lf 8855256905078282829868) (lf 133053390700723) (lf 133053390700723)) (node (lf 2040023) (lf 882786897200971796) (lf 2040023) (lf 2040023)) (node (lf 1056863) (lf 9002902897670079692812) (lf 1056863) (lf 1056863))) (node (node (lf 1515657) (lf 6420241635954756255760) (lf 1515657) (lf 1515657)) (node (lf 9224227824150620029098) (lf 9298113871936450363438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 115461539381296) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 7748461266753439596586) (lf 3440927) (lf 3440927))) (node (node (lf 1826971) (lf 7896161305839299887120) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 117660227125306) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314407980) (lf 107764958199876) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342675) (lf 9002893911361545863218) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11342585993) (lf 107212853116956) (lf 11342585993) (lf 11342585993)) (node (lf 59926672416811) (lf 6862972514117985091624) (lf 59926672416811) (lf 59926672416811)) (node (lf 8929188018558074372242) (lf 1098983321566609416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2040055) (lf 846751503984590856) (lf 2040055) (lf 2040055))) (node (node (lf 3422724115) (lf 14228676692) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950966136852) (lf 9150512896649229615148) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510733373595) (lf 860285396503117862) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 936830091722620948) (lf 2056383) (lf 2056383))) (node (node (lf 18143888187405) (lf 7600842263873569800208) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107757) (lf 954863182198259764) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 1004410480989077554) (lf 876645) (lf 876645)) (node (lf 3309875) (lf 97863783039024) (lf 3309875) (lf 3309875))) (node (node (lf 15100813469) (lf 9150666003643397701648) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 131955220676686) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 990902975072010314) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342685) (lf 8117450199120411656248) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 882808888305942588) (lf 1138823)) (node (lf 127005338443943) (lf 9297942725255005323292) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717199) (lf 138553498501216) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 7674476113383164837896) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997285959254020) (lf 107213926858796) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 136350717116456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 882810539720867852) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 6936741460621285212172) (lf 16846315739) (lf 16846315739))) (node (node (lf 117108525670547) (lf 1080983770423492698) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639465) (lf 7600878309163263246382) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 105014769352746) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 9002947938064399990804) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719763613) (lf 7822239221555506102288) (lf 121508719763613) (lf 121508719763613)) (node (lf 1441222253529727008) (lf 963883575726948404) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040911047) (lf 1099000916973879352) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 945863679390810160) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122437) (lf 3375485) (lf 7748569367438147846212) (lf 1122437)) (node (lf 11342766217) (lf 7822257242551085383708) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192721) (lf 105012756471820) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028053) (lf 9002758780282980319240) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956875) (lf 1008901980485607470) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 8264925065921484406828) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 747678908379611156) (lf 16577650899) (lf 16577650899)) (node (lf 141304224719037) (lf 828739304498331660) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642887) (lf 7895909104260166680592) (lf 14429642887) (lf 14429642887)) (node (lf 11585104750433446215706) (lf 117659421818926) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1008927827197329564) (lf 122607894986800) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3457297) (lf 7674692302657953431590) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 117657408552976) (lf 221199) (lf 221199)) (node (lf 13222035588) (lf 136351656640566) (lf 13222035588) (lf 13222035588)) (node (lf 7315742763) (lf 1098983325056270396) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 1098993765584617520) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 878301992559493136) (lf 9003002014245277368400) (lf 13355835527)) (node (lf 102815948431499) (lf 774711498374479912) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 1004403881100640264) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 6936804508817045258248) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907429036952849072140) (lf 927848737836482614) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33538930286643) (lf 9150422824656682041388) (lf 33538930286643) (lf 33538930286643)) (node (lf 2040033) (lf 909808494965243924) (lf 2040033) (lf 2040033)) (node (lf 974959) (lf 9002947933666353479692) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 94567664025616) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 9298122879135705120814) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 120952655151152) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 7231970447087142141994) (lf 3227943) (lf 3227943))) (node (node (lf 1564815) (lf 9150539902853831098384) (lf 1564815) (lf 1564815)) (node (lf 5436399625) (lf 138550948364346) (lf 5436399625) (lf 5436399625)) (node (lf 7584211023) (lf 1099000917779185732) (lf 7584211023) (lf 7584211023)) (node (lf 3473751) (lf 1098976173398786098) (lf 3473751) (lf 3473751)))) (node (node (node (lf 5033271307) (lf 1008913529384468508) (lf 5033271307) (lf 5033271307)) (node (lf 33538393350157) (lf 9150368779262130241576) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995625029) (lf 666609717040283660) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018101) (lf 9002893888271801679880) (lf 17249018101) (lf 17249018101))) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968695334) (lf 8265105209906579554348) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 138003407790235) (lf 1004403883113906214) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 6789203541226405904404) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569869) (lf 8264925050528321617936) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399599773) (lf 1135007169977434164) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925351) (lf 105015306715186) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 891813885987192880) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 7822176177757792567324) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 119860995244116) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323012656) (lf 945870277333106768) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3440993) (lf 7748524324844804292664) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 891816087560699964) (lf 1597579)) (node (lf 127005875364007) (lf 954848888547082268) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125265038) (lf 8043735292514105196622) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306159669) (lf 666607514862911496) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 95117487743109) (lf 1080971124496269356) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719405) (lf 9150539916047970631720) (lf 3288719405) (lf 3288719405)) (node (lf 14832803989) (lf 1004413776973873164) (lf 14832803989) (lf 14832803989)) (node (lf 16846119099) (lf 846753699786522636) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 1135030264486920288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511308765289750364200) (lf 8855256906177794457646) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12839492374438441861148) (lf 860290894329774122) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3187075) (lf 1098959680724369428) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730829) (lf 8855256889685120040976) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 1080980466318344244) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 891817742196850748) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 936857579513495600) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 9002956971651933814852) (lf 13221601413)) (node (lf 12416524425) (lf 9297996768450533867548) (lf 12416524425) (lf 12416524425)) (node (lf 132505178595473) (lf 860264503768612872) (lf 132505178595473) (lf 132505178595473)) (node (lf 138554908754132) (lf 801715503818473480) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 11745222795) (lf 1135014320159031342) (lf 11745222795) (lf 11745222795)) (node (lf 92487031319406406334308386) (lf 837764092583641132) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116164807) (lf 105013292957716) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 846753703007846412) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1515671) (lf 6346436645261274316816) (lf 1515671) (lf 1515671)) (node (lf 103916399583387) (lf 138550143057966) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232471708) (lf 107758515421232) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293461) (lf 936842186350526506) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 136349106503696) (lf 1319067) (lf 1319067)) (node (lf 5839118407) (lf 8855392018564662329398) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 909834889686761540) (lf 16846250187) (lf 16846250187)) (node (lf 3440975) (lf 6936804531906789441586) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7305658333200028598407) (lf 954870333050617872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199746654346) (lf 7600833269868454576168) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133605361361107) (lf 882780300131205128) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756623476) (lf 7674674271766769500168) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 114909770817677) (lf 1135014320695902262) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325524299827) (lf 119858310889516) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978131) (lf 990873288258060308) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105595) (lf 9002758786880050085908) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 8264916043329066860560) (lf 12550643867) (lf 12550643867)) (node (lf 8389107771) (lf 8855446057362144362542) (lf 8389107771) (lf 8389107771)) (node (lf 15101305041) (lf 134148203995184) (lf 15101305041) (lf 15101305041)) (node (lf 3244331) (lf 7674728333653995716650) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 9150548910053085855760) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 945864779774967878) (lf 16175194343) (lf 16175194343)) (node (lf 3391835) (lf 7674692312553558081592) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476770955) (lf 878297596123529256) (lf 11476770955) (lf 11476770955)) (node (lf 12684992683) (lf 954855485616848936) (lf 12684992683) (lf 12684992683)) (node (lf 46734814781461) (lf 860280996711710732) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105593) (lf 9002947931467330224136) (lf 2105593) (lf 2105593))) (node (node (lf 14161207443) (lf 963883583041880142) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 9150593961442522431532) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 882796792805621798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 6936804515414115024916) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 819734300642934800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332482716) (lf 1008908577555300404) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925315) (lf 882810542673657912) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 101162317971504) (lf 3424567) (lf 3424567))) (node (node (lf 11544100996) (lf 8264916049926136627228) (lf 11544100996) (lf 11544100996)) (node (lf 44535523139655) (lf 138552693194836) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 990907373118521426) (lf 1990771) (lf 1990771)) (node (lf 3539297) (lf 7748569360841078079544) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155655) (lf 3260781) (lf 9002956965054864048184) (lf 155655)) (node (lf 1368103) (lf 6862972507520915324956) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 138552827412566) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 120953527591004) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 927848736896958504) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 801717705861644300) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 7674512144379207122956) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 1080980471888609364) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 927837185984856110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 945860936248999974) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056889) (lf 9002839851673342902292) (lf 1056889) (lf 1056889))) (node (node (lf 121506572230805) (lf 963849490866274320) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 14362001460) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1004417078461595704) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 936852081955274800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 8117513251714218213436) (lf 1409359877)) (node (lf 1384489) (lf 1134992876326256668) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 8043744303011894837332) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389332) (lf 9002677715489687502856) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 774704907479523466) (lf 878304193596047406) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288703017) (lf 783720896652492844) (lf 3288703017) (lf 3288703017)) (node (lf 134705007206549) (lf 990868890211549196) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329235005) (lf 76973062094860) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237139) (lf 6346382602065745772560) (lf 1237139) (lf 1237139)) (node (lf 136351858475176) (lf 7896044228741662457902) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 945860936517435434) (lf 139103053766869) (lf 139103053766869)) (node (lf 3318163) (lf 936839987327270950) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 7822257235954015617040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 1008926169741606964) (lf 1663171) (lf 1663171)) (node (lf 16644964582) (lf 1004413780195098684) (lf 16644964582) (lf 16644964582)) (node (lf 3293509) (lf 1098989367538040880) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 936857581392625734) (lf 4764803079)) (node (lf 32438747504683) (lf 123155772080156) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670224) (lf 747672311309844488) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986667575) (lf 936823494652854280) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 117660831105076) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 100067101294636) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761493) (lf 860290892853379092) (lf 1761493) (lf 1761493)) (node (lf 1056891) (lf 9002893890470824935436) (lf 1056891) (lf 1056891))) (node (node (lf 1515669) (lf 7822176171160722800656) (lf 1515669) (lf 1515669)) (node (lf 138001260109979) (lf 9298086850338686091310) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 114362027737136) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 7231952432688632627242) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 8265069165716397735952) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 9298239977124063477814) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 945863680263340100) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195219) (lf 7305757427780161077298) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11342520455) (lf 1116999919636250640) (lf 11342520455) (lf 11342520455)) (node (lf 1417261) (lf 9297933724652820332584) (lf 1417261) (lf 1417261)) (node (lf 133605361344659) (lf 990866691188293640) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693423836756607032) (lf 7231970428395444469768) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 936836693155233928) (lf 13826023502) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524299797) (lf 7896134299634698403884) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 1099000914557960212) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 882786895388868628) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 6715398548333900709904) (lf 14698111115) (lf 14698111115)) (node (lf 4094074909) (lf 9298276001523035996206) (lf 4094074909) (lf 4094074909)) (node (lf 15101206689) (lf 1004406082942500914) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 882803388063301680) (lf 3244337) (lf 3244337))) (node (node (lf 794657) (lf 8855446040869469945872) (lf 794657) (lf 794657)) (node (lf 99740291233317385788735498) (lf 117661569302606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 1099000917913403462) (lf 16040911055) (lf 16040911055)) (node (lf 3244381) (lf 7305793459875714990136) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 7305793462074738245692) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 7895990175650529263644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 138553095848026) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 630578717843881992) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 1008913530189774888) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328842871013425166) (lf 119858042454056) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14295916693) (lf 860290892316508172) (lf 14295916693) (lf 14295916693)) (node (lf 16980599019) (lf 7674593209172499939340) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371454885892) (lf 1117010368419266646) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825655849) (lf 1080959575597154350) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057749) (lf 91266713640998) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050873) (lf 9002893894868871446548) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521223348365) (lf 1134986279256490000) (lf 88521223348365) (lf 88521223348365)) (node (lf 8657510449) (lf 16643981364) (lf 8657510449) (lf 8657510449)) (node (lf 2023655) (lf 101162318291000) (lf 2023655) (lf 2023655)) (node (lf 3350935) (lf 1098981670956531760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 7748524331441874059332) (lf 4630683653)) (node (lf 31339370061833) (lf 9297978754052024352796) (lf 31339370061833) (lf 31339370061833)) (node (lf 7584096337) (lf 9150593983432754987092) (lf 7584096337) (lf 7584096337)) (node (lf 139104933028083) (lf 7231871349203642138632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 963877534318641198) (lf 3154255887) (lf 3154255887)) (node (lf 7583703081) (lf 7600842279266732589100) (lf 7583703081) (lf 7583703081)) (node (lf 12618104422856248672278) (lf 1098955282677751820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245757) (lf 7305739392490930634764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159251) (lf 85771570872336) (lf 12282159251) (lf 12282159251)) (node (lf 11584825526706189451290) (lf 9297996778346138517550) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139103322218653) (lf 105015306240048) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244301) (lf 7231952430489609371686) (lf 3244301) (lf 3244301))) (node (node (lf 270351) (lf 9297996761853464100880) (lf 270351) (lf 270351)) (node (lf 5704818693) (lf 117659958689846) (lf 5704818693) (lf 5704818693)) (node (lf 16644964520) (lf 990896933999181884) (lf 16644964520) (lf 16644964520)) (node (lf 3227975) (lf 1098992666072973360) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 878296495001272336) (lf 9003002008747719229510) (lf 11208302727)) (node (lf 102816082665643) (lf 9150539909450900865052) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618231379) (lf 801715506838388744) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 6936777487219280986120) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361882121) (lf 138546787147828) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053122240658) (lf 9150404810258172526636) (lf 133053122240658) (lf 133053122240658)) (node (lf 16711950549) (lf 1004410478975811604) (lf 16711950549) (lf 16711950549)) (node (lf 1007735) (lf 9002920912068589207564) (lf 1007735) (lf 1007735))) (node (node (lf 828750302433935496) (lf 774698304234946576) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029082) (lf 8265105211006091182126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 115455096930352) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 8117396148228301717546) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 8043735258429244735504) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 123157785346106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 107759388057668) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359063) (lf 9002902918560800620594) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756683911430455428) (lf 13087506460) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124898317) (lf 95668786282536) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206032956583854226) (lf 1098953083654496264) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130745) (lf 9002857859474782650376) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 9298086849239174463532) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 801731999512805414) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023663) (lf 945837291111579668) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 7822203192758487072784) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107741) (lf 963870381587218484) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 1004411580500721714) (lf 942183) (lf 942183)) (node (lf 3326259) (lf 1098976173398310960) (lf 3326259) (lf 3326259))) (node (node (lf 1319057) (lf 9298239956233342550032) (lf 1319057) (lf 1319057)) (node (lf 129207314768011) (lf 136353267253326) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974385) (lf 111057922941002) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 882806689282687032) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 9002893916859104002108) (lf 1204359)) (node (lf 100616656707719) (lf 819740897712701468) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 136355548954736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 630578721870413832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720907) (lf 13087637548) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 138549740404776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 882782499154460684) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315707) (lf 7674611223571009454092) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 1135026965952036954) (lf 10537312389) (lf 10537312389)) (node (lf 8120639541) (lf 7822239238048180518958) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 860285396771553322) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249018081) (lf 8117513229723985657876) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386137229) (lf 7896026197850478526480) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441222253529661472) (lf 1008919572671742004) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040911015) (lf 882810542942093372) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 990899676335603760) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 936856481880997956) (lf 13221568645)) (node (lf 1384615) (lf 7896044218846057807900) (lf 1384615) (lf 1384615)) (node (lf 12396716473473078771728) (lf 107764958093380) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1135043461982863572) (lf 6789167505832317108232) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956871) (lf 1008913530592428078) (lf 9731956871) (lf 9731956871)) (node (lf 32439284441139) (lf 8855220876281263800364) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134423) (lf 1004393986301149204) (lf 14430134423) (lf 14430134423)) (node (lf 141304224522429) (lf 7231970430594467725324) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429905047) (lf 8264843985735028801552) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 123156980039726) (lf 103916399648939) (lf 103916399648939)) (node (lf 9298167940976811344028) (lf 105015977410608) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3490065) (lf 828755793683021866) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 119856431841296) (lf 778267) (lf 778267)) (node (lf 116561454579844) (lf 138550679928886) (lf 116561454579844) (lf 116561454579844)) (node (lf 7181262891) (lf 1099000917242314812) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 120953527566384) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 878304191582781456) (lf 1098992666073202768) (lf 11208417415)) (node (lf 129205167038635) (lf 6715389554328785485864) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 860290892048072712) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907429036952849072136) (lf 1008913531129298998) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339638579221) (lf 113261241024556) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354475983060) (lf 936830092729516052) (lf 136354475983060) (lf 136354475983060)) (node (lf 974943) (lf 9002956940865608237068) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 7600833256674315042832) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 8265123225404600696878) (lf 4094124085) (lf 4094124085)) (node (lf 12987084341976450695200) (lf 12818677808) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3424553) (lf 7674692304856976687146) (lf 3424553) (lf 3424553))) (node (node (lf 1826959) (lf 9298113855443775946768) (lf 1826959) (lf 1826959)) (node (lf 5436383241) (lf 9150512904345811009594) (lf 5436383241) (lf 5436383241)) (node (lf 7584210991) (lf 909835982755938374) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 7231970454783723536440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033517067) (lf 1080971123422527516) (lf 5033517067) (lf 5033517067)) (node (lf 59927477755949) (lf 819747494782468136) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045651) (lf 1004384090159480844) (lf 64327672045651) (lf 64327672045651)) (node (lf 2040053) (lf 7748524298456525225992) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 8855401020266358947884) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224371956933029675210) (lf 860290894061338662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 6936777493816350752788) (lf 1958079) (lf 1958079))) (node (node (lf 85835946946058649289785356) (lf 8855220860888101011472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021037) (lf 12482723892) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990887) (lf 1099000916571226162) (lf 1990887) (lf 1990887)) (node (lf 3506485) (lf 909828284765110320) (lf 3506485) (lf 3506485))) (node (node (lf 352291) (lf 774704901304713244) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 123159530176596) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194321) (lf 990906273606893648) (lf 16175194321) (lf 16175194321)) (node (lf 3473761) (lf 8117459206319666413624) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597587) (lf 3309941) (lf 9002902924058358759484) (lf 1597587)) (node (lf 1035927981531660455) (lf 963856087936040988) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092016033906830) (lf 8855392031758801862734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 6789068426640514777096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95118293082253) (lf 1116999921515298860) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719401) (lf 9298113868637915480104) (lf 3288719401) (lf 3288719401)) (node (lf 16443416773) (lf 936825694683004940) (lf 16443416773) (lf 16443416773)) (node (lf 9298289549712696230074) (lf 882782497342357516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 1117024662070427760) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 9150404811357684154414) (lf 12416639145) (lf 12416639145)) (node (lf 12839492374438441811996) (lf 882810541734133802) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3219847) (lf 6789167522324991524902) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 9150404794865009737744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 1135023662652096564) (lf 614467) (lf 614467)) (node (lf 16712081639) (lf 891816086688284732) (lf 16712081639) (lf 16712081639)) (node (lf 3178821) (lf 945864778902454320) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 3359103) (lf 9003002007648207601732) (lf 1220741)) (node (lf 1515689) (lf 113260167282716) (lf 1515689) (lf 1515689)) (node (lf 132506252353681) (lf 630578720997998600) (lf 132506252353681) (lf 132506252353681)) (node (lf 138555110105300) (lf 828737101985349640) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 13892706443) (lf 107214597963828) (lf 13892706443) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 11543150636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 81370236190740) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 9002857861673805905932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805747849) (lf 6420223621556246741008) (lf 10805747849) (lf 10805747849)) (node (lf 138001394393259) (lf 7896134300734210031662) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 108864469516336) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 990885382684278826) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 138548129792016) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 9150539923744552026166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 909834883244310596) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 7231952437086679138354) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 963877532305375248) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 7895981175048344272936) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410819158163) (lf 1004410478170505224) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259515448) (lf 7748461248061741924360) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 720655664502898824) (lf 13087752250) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412501) (lf 123156845821996) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978123) (lf 81371108990996) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 9002776801278559600660) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 8855211853688846254096) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 9150593962542034059310) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821469) (lf 134155384815664) (lf 17248821469) (lf 17248821469)) (node (lf 3309867) (lf 7674737340853250474026) (lf 3309867) (lf 3309867))) (node (node (lf 270365) (lf 9298122862643030704144) (lf 270365) (lf 270365)) (node (lf 12175328519692063694914) (lf 9150593969139103825978) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 990900776048754758) (lf 16175194319) (lf 16175194319)) (node (lf 3440987) (lf 7748479288848530505784) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13624254603) (lf 107213658423336) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 963862685005807656) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158293) (lf 765688908842614796) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018041) (lf 9002956938666584981512) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 9150666019036560490540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 891817740720455718) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 7231952420594004721684) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663780156267462668) (lf 837748699420852240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198956) (lf 1080966172666970164) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990851) (lf 882806688410271800) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1098979471933243440) (lf 3506487) (lf 3506487))) (node (node (lf 1409192) (lf 9150359765465805717532) (lf 1409192) (lf 1409192)) (node (lf 61028197556295) (lf 119861129461846) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 115455969452114) (lf 7852679251) (lf 7852679251)) (node (lf 3162467) (lf 8117504242315940200504) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155659) (lf 3309933) (lf 990893080339775544) (lf 155659)) (node (lf 56628540203047) (lf 95667980976156) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300559) (lf 123159932829786) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 1098999268176199772) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 954870334661230632) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 113260972589096) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832804051) (lf 1004400582834143244) (lf 14832804051) (lf 14832804051)) (node (lf 8255266875) (lf 7748299120674179547148) (lf 8255266875) (lf 8255266875))) (node (node (lf 46732801187861) (lf 981902379597906006) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 954858784151732270) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 990896932522786854) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969249) (lf 9002857866071852417044) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386186381) (lf 981863889644191760) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 14630469684) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 1004418177973239864) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 945859281344233520) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 9002956967253887303740) (lf 4630585349)) (node (lf 31339370061863) (lf 6863008536317934354460) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192783) (lf 8265105231896812109908) (lf 62128917192783) (lf 62128917192783)) (node (lf 112434676557187077582389300) (lf 747672308155727880) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 774704907278172292) (lf 13087653934) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288702993) (lf 6715398563727063498796) (lf 3288702993) (lf 3288702993)) (node (lf 134704470204565) (lf 105012756578316) (lf 134704470204565) (lf 134704470204565)) (node (lf 68726792364093) (lf 9002812825677532119052) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237127) (lf 702640710196887568) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 8264979110216524578862) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 93465736896554) (lf 121510733455517) (lf 121510733455517)) (node (lf 3211529) (lf 1098969576328527910) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615890572) (lf 7896044212248988041232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1135039055815114804) (lf 1728707) (lf 1728707)) (node (lf 136355549855912) (lf 936852082962071612) (lf 136355549855912) (lf 136355549855912)) (node (lf 3342661) (lf 945870276460675120) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 9002947965552190685254) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 131951865233436) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1080987069898670224) (lf 860280996443275272) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130803) (lf 945830694041813000) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 119859854393396) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 7896026213243641315372) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950551) (lf 1004406080929234964) (lf 16711950551) (lf 16711950551)) (node (lf 1056887) (lf 7674737324360576057356) (lf 1056887) (lf 1056887))) (node (node (lf 1319049) (lf 8855193839290336739344) (lf 1319049) (lf 1319049)) (node (lf 138001260044443) (lf 8265096203806836424750) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 114355585286192) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 7453313361573549899818) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 9150512881256066826256) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 9298276005921082507318) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110016824881924623630630956) (lf 990899676537126980) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227987) (lf 7674692309255023198258) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9731907717) (lf 878296495806578716) (lf 9731907717) (lf 9731907717)) (node (lf 33538393350187) (lf 783718697629237288) (lf 33538393350187) (lf 33538393350187)) (node (lf 8929206034056162730178) (lf 1004423672310235144) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130805) (lf 7305757404690416893960) (lf 16712130805) (lf 16712130805))) (node (node (lf 936836693155217544) (lf 14227767331) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11363716799950966136882) (lf 8265069181109560524844) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733439131) (lf 860280998456541222) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 891794094777827348) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 6862972500923845558288) (lf 14698373275) (lf 14698373275)) (node (lf 8389107765) (lf 12214255668) (lf 8389107765) (lf 8389107765)) (node (lf 9445746397716005126304) (lf 882810542271004722) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162419) (lf 936846584397054000) (lf 3162419) (lf 3162419))) (node (node (lf 1319069) (lf 9150593946049359642640) (lf 1319069) (lf 1319069)) (node (lf 129207314800843) (lf 119860592590926) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 936859779543466058) (lf 16040911023) (lf 16040911023)) (node (lf 3277149) (lf 7674728341350577111096) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 7674728343549600366652) (lf 1204357)) (node (lf 100617059377319) (lf 8264925057125391384604) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 131956428636256) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 6789032397843495747592) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 1116999921246863400) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 123156577386536) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 846753702135431180) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599003) (lf 765688905688498188) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312403) (lf 1135024766928781398) (lf 10537312403) (lf 10537312403)) (node (lf 8120639543) (lf 1135002771930906670) (lf 8120639543) (lf 8120639543)) (node (lf 53332555767837) (lf 1098983323579875366) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050865) (lf 9002902902068126203924) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506840682645) (lf 100065222246416) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441184869865881632) (lf 16912449588) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1892551) (lf 122607895412792) (lf 1892551) (lf 1892551)) (node (lf 3375425) (lf 891820483057057840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9002902928456405270596) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 102265050841116) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6510223377) (lf 9298276022413756923988) (lf 6510223377) (lf 6510223377)) (node (lf 136905641320661) (lf 7305658325498614562824) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301739535) (lf 981891932828155950) (lf 5301739535) (lf 5301739535)) (node (lf 7583703057) (lf 7822203208151649861676) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856248573974) (lf 1099000914021089292) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067049149) (lf 7453313345080875483148) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642899) (lf 7600761199080276983824) (lf 14429642899) (lf 14429642899)) (node (lf 11585104750433446281258) (lf 113261375242286) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053717661) (lf 122607492284464) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293453) (lf 828753598149492774) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 113259361976336) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 123157516910646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 105015977803836) (lf 1925227) (lf 1925227)) (node (lf 3424585) (lf 990907372917112880) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 878297594512916496) (lf 9002947967751213940810) (lf 13355786375)) (node (lf 96218878664843) (lf 9298113862040845713436) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618214931) (lf 1004400582565707784) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 7674647250169005228040) (lf 16577880247) (lf 16577880247))) (node (node (lf 44533509398541) (lf 138551552344116) (lf 44533509398541) (lf 44533509398541)) (node (lf 133053390676114) (lf 102266124582956) (lf 133053390676114) (lf 133053390676114)) (node (lf 1843413) (lf 891794096455729172) (lf 1843413) (lf 1843413)) (node (lf 1007727) (lf 7748569336651822268428) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 6715389541134645952528) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 8855401021365870575662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 122609640030256) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 828755797172748330) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 8265096187314162008080) (lf 1564823) (lf 1564823)) (node (lf 5436399685) (lf 131953878499386) (lf 5436399685) (lf 5436399685)) (node (lf 13429788193594314358828) (lf 1098986074036666436) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3408215) (lf 9002920932959310135346) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 927848736091652124) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 7822203205952626606120) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 1099000913752653832) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130745) (lf 7674728314962298044424) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570453523) (lf 14631329882) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 8855392013067104190508) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 1004400584578973734) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 990873288056373268) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 7895990169053459496976) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 1008906378532012084) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 936846585403932722) (lf 942187) (lf 942187)) (node (lf 3375413) (lf 846777889042399280) (lf 3375413) (lf 3375413))) (node (node (lf 1843361) (lf 9298275985030361579536) (lf 1843361) (lf 1843361)) (node (lf 1053962173398212802) (lf 138552290541646) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722499121) (lf 122609103372362) (lf 62129722499121) (lf 62129722499121)) (node (lf 3375457) (lf 9002893914660080746552) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 7674737350748855124028) (lf 1597575)) (node (lf 127005875314855) (lf 10469408796) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 138554572243056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 9002641686692668473352) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743115) (lf 954870334929666092) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 7896161319033439420456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804037) (lf 891789698409218060) (lf 14832804037) (lf 14832804037)) (node (lf 16846250203) (lf 765688909715030028) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295474325) (lf 1080987068958376032) (lf 14295474325) (lf 14295474325)) (node (lf 66524279119913) (lf 7896026214343152943150) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839366271999406669852) (lf 860288695306485802) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17248952545) (lf 9002956945263654748180) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572181645) (lf 8043600150440423374864) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441222253261226016) (lf 1080977167783411764) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16577781959) (lf 882808887433527356) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 107759387836464) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 9002947964452679057476) (lf 10000375941)) (node (lf 12416524455) (lf 8264979100320919928860) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353743) (lf 115461539487826) (lf 132506252353743) (lf 132506252353743)) (node (lf 138555110105330) (lf 6936741458422261956616) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11745239183) (lf 1080971124630487086) (lf 11745239183) (lf 11745239183)) (node (lf 30240126951443) (lf 9150368781461153497132) (lf 30240126951443) (lf 30240126951443)) (node (lf 16577650887) (lf 860280997248581652) (lf 16577650887) (lf 16577650887)) (node (lf 139104664395965) (lf 7305757406889440149516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237141) (lf 9150287701274697891856) (lf 1237141) (lf 1237141)) (node (lf 103916399648923) (lf 131953073193006) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 122608163455024) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522833) (lf 846770192460939306) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 123154966773776) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 8265069186607118663734) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943819) (lf 891820491177246788) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 1098999263142838320) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 9003002015344788996178) (lf 13355901063)) (node (lf 129204227498123) (lf 6862963506918730334248) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020456222074355730) (lf 1004406080123928584) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 7305739390291907379208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114908697059469) (lf 1080971125167358006) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864371) (lf 116559775957036) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 1004417076045676564) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 9003001976861882023948) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 7822194185559232315408) (lf 10537361555) (lf 10537361555)) (node (lf 4094124077) (lf 9150566940944269787182) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471084095471648) (lf 7248535600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162411) (lf 846770195682263082) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 8043744265628499492880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 180325276237892) (lf 9298113878533520130106) (lf 180325276237892) (lf 180325276237892)) (node (lf 7449731119) (lf 936857580520210502) (lf 7449731119) (lf 7449731119)) (node (lf 3539287) (lf 7305757431078695960632) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597722763) (lf 1116999920441557020) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 11274715176) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995624981) (lf 860278797688422412) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114361) (lf 9002902895471056437256) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 9150548925446248644652) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1004406082137194534) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 7674647256766074994708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127537679366701088780) (lf 9150368766067990708240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 954865381221548084) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 860290895269298232) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 936849882931986480) (lf 3359031) (lf 3359031))) (node (node (lf 417827) (lf 6862963500321660567580) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 131955623329876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952529) (lf 114356457824336) (lf 17248952529) (lf 17248952529)) (node (lf 3490145) (lf 891813888537444408) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 873778601320824964) (lf 3342709) (lf 9002920938456868274236) (lf 873778601320824964)) (node (lf 1035923583082487942) (lf 981870486713958428) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 8265105228598277226574) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 7231790284410349322248) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95118293049477) (lf 1135014320024813612) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719377) (lf 9150593959243499175976) (lf 3288719377) (lf 3288719377)) (node (lf 14295802005) (lf 1004417075508805644) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 891789696731316236) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 1135039060579942512) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297257) (lf 9297978763947629002798) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890978005) (lf 882798991828877354) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227907) (lf 801731996492890150) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 9297978747454954586128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 1008923970718318644) (lf 680003) (lf 680003)) (node (lf 16175128745) (lf 1004411581171810364) (lf 16175128745) (lf 16175128745)) (node (lf 3195205) (lf 108858899480624) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7748542346939895201862) (lf 13221666949)) (node (lf 1384585) (lf 116558702215196) (lf 1384585) (lf 1384585)) (node (lf 131956429430990) (lf 666607518017028104) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023543) (lf 846751500763267080) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 107214866432052) (lf 11745222791) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 954857684640104492) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 122605479002132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 7674728317161321299980) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319061) (lf 756683905725431824) (lf 1319061) (lf 1319061)) (node (lf 138001394393243) (lf 8265069182209072152622) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 111063492804656) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 93465736511530) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 7822347307946563190800) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 9150548930943806783542) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 936856481008582724) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 7674674294856513683506) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2751602697) (lf 981891930814890000) (lf 2751602697) (lf 2751602697)) (node (lf 1053937981860438154) (lf 8264916056523206393896) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 133605361377491) (lf 909801897895477256) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 8117396129536604045320) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7674566190327676371080) (lf 1008913531397734458) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538930286613) (lf 131952938975276) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 122605479493652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 801722100888240148) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 9150359758868735950864) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 9298167915131978907694) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304993) (lf 860288695843356722) (lf 15101304993) (lf 15101304993)) (node (lf 3359023) (lf 9002947950159027896362) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 8265123208911926280208) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 9298167921729048674362) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 1004423676470984774) (lf 16175194287) (lf 16175194287)) (node (lf 3490139) (lf 8117414170323392626744) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476787339) (lf 878301994170105896) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 1008898681950601256) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045637) (lf 105012756086796) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039993) (lf 9003001974662858768392) (lf 2039993) (lf 2039993))) (node (node (lf 14161240211) (lf 1080977173353726030) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 819750793317351470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 909832139229970470) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 7674674278363839266836) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736230924) (lf 9664102416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150198940) (lf 1135009369000722484) (lf 138551150198940) (lf 138551150198940)) (node (lf 133056612319426) (lf 909832140437930040) (lf 133056612319426) (lf 133056612319426)) (node (lf 3522871) (lf 882808885621522480) (lf 3522871) (lf 3522871))) (node (node (lf 11544100996) (lf 9297933718055750565916) (lf 11544100996) (lf 11544100996)) (node (lf 100949364644900102929465358) (lf 123159664394326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 122609640243282) (lf 7852679219) (lf 7852679219)) (node (lf 3309923) (lf 936849884811231288) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p28653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b227ec54909f913e62a484f889ef152427b44fb8a9213ea83ec3a520f9159e2a38566a32f0c848cb50c3870a430a8d6c03b076546ae01f83b4a353014410f51a7894218f28d2c5750c6d1d5641487548fab1fe43ea477b90521dea8d1c1ed01c946860ad819ca33f002c100519d8e7620728cdc0bf0176007a8ccc01103fd465e1c2864b02520c028cac53f0e161552751ceef1f1205b4751507182c641c28c9c359232511ae1d3846aa327143c8b25191870e02dc85a518f83ba0d640a88178a07311f481c518b8e06150c8c3844d0fb21f6c41f88370fde1f3c8c58554a31b05442a19187089a1f643ed883f106e1cfc3e78179231706ac25651898e06143c8ba81df0ff605e43a3c79b0e8d45960f29164a30f0554344844d09bd46160f6814ca3071a441a550eda1da05da2acc53f0ab146062a5854709a945fe2c885aaa2fb176c2ec857ea2f70e1409482fca2f3196c8bbc7f3104f20a441351758a7e077c2878554a2e716442d351719e3240f423d9056a2df1b7437286b888d7184c235516d82b202640ce516b8e1e1aea8b4cf991de211ec7d9446b820211aa8b3c70f21ba16642bf51658a7e1c2c2aa90e50729458e1d285bf0afd0d361c1834ca2c306ec0e2814ca2bf070c0e8814ca2bb45548adc1e7038a06828acc0f708d916662cc85950ded455e126834a857b07dc15e515583ce05328a9c3a701ee11aa8a8c6910699453e524835917a145362d981f504de433286ec70f21b9452e1d3846a831f1bc4377818ea29304a418151478746163c1e450a3a05e40c41fd9036843b164410e475fa1461d7a1a7c383069d45161c18691069d450e0ad81a2a28316fc0438260a27314b42244ebb8df6187c3544ea583d202740714297870e0a5a749d13922753a3e7478e971d2609ac75d4e97a0b6099c74b4e8f9d1e3a6c1378ea49eaf09cc7ab513f852644f62f385e30afd44ee0fa80710495433e8678fe70eaf09c43ab50cf8b6607d403890cf049644e6850872aa26f44dc71e80cd1d3144de06780d11c1d42761ce85b5213a44ca89ac02b225d44ce0fa8075049544c6140912aa25f160c1d747578b0616cc1cc81f500e200ac1258757075d1e963f687a4a25b0104100473b8fda1cea895c039040544a635b9127893218f2892c7a70e7b1e3439e5123808207fa890c5730aea1a72843c59b210d447e0838178a23b10cc38385d522371fd488cc813102217ca88bc5d5054602b41455115816e038a889c6ff07251b0e04e80990d86014400f5111819a26da887ce9d05023dfa867c071219d44362c086a30b99442e3b38738a21343d438686f6a1e707c4879510780ea09223b3c82f0ecd039e56e85c31825038607381bf01c1441601e8200a20702e406f5055a20640d42c29054a20716042c190368f3f040423747278e4e1e7a880c02700463afa87fc01f025a0b1418050fd84fa43ee01c81fea1f301f41f850f7907e1d7a3a0c8370e8143d6346868b0afd43ce05b80e4815316dc2f540a5814a003405450f180fa0fca877c5bb07de1a4c2bf50ed8366034a875c68f0a521afa20cc54d01861062874c07d07e9439e29483790d8143963cb87f78ff21fda871c1e5072d438634481550661437e1c1869921bb176437b50db8a920e0c34d86f6a1b318cc35e41a78c26040416641a5834a06ec0d350cd8ae243342e6472790621c9a86bc5df0bf1435634886f6a1a71c3c35c50d18d421732867c023019a0242866c801105e1ff2865c6a1090618aa864c5b10b91431e2d982710b9143163d088039042200a860c6a30c551d5e86087568e431c8440d862aa187195409a83008f671ecc860c82f0f3942fe2c2802d090a0eba85ec47d01da043285dc7b3105e1caa85cc6670ce21bda85bc5dd0bf142d62ef8296a1671a3c27c50b18b4a42be33590ab8cf61bda2e7c3a52155172e02a82208ad7173c2b585caa15b16c42e650ab8b7e021c1f950a98d320d2a078c0f301e2075a20cc5e908310a561c38294a0c315342f4841c8d8706040c6809903ae03c483046c18d821b6c36150618142007c0c0818d20c1429e2a684188f6f1edc3ab50a58db217cc41e90a3907e20323d4c82f0f651c6e38d87a8876b0e841da50a1905e1d5a3e4c12b03ad1eae39087c88e3b1c743d5509f8f6a20843e3509d87c2426e392875ca133173484bc7b30f6f20bc400475190621d421dac4a707690a461c382908e4b1c943db50958ea220c43ac449f893e1da61d083b48e9f20bc3a743b387420eca3adc76910421d6a849c0f7091a046a848c7f50e67204c399508f825e04cc00f412d826204b400f508d824e049400f508b8d1e057427c5089815a0a7c06a508780b20882842c0f505993d5e13b82691ead420e07a90818c120b3283fc1bd038a068a83ec15902ba0fd283dc15b02b241b20c7c185031e075a83cd07920f63efc16d9000a0f70b841698fd0a0f33f1c7ed82d7204541de0df81c7034541d623f8473200941ce2ba82c3044541c637186db04a60d3a837c8ef089a23b2833c6e30db6056c1a648b7a0ce22dc14f8862a0db03d400f857d059d259e1578966a0d341a4835c42d08462fa2834cc0f085e26e2833c2a1055e213a832c8a7054223ca831c05120c301540eb505f85420abc4bb43b780760eda82ec0370235416e13c827504de3a3a82cc1e50725) (q (ReplayFast.packedGroup 6 0x35294dc04304194a6608b81a0a50b17a494252978b7a098294ac3ff25271ef43fa5291856a4382946c12325194a3e07a82c8a20f46c488386a8a51b150c32282b505ea1dfc36c528b815e02b45a15289a3360a5a943c3a7074a13da942c0c3052d445e12291170ec20cca941c64505e9450620c914122ad480e90187baa50305840eb527f8db61b7c27d927d838e429a93ac6dd0dbe49d23b0c7850ec149ee1278294a4f31e0c3918331023a0acc18044df82a6137a93bc1c709f549ce107829305221bb49395275841e0a5c939c1cd060549c612691578186455a937c7310f4d49b6004875c8e3f0f8c3da871ea4d71bac35f520d83d64832934c69904aa0d3a915c383245501260188049003d499e0e380e4a4cb00d43b452638b7e429a8dfc1e5237d498605980e2a4bf059c1a6525d8af218e292dc7d10fe549663ed87f0a4af0e540bdc17b24ab1d143cb51d78e22475a929c1e70339494638790d6a49f1b9c41d524da3d61f34925c7ef0ab1492609584bea48f09348a2524582ae056400f524382b64512920c6dd0dca1afa91fc5cd247b1cc4404523b821e068291cc63d0c2948de34886bea46b08d48bf5233846a4412918c64d0ded48be08b819ca45b175c1ff522b8d2a0d34914c60d0ded489e01e8202a423056c90852258056024a911c5bd04c5488634c834ea43f1a3c29086be8e6f02b42ea8736a43b093441d81c72289486e0a8835902f548661b686ff0729485e056829f01a5485601e814ca427144437e8556a23b0a8c88e5211849a20ec907c6e7069d483638b8566a40b02dc90280e4a417079438585588f93152c3e4520990361e423d8c7b10fe9481e08a810f003d481611c90b4a4071f44257520185220a5c2f18260a3ff1d043f88552a12342442ac51fd80d607b48f491fb839a05328fcc12d060547de0588400a3eb022c8f451f383de159a8f8c69b09f947be04d8097003d47b627e84fb08b214ea8f5c3bb0c8a048c25751e980d6479e0f680dca3cb04a418051e3806e0282163c695058d478605a80e4858f057c16383509077093414a47478e8e20ea8efc0b901c947760aa86890665476e0aa84e0a3b3164410f51d783d614b42b351d582ba13ea8e9c59b079547460e380dea36f079c08b819e8be346dc2f851cf82ce1a6c27d51cd83ba471a8e5d1c323931e5c3fb8558a38f1c241ca51c58e6a1e5a8e1c70b0729470605b9186a37f1c2c1ca90e50aad46f634784faa377174c1dd8400902f1e6440b51b9806608028dbd18b0ab146d61dd83d8a3670124036518d82a61a0c22684dea3171fdc40a51878bbe0a528abc5e9052945262c785aaa27f0a0487d512f8f561e8a883c81b0fe143fe3cb87f72329012e3a687ee8093012402581d68e9700243a5473781a617c439b8816a1df177420d50dd88f23b9286cc0bb052143462ef8292a19f1e0c19850cb8202184c167509d8016005408d508984e2433a361c0370d853a5e284918c908f0e1487f48458c82462a421c385229121061c3913e907f09cc74b45558e06155241bc581219520d62c090d0906315048c3482f8d1a4372414c075213920861c3915690270e6489747f98b6a441a3f6c3a521dd1f7e38690d8848f07d4123424b83ea092a124c1f504910f961ce83e48f37078484445578a7e155a106c1f30419082e0f9820a841307cc10443e1873a0f8215fc1f7057d0aee0fb82ba875f0e641d743bd87360ef2228c39f08a1115e1cf845688a70e7c22944e18a8213821ffc54507fd1e663cd87988f171e6c3c5477f8f361dfa39bc79b0e6d06e63fc81b88e8b1fe43a247bf8ff21efa3c6c7f90fbd1cd63fc87348e631e34398476d8f1a1db2004c7ed00111fa63f687e88e5f1fb43974811902620423dec8130f791ec640987b08ee720a43b947d190521f423d7c8290f5d206e41b88348fb720dc3ed4785906e1e123b8c8370ee11d3641f874c8e4720fc39147d9907e1f623e6c83f0f991ee641f87b88f0720fc3c14777907e1dda405c80b10351f9e40587e68fcb20843f247b590421ed23b2c8210ec91cb6410872c8f8320c43e0476390621d8a2b8c82f0ae11c6641787188f8720bc3e146d9908e1b6241ec8410db11ffe42286d88ffb210c36c474d907a1b622b8c7fd0ae11d2e3ff857083731d340dc47498e9606e2391c7490371002639180088e3f1c7c00447198e320022251c03f09461da226fc54109bd12ae2a184aa895b150c25644af8a8612ba200c54508010f7e1ce83de87c70e741f143dd873a0f7222ac39f08a946c629f85548aa314fc2a845538a7e154a8cac1e52329460e1c19182a167152485943b787420eda8a8c38322a145661d39158a1c71c2c87151338b6a44ca87cc3a521f11e7e309879ea1d30e9487450bf873242fa878c3a521e142d61c390b4a1530e0c854508b8a52422a8d7c03f093d0a4e1c3829285330e1c14c441d8a9a107227ac54909e90ec61d083b087ef0e941fb43f1874a0fc21f7c3a507dd105e2a68416882b153420a441b8a9a106a17fc38505fd0c0e1c28302860b0e141824467874e119a1a8c38306a10d2e1c1834a86930e0c1a4446f874e11ba234c3a708d10f2e1d183ca897f152c25f42fd870a0bf2180c38506010f361d183cc87930e8c1e443c587460f121e3c3a3078d0fce1d283f287eb0e941fa446d874e) (ReplayFast.packedGroup 6 0x4b72653cca71c124bc46c5531d84fa1daa978d1311b5e0e246aa4e09847a4b5a1dac3b50b0a16046e543b587060e149788583076a382298dc5b30b914c6600980a2a62f003c00c80a0a62b0ebc86285c8a62717e42d6531187060e141da530f80860182860c47d0bfa4302978c2b325e14c361c18385251d4c2e23c8628a61316cc41a530789b20f8a61dcc3b004e008c6494c3b98b200ac61d4807900e1cbc97753058eba1cbc25353038c0e452a980c49d0ed14bfe2fc85a4804300841c28387046a087297ec57904c54bee33a85a4a5f301c40398d1d25d636ea3d2c7a5075d4bde1c28387043a08dc11c8ce6954b253414f8aa4a42b485410152f58016080a979c60701ee12548a552f187060e146e783b51acd4bbe0388090a5db03642ad8448a5d70e0c1c392e78b7e021c13152dd8e76043296cc5b507c1343e4b482a11371342e2b983f29a0f1f542574d0580820eca0dcc545016206e2681c385070e33fe2cd8059044533f600980a099f312c467ac04f079533c603a85b507c533ae006826299630e0c1c28c438202184c1684a2d887603923b5c383070e4b9a24fc30f048d0c462ff80eb0ed60c44123c10b233a18a2010c24700424b6411f8c43004e009467c849f1961091e1238a2c99d30a7c5864a2da5b208fc5168ce7839e07040a64a2d847a4b621dac6090595091e6858a2d048e343c1c28383251e33ac37586e3076a33d435d82db0d46289463bc35916fd0ed61238d0f0b0228b41c1837f06f61a7c13283b50502339c6748c770b6601c42e68801100e42843978249053e0242516c03d0406342c1c28383251e33ac12383b519ce09940b48d0f0b6628b4898819918ee341c0388835247a024a516cd0f0dd60e0c3718cf50d760b6c351832916fd0ed696c827b19d233d41c4823d19e1091e1c28383251e33ac01e8387040609941da8247145a05a49768cfd19ce09f463b809300de01cc9754cfd99ea05a468582650dd60e0c3718329094e31dc0cb8d070d7e1a9c5e944a780e2024a123cd0b076a00f4101826508e2129c67c858310261e743d090a10ece200c123913104f631dc67380710b664b72516c6751a160e0c01e811b00320e1c31c857904c6339c2d985750c7a1a7c07b8d05002a080c13291ab19f2160c2e6880702861e9462183af07aa0f442398d0319fa341c2d291470d6e0a0c21d80a0876b342c1da873110121cac3b390a1048f33d401e820304ca0e141c1928f19d628b463b827d19d2339c19485b3048e092c003806f25e24bbc68386a719fd4bbe1c28383251e33ac252863b0bf64bba978c69f19ff0a842b54a2d99ea00f41018265070a0e0c9478ceb145a341c9788ce719fe129497992f499ff0e0c1c385af0b62098c0438cfea5eb33a496c863d06460e2467852f38d3e17348d5858319f14bc619485b322754bbe96c8383070e18f431d83230af233c413182d319ce0ca415f4a2d81161bac1c186e3038207241c284ff02e61a9c0d186bf145a28ec15a8a24876b1cc4404803d040609941c1827b1a16339c2d992ef06fe1a7c1da85cca5df00f41018d0b0e621e9c1bc86750c7a11c4253881319f10ed62c183b519f14bb61c1838702d2065463b809300de01c40398ce725d733fc2df8262a5d3065c82e52e780f6096a972c4b122a54b8e25892e18b1e0f2a96ec3830b9a024c96dc69f02d20dfa96cd2dd070a0e1c96c92d719d644b467c92dd1a1e441465892e1005a121496d85ff0ed70af43b5873b02154b6e96b82dd19d54b6696d8a7525b22bfa01ac03507654b861c1838501d203ac1648ceaa5bf181c8ac52dda5ba19fc88281cf03820804019814ca5bb4b741c28b8d064a0c3c67852dda5ae33ac96d8d0f05ba0b5c658814519e14b6e96b8ceb070a441465882d519e219e419252d9853a33a296bc383070a0b2496ac00f040143be21d90eea2270d9c88952d38d0a1d32968c35b0246191415a830905ea444c3bb878ea59f15d41e4846388c612fa914c61124514b3632182b506160bca965c3150c3e4002964c55b088149ee00f919b24f54b1e38b81f1087a159a962c295052e0944109857ea45b190432d47bd816248b2364c0af0fa61f343de87ef08021b2495c52c382ce1a6c27c51078dfa441a960c0b3016a007a033c06700c6007a8e2d1c5072d4afe0a88685066145161ba9144a57b194c18252bb8e164ae60f1842f0ab11e1e3bd8786a56f1e1441e52b58a06302a073c0e7181d4ace09a84bea563190432f52af82ae067207dc0ff01f6075a956c00b0026029a955c38302b6075a954c15b069d4a0e36d85f8a4c7097c2f09262a40b17a4061841a97ab2f5495450f782464a0a5eec357048a47725eac41f0e1e42dc95681e90e1e107c90292ab23ae17e42cf86e70bb243dc5ea837702b6454492186bb0c12097c00d857e97ab2f742108bd4a4870ddc92150f7883e475c95681e90e1e481495792ab256217e42e8835721ed4abe5ae8421168543de95790f6a5632bec2108aeaa1ef0a6c122828b21ee1e3c60891c383ca470a957c0b117d94ab620f91d72559476e34491daa557107c8eb92ab255b304421789baa557027411f80e0a553107c8eb8c11085a3052953c15b22a14a96184899ca547182431c52a18a5a07ac8a1524782b6491a94fc0bf04320a5a94ec1110232007a848c1e32122))) (q (q (ReplayFast.packedGroup 6 0x39840658eb2888b17a42225413855e257a025c6890095252e15082af12954db69b68558a823083c972540f880a173aa06c2af12a55026a048558a817190c33154098fe6190c9ac5407809e451aa02c2af055a24ea8bbd1770ab1500e0ad834ca8032b7c1568a58a7ff209c40753fd8cfe16b29fdc61f18294fe64ae93f7853e2ad29fac61f062a3f8a03dc07b01454fce0dd81c701b92b3e571835f159d4fc61b38abca7df036401780a2a7db013c1e453eb80564d0a9f4c1e901b9408675c827720414f9e041825ea75710c49d5431185c60c42962d13d25894a0e37392828e6f0a8c39b48478afa211a312c5810c494c3e115930e8aab1bec2aa473b8b021cea364c4250d914ee607e93b8a767077c9d950d5870643529ebc02b075d42b62c190aca4230dcc908521783c2485a8ddc42323754636284918c849309c412453bd84724f5a9a0c13127794b96094934088c7193423152bf86c24afa96fc48d25c9491e1ba9246a433077490c521383be484a89ac39922691fe60fa87f8a0b31c2c82c4495892a4b7a877c0b921dd422e2a4908aa7cb0df41c0815b06a14f8e008917ca7c32a1c2148a8e849301c42d98248a7bf138c1fa53dda402096a9edc03d0332046a9ecc0f102354f5e33a917ea7ab162c2c686f6a7a7190c17a53d18032003c06d819101414f3e0ae84f8a79b1bb4373861522f94f2e2bb85a4a793015c1e353c7838a06f40cf52cf802a04bc96753c58b260f229e1c05303ad4f069e089b7084a2fa29e0c42f084226ba9dfd3bf085e10b44dc53bf936e10c460753bd842a0c0a5dbc425176d4eee11f91b8a773072c0e493b7a4520b3a9dac54d0172075a9d9c50523614ec63f287c6a75f0d541ac8a20a75b16fc043852907e94eae2e99118a75308f487d53a78bc215fa9d2c567037606fc27d86e7214d4e8e04284eb07e94e8603d8260a73f1b7c37386b8a5031524940539d83be05e290dc1dd24354e6e15482af12b54e6638192b0a72f152c2a4850517f94e562a58a40a727152c2a4860708dd4e463048636a6df151c2a6936ea67b09ec14a4233846601b2983c4d9267a4c1a9c7c24d22894e3623883b0a71703d408d47498e9212ba9c4c49d07614e1e0cb853284cf07d413382870ff14e1603d825ea66f11cc99b4dff893614ca6f7cdef09b237fa312c6a10c494e0e0b4811aa70309949134cd7887e335a937d26f01254d760cc85470a9212949ae537f89224d2a87fc1e50e1643fc1cb537d84ee32fa9bdca490a0a3042848c429015e42429bcc5470a9214242878c06a6ef03d41675375847646e29b9c0330405129e253926f10254dc632d88270ff94dbe06c8440a6db45dc33147498fa21d229b5c7b3102500062d887c70f561ed43d183e30002204a9b4c67923011c8639087a2a6cf2e2450b8505170d4d8624c9360a6cb125c1d8530984e24c229b1c57908dd4d862a385490a614d7e2a4854d010e16fc1fb535d8d6e14d29adc609059d4d4e01480ed073e11ec9a99134a6b3209c331442b855e10aa9abc54b0a921e7a8ced19d0c554d562a5854917fa140c6025353a24a04229a8c3790d7d10ae38485d303c210ac9a7d119072d4ade34492b725214d360d58558a23344643ca520983ca1c2c341850306ce444c90486a8a697152c2a4934981ee11a23cfc3a70f3d4d1e02783c6a68b1a6c0b3834ea68716c498ac5832629474e02c91d28aab14fc286861d0aaa45dc32f50d58e1e43529a0c31d0605442e07585ff05ba042c88582bea3a306ec8e8420b808e082a983c073260d4cfe3c28330a67b15bc22a533b866a098299cc68f09e94cde26c8bf2a66b16fc1fa53338ab610fa998c0cb265f01cc0484149829204ec0eb532d8a62057429d532b82ba13f2860c0cb012142f6350851487c301cc2d883e08e770b94860816d103a1cec85e513b8b6609c489d42f785ee0882994c2f705994ace32a92b2a64f004c1f9509980e616c484c83e0a5430ddc950476584a6058c1a4475384160ac43b28752a64b00dc08d8019014d4c8e2719158a6430bbc644531f98e2197a978c01901454b7633c9128a5af181c92bc6750c7138260ee92569b530bbc6c54d258ed63472003c007057d33062d985cc996f19e431c4ca78cf218f263dc7050cbe0e5c638c79910591e9e16e8585005a31c43d383ae98e303ac39e810a919b15e431a462780b6007a2b8c56d05790ed698892d7076a32ac8988db31ab20e2411e8d90876b0e0c1c282c9059615e41c3801904c617ec0748ca726224c341da8021198231c42b89131192631ec63f82870c4d15c69869311194e0e141c182cb0af20e1c164801904c6330463885fb01d20ed465886eb0dc61aec2b88d1d1a4a382468d457185c600842d985710d46365431382871a69189e242802d05c60e141c3849f893e2bfa2b8c02103e60e141c38b0f16e62334103830f0ae220643134c7180421bac371838718e232dc89886bb198a32ec17092dc99834b5c9868da9047a33026d4c383070a0b241658579070e006413180e925ae329c98883b51962008437586e31b52324c68e91310d76365498f8d38a5bb1a8c1438b0e9b53008437586e3070e4bc489886bb25ba352c6d48d25263f0a1c17286a3161d4bc611e8c88a5bb1bac37186bb1c1208f46bb4e09890a00b41c182e50d4643045bf881d06b2) (ReplayFast.packedGroup 6 0x178c3a38abb087a2274578c06b22560382569c64327352ab63828d0690cf520c4a945e383661d1c55d88670bba2a9431084c90bc60c5455645e3957622743a381b30bba219c552862109922b4c18a86ed23ca4d0497281ef03662a9436f8af10ace255c8398609299a14b42f18eba95e31bb48f2934125ca06cc552855b12ae41cc304939f29992b4e183831d155b1c1457686430cbe20ac3ea8ad3155a0a7c9cd8ab095a725549cd895893fb07741b28392913b2aec2ed85aa8e8f2aeca2f8afb15e206cc2ec85db296e2acca47948113fa529c44e8b8d28c650cc557874717aa490ca0f835515a552063768b8d0e160794287917506ca1fc4a0c8741060e50cca5c91e505862b4aa2fcadd28be2af2a31c06b03ce1bd437986ed02520c74180915526820b1408a907b2889517e18a93e715762b5c310870303ca2abca2f94c90ab21fcc413865f0c862b12576caa7053e253a3a3c2250bba17640d986e715da1d1ca549034a8bf2aec2ed85d90dda04a418e830128c653140f285dd0dce1b7c4ab860928f2517ca0b54638c7a531c16194cca7cf06cca454ebb86f63f8a55dd42f15bd2abe286949093ef0c54a3149618aea15e42f549578bb617640d994b522fa0a7c4484867955e0a7c4ab4747a90225820bcc1790e8e3aea2f1c5e313ee27d41ac8aba8bc70d4c2ed85d90dce4f9c2f1917d06ca219a4fbc36506aa27daa67d0590c824b4c3c754cd86fa2b3c7f153e785860d2c9f3834ca997073407254c98bba5222a63c89f0afd52562899494a3631bec8d854c5a256530e91391fca98304ac26a542f836650ba8d8c1df236152fe1ad941ea97305441ae911ea93f18c435c51b186e2144430f949f23615196969868506c2513641986a8a88b4b040eb543d8b161692a1cc2a1155d4e9e2f293a6a83b107ca0941b38bbe06cc56f541383ca1c2c18785590cca1fcaa00c6fb0c3a197a56ac425240506ce56a84d30365116e22d93ce95ab2b84a0081b30e0217a43768ad5282213245628ad91a0f190c6839472a737048ca114665904e199430b92b08bc7224c2bf41b3a80206cc2f1939a92a3084402d45e7861251322f1c06b0bd2177ca2841b3836602dca0085df05ff17a4a1c41b38bce178ca5f85e90bbe111c142946528021bb415781e528d61fcc3f787d10f061ee4a0981b3099652e20d9d445041e0c7ca6082ff24e60f144ac82b30c120b0c12183bb2376411c4a8941d1fe206cc170832ca8270a14a3281e528d61fcc413870728021bb4a099473282250f2a60c20f063e04d2a1cc1ed00d650e2a5fc2af296952f6159834ca9770e9c309857ea97325544a791eb12b152de44e857e913322642bf54018bbe5002332c64502461b9c37687d10ef61992363c425015e480a332c4ad21ee112c15986148cc319943638660a96b21342bf54b385360a9c4b454b1887a2b72559c95f053e2ada4adcab312b552be0ae819ea95b187435454ab81ea126c9ed54a986a60d9c567836514ca27fc95494a7a70a097c03f91e8a94b03140eb54a386ce507a3b7c2b50c860b9ca52876f0362528aa52c2e70ede1dc43c1882506621b1432e4d0790560eec0918d06a9471ddc9e954a18c42187c54e549f8fe61fc4413881b0cbe1b3475d5479a8f2254a8ffc1510842077c28791fea93b18845c7549b88422fbaa4cc4fd038a12faa4bc0b12407048c90154958d521d1c0bc54938c462e32901c3bb0c8a480aa45d48b14b152461b39418a91f298c14e8ab6a913522456e548d86ce40d2a45c29d155552262108ad4a90f0d4ca0f54858a524752a41c29f15552ab614f8aaca9030a7c55c4ab3853e2acaa3fc5dd088151f659a947b88522cbaa3cc42915a90bc63bb82f0865f006400a80c485e31e0c1788287065d4e7627e84870a7547fe8ff939ca7c3153c9f05477824612b2901d203080151d6288836d283151ce187940aa8cb519455985e908462b9aa28c0b728a151c627d84f502c2452aa37c363283d51b61dd8641095d51ae3838558a8d3148427d54678c42197aa26c365283d50fe0db8400a84350fc4a593f882ff05fca269421053a2ad281ac421283d39e681a8e78a8cb109ca1785e915a9518e1b29418a8c30c3c562545f86a61aeaa2ec5890779516e0b3815f08d904d609a8302a8b318743325445855e2552822c3770d7d40d681a83d12089082e2c4820a9ebb3f9c7adce5b07a23fc271ccf5b1eba0f4471c543d855e253a530c0fd288905fea26942114c105f60be81a902fd46260839188a80b50f4a028a6105562572a2bd44b00b217a49e2545589fa14d2a29c19b070150fe154943ea8a307b4a1c4497892e1da2a1ec2a928795136154944ca89f059c1a8544d854a0a6c538544b80b2087aa24c7710ef115563218554a88f015c25c83caa88b0cdc167544385362d6aa20c29b161950fe153829b12e950f615382a5128d4a36342928ca87707a4a1cc43f01c950de37d861f0cbd50d6269843ea8670c541848acca8631efc415542f85422aaa3d8d42f14b50cee3d8855884c30cec130542f87762972a16c70326d950ae1c99359a6b21e4aa14c7990725509e37a86f3059a0b2c19b80f903ad50960f2936ca8470eec257542185420ab4528541f83ca505aa0ec2af1299506e0e680dca83346548729058a82f1c2c8e4905883f700cc03581faa82b)) (q (ReplayFast.packedGroup 6 0x159a58dc29f16354d3615089649317262c4b1521b8782016a674c2af19d1262e150898aa40725ec4c2898d12fa190c2a192d2a36346c44cf505f853e2cda4f6c979054227b25adc1dd243527965ad89e4969f0a7c5a74b5b855e2d6a5a7c2af169d279690189e496c30a7c5ae4b5b853e2d6a4f5c9eb20be0a7c5b049eba0be27aa933c663281619044ca5255938a0eec4ec524b93120d9449a521b86ca2db2901c2a112e52dee376884706022dec8be4cfd801633f2900c6e70dbe527a0bbc06b02ed477e478842111c941e637386ed293141ce39780908ea7011c3a9506d8dce1b7c1bc86bf0d7614bc31c4f578dce1b7c29693509df71b9c36f86bb0d7e14ac31c4bd98e120e4a55dc08315750cee19d83d897831c141c94bbf94960d6c5174b7d8c721ae25bdc01d059d2bf657e863896f302e420b42eb83ba2db432082ea96db1c14a154b4187261e4c41394730cc22c5430e8b1e95cb02d402d4abb8b72098a51dc1e9013a037251bc593078928d60de941a9463004c0058215025a016a513cfe31df60b747dd4a1380b24f12318c6e70dbe18c435d41ad8c8606b2423d341108d22f61aa836506ce28ea412c1bd29950dc69d78bdf146e0dc45bd477185060d34131417d81ea05f20bbc17728791d0e07a905c8c4f057c31342eb82f6054c0a88bd882fb2df49604179a832416427f8793273e209c55d41778366284c04b85dd10e2176c04d809d011607b437386ed04fa0a042fa80e50156071c0e680b50fae08f411a834f029a2b94972906d020a424c27e817909aa4174963801d09fe4f3430b817714922e341b2817d0e861cfc3b987d905d60c245d48bbd177e20c45e041778e0a1dc450b81770e86209c32d94730c822db20bbc1dd243605dc0a98b788ee31c1418a86611056209441687d50ee21e6417589fd06aa289c5188ad3146905e608285dd0ba2133c5a084a1253a05e445e8b39121a2364480889d123122f67ab949b03ca3aec45e4179a0f205e45c64f579236232475dc36727e905d692a817482f707741b2817b13f9289e1b28355144d2df62be82cc960328041b68b0e95eb0d645804a0586ca0d545024a239472288c1ac8b7c94730d941aa8a3894272beca1e487386ca0d9c50948718b6e0fca437c0b9087d05e60bc886f123621cc1b888c890df1c0c438886f0f7719043dd486f90de240c57a947497ab14dc2544b418dce1b7c8b58afd89321afa57dc5f501c12be60f2817e82f32be448d8873122223240ee817895f31c0c4388641283e1eec57ac31511851eee1dd84010f761ee43e887ef269a508a438c871121e231428889f695cb1bb45724af18dea1bcc55bc07900ee075a552d3e1128525ae005800d01891f5e02983c88f9b19041dd943f095d06ce0d981fc8e8f16e412f42ff856a43da0d9c1b3014e0aa417f82a713710bfe3e681b305fe531418380a705360aa403581ed0e8e17445b08b1b15e251043828643083e10e41b18b4109922d3c0d6d203273606b4a1487d68f9b02dc89591e885ff06cc17f80a7055201ac0f681b328861d1c05382a9053606cc5b08b1b061e01ac0f68b0d06c651bc81a841f23be2d0217fc0b705fd06ce05386ed0bba177c2ed85d903662a9455b84c9078a1f3418e812906020a9c14d8af912d625bc2bf83bb0c12258c18a8afb1ff11f3626485df0bba0a9c14d8af50e0a25944b5896f0c864e6c3e6882325622bee2ef84cf12da18844b14af78c825192552c1b3087a2bc20d9c5df0bba029c0d98ab705362bdc153896312d60d8c18a9034836707b403587470bbe177405381b3171a2bec5a18b5d163a0d8c18490348367177c2ec94a70bba029c2e886ed15e2107ca628307040644ac00593e323d24f1405581cd15f61c1441f941f167e2c645858afd0a8a190c25f81b308be2a945934afd967e2c649018b4c95f70a6c0534af9854e213a57bc2a712e52bd6153830f12c92bce167830495d719943fe4ae983ba041c0bc4ae78376499a0d9c5d90bb6177437386ed038e073405a81b306a12b9625f83a70bba1bd437986ed22fa423c9679444959f126424393cc959b187c30e8a1a95970d8c5c64ac9914a45f2563c86922f92aee30b8660956f0a6c1538976955b4ac43218994809714fc02593b282f31a0c285815302f122f6381853f117a230c55688be956b190c5b34ab18a062e1a556c64308424b4c9254aa5a56e2d524aec013017e48024adc4231701255e7ab8e8e88b7149c22d45e398e24162053c0a71576168c9f341b3a78a52ec25f417f88420eec55885588233162c2d440a7a85e06cc2e885e3014e2adc57e85dd15d6131457b8ab3291e046456684cf113a2bea08cc06b03da1d1a053c5e3099e178c0bf84c503fa17744ab81ed00d617d407091a3039a02cc053811915922b9c5568af2823313142ee870303ca0464320946129124db208cc1e50e062b9456384210c860c3c9b640a7863a053408c8117014d255e0bf85dd0bc6131437681fd03661b9c36f895b28f2257418e92e5268247945528957062a41cc304941f06a61aec5674ab1a52647da4aec1b312ba255ca098aec92bb256414f8ab082ff178ca1781b3156a2be40bf93f712ba07b4035874715962ba42628af495d3226c2e8889d15d217942f080b90afe50748d1489d81621084901474782520c7490a45e395c2) (ReplayFast.packedGroup 6 0xd3402981172546495480e41b986ce444c3c987970ee606e458d82e688b717440bb94330bba484c4f292a50bb617640bc86e70efa521c22d477d82ee50cc2ee93c088b70794382877d10ba27744ca857f0c3e444c2aa92090f2e272c4eb87f708b6523c2ab477d83ca2ab475d93f703ce056c917476fa86617742ed85d9025604a43be876f16a224a418a81792866271c3b74aad8e0645dc9cc4929a90624a42bf49db853e2c7ca098b52938f08f44e34929a8be20f614f8b09160a2bfc21494128edf1df4094812b286605dc2e892a51252276c41e83530edd1b6634286d88edf17740bb93af284a079430f89990ede26a241ec1bd038a05e441e8137033920f60bb812b02521df449492a5286617749e085d113b6177455689c5126a27a44cc883d1351276e4c6897d06b626244c6898512fa14fc38194ce92532d844f78b8d1356276c4ce81e525a11df609481cd037a0714a1985dd036605e40bb86e70ba22d041b9877d03f209ec1a894270afa527c1ed89291f7e50cc0bc877d0276271e11f85f5168524a65b08b4f138d1df60d986e702f22d041b98353025207340de81c5286617740bb92a503f209ec1a894270afa527c1ed921325164f042ee86e70efa24a48d88998a51726244c69475124d484e0bb89ba968307e4a5449c796c22d044f789c725164a5490954a9825204940e28283069a094ca24c2cd0afa42323bec1c506a20acc08e93d328921df430f87bf12f21ef44e454a7884a2f8aa19d433055e417aa24c30b023a07141a882b327a65124173549f838a0734044908ca67f16dc20283ee95774cfc9e9477f8dea1bcc2dc8263157601fc0eb46d98c860c2c15a86d90efe1e2ca4dd3d3293306c419846318dce1b7c35d86f50de618c4304834d0376071c0af93d9003e01948b04b63855e2d8aa48c5250d7141b637386df06ea1aec953860920d9523e288892ca20f18742869106a4071c14901548b8bb61764373837522d6497c2bf52018a4a480257ac29f15ea507a92fc6df0dce1afc318860924be14caa44c29f15fd520e14f88a0907b151441e4c7198e219828fbc3bb23ee4ac295fcc71286d3ac63218928968744dc57cceb10196396a4e3c9c7053e2d0a4f7caf913dd20f634286fb0c860ad441e8785257d50c62e886ed097e0ee432f91f7a86247daa40c42917dd0836023820ca8fb0a7c5af4b1f853e2c7a99fd33f0ef12c6e159814f0699266e58d899a968b1b1c5a2861f22261e4c4138b16a8f325cc4e2925523ed2d4614f81e1171a2be458e8b2b25a22d42495c36506aa24aaa31c705133e27240d689dca3ab148c8ea4b17853e1c149588b170cbd5186430829f1169517e14f8b0aa8bb02bc0568b3ea88b0a7c58c4b6196c2279aa21c0390141510630f86fb03c20c54889943f98e24ac2a19c177137205dc150896896930abc5a4542f904650da5b1c29f16c52d2614f8b48a8572744150896ca83b0c544fe4b2f88520a7c59753e183ca1562901c1e523920794a0b93e1131a0d6c4be4aad8e061b9c2e881e50ab21fcc413920322d6185c556865ea4071c0c0f285590ff61e643f793e12405502e0f28ebaa8130d9ca0b53e1a82e444c1aa89ac9d7724e4a0b4b1b855e2c6a731c29f283e0d545954b65a7c221925a7c42917d92d0614f8a1095f30a7c5b24ad3820211b2506c5210d71282673183d11fdd05e63768179140708d497247bb88421c0c3dd49e5971a26244b18981130a1c0c57c42eba06e411c1e88e7a82f3174475d8179287a17742648ad51f7e05e436f81ef287a17d426785670bba174475d84c915aa022c0d984ff0dce1b7c2e881e1053e1c1436389e51eae148417586bb0c2e1984415882d0faa1e644fe8a03141a2b4c50442eb8e0a0d4c1ba941b05d6280a4f2c29f168a0d9c5a046c7960a2c243638afe82f33aec11e817713ca17d40bc8b4f1f7f0a7c5ddc315061e2bfa5a7cb8d16030a7c4f5c309163905e62ee899703661b9c36f81e1053e1c144f58b0102f20d4c1b286bb0d7e50ac0cb906d28fa182477f82d91f7d2c060f0829f0e0a27aca19942f06ce507ca0d8b1893d72c2c57f8b05085250224f2c9eb19d20c544f589e50e064ae43f9882716021984a0586410c422d3c2628b1505462eea75dc23d02ee06cc36f92a527ea07bca1e85f50bba13242b389bb0e0a499c415882d0faa1e649f189fd1a0e3d5c0cd9429224e3aea9fac177254a4fd4a0e52a5a54a0c54187897aa54b4a945c653f58bba26ec9e089b7131e190c9fa541d93d6262c18a89eb1336190ca0e5433853e51f25a2cb1f168a1b1c5a9542b940650ac507542f963e2d7ca15c643061e2c02683c705125e24a46838932a8531c144cf89c91a0e2772a12c9e9133e27242108643061e4fd23a4c6450776048c3a4541d93d61c144f281e5277e4db2a0dc643061e2db29a6c04728b9266e9a6899aa7ef187c31089d49603078c5804997853e2ce23fec70524ce208c41387771366150c32090f70ffa267c3418996a7eb1c14a124b018e0610bc9b6487390e62c020bccb6d02f2190c58c53e78e0a4ebc93381dd105624cc49789290faa2b4a9f1c98513022b4c4bd493992720d9c1b68926927324e41b2898c96830784382829f16814f8614f88b8962f190c58b4ad5853e4a2c58e8b4315aa2d429d7c705178231c493353518376)))) (q (q (q (ReplayFast.packedGroup 6 0x3c8a3bec61315a51dd62d9827100e248fc048476f87a23e6a3a9cf711ee60f4471e47239f2e3e7c1e88e488e3f3cdc1388f8a84db09b482d8f3e8db31e0c5ee46c78e1244648e646878a0a2fca332c1dd283518c6a60814c8c4f1bd437985f181f611a22aac64116d9116e78a84791e150cde384839685ff437477642f1a392438a174cf531c6e0f547aa41b98e0e17c20d6c1e502f31c2c8e54177902e471a090c24d02b60dcc1a7411f81ee1852055c5890ea5023630f8621053e2d2a025c6ed140606cca1980ab009613240bb808d023e17742e8829f03c23efc09086c71eae133c5028bc10f261f443bd882702f22ccc320829f162e18849cd8b1482f32cf458982ff1641047e95285dd0366047c7ab897f12564f9a08fc7050bba174408f854502f206b44ee89a70db226520d6c5d10bba1c1408f85450c8250a4933882325a626820bdc7bf0f9905e62e885dd0e0a047c2a2898d12f625f442889850d0a190c575917c823f26044e489a313824a344c840ab809607bca1985dd02f205dc0d986f50de61bb4055831d025247949a08555003603140eb8341066e0a0a055c11f2866012c26485dd011a02ac090c5d1053e07847df8b448157023408f804b286605e40bb81b3254a02aa08fd433009613242ed85dd078a06cc0bc86e71eae0dd48b582831df62d040fc82530afa18243189151046208ec0e38626815713240f785dd0dce1b7c2e887050156107c2b39267105620b43ea879927c627f4683837302b6148ca5e87fc815713240f785dd0dea1b9c37985d1023e04840bd84cf06e6056c9fb8b41033a0d340eb8105056602ac17487750f7e10041dd89b282f717442ee811f1272518c30f870502f606b44ca89330c86275a0d6c70523ed05ee3828965035a25ba090c705139227044c8861f0a86190409192b11056208c41687d50e9a1e64256868313fa112c4e1892f0a464b0a08fc98112f6258ca4b8984811b50cc02584c90bba174456a9212809750cc2ee81b302f21b7c37386ed0372199418e92e5025247943bf81f90ede432c178804b0efa2dec037801926b645ac35c835309fe116ca2f945d0ba21bb414f81e10e0a0c5459388b111662cfc5078b4d13fa15140a887970f1e49e4391817b0f7e1a1c344811f0242033c046871f07fd116e09485dd053e51ec0f18b03062a116ca0b477d932e012e0d9817903721994094877f0ede50cc18e86ed23ca0acc97286df02ee1bd437386f32426012ca308989135224d492591670e0a0c540ee860907261ae43cb878f09fe1d143c194b921c2273c90089de8097484ca1985dd0cca04a43bf81b302f205dc025877d062a24a2025c177036605e40dc866502521dfc3b781e524261c0ca1985dd0dda4b9418e91e521960bc40fc86e70ba226044be8963124e26143208b7b0096261c9e081650ab213f43f783db0f721ef23bfc665063a1bb48f281b9286606cc37386df06ea0b0c57e916a8edf079c1bc877e8ccb4fd4332944528be1dbca1985dd037225dc0bb946122fa0c2c32185d1053e07843828b27167e0d542a28393256e1e4c5aa88272402519c5a34665836605e4a19876f27ea25dc0f185dd053e3efc41e947b0cca04aca0f845b86a6116c50246658e06505c2ac83550fe62c945888665159120f67df829f03c61774a418b0522fa10a441e812b15ea505c500835308b51dfe3bf828292ef4fd43b794330bba05dc5b08b4f12ee2e324ccc37921d525de5808e628efb0d4c495845b88b60a0a3b7d43302f21dbc3be897728be511418589c692ef50cc3b781b3037241b43be870303c61b7c37383750d7e13fc8b585dd053e3efc59785570ff61e644bb89fd24be2b1a4bbd48329151df60dc81b3286641b40bb8b6529151dbe0dc9433036641b40bb876f28c2522a3b7c76f02ee1b7c0d981b928660dd483681e524261c0c95286e70d7e13fc8b586170efa155c3f9882713ee3ac432f476f82ee06e4a1981b320da2144a4541b98dda280c0dc4555858645f20dcc1b90ede1554a3e945f288a190c18581e112e74afc88945558ede06e4a1989730bba0a7c7df947b1676528c0f18aff0aaa13145834973837250cc2ee8b2f03721dbc7df829f286625cc0f189770c3e2ab459949778bba520c41e917c92e71774a40829f13b622ec8be476f971a06e4a1985dd02ee27bc5b08b4f1602528a0dcc6ed140606e222dc1e70efd0bc63768a13097d06e60bb81b905e250cc2ee85d10e0a116c4e289e9133226244d485450db30d9c36c445b82ee06e417892a5286617749e0920285e34a945b089ef12ee2e341b389ab133a416434282b50f1e1e0ca4c82f083731bb450181b902ee4a94909876f286617740d9845b13d225cc9e089990c86262430f85dd138a1c14a1881a713960dcc49a89d7a63e27f24e5c3670dce0d340ad8167098a24d44ef8ae9139d116e0bb92a52866177422d835312534f04a0f445b82ee50cc3b79213254a06e40f2845b0bba4f040f2870528121b9c4bc899f1392190c26293f72862069ca01940a88b726344bd8555098a260a0dcc177254a484ca1985dd0366174438289e508b606e41b9893513fa1e5c3be87bf28f106e60bb845b13b2266409185d1286617743b7921313ca27a41b3861f12e62714952817903661b9c379828304a606e40ec81dd126a4aac0ad819d018a) (ReplayFast.packedGroup 6 0xece2a0853d0a7e107c82d9063186630dc1f783f5001a02041d98c3520e6106c2af84b8a0e7150429e853f0dbe1b9c2ee8b47098e301a61bd06320b641aa619d06320b630dc619906b810a0fd261bd0630a8214fc2afc55f180d30ce831905b07de30cc258841f186e074c37a841a986f30cc25a905b0a7a075c04093de9867418c82d80350a8230cc24d83ef186e11e45f94c378a7a30dc25c83cf1bb512e625c841103ad30ce01a906320b630ca610c23f0b55306e2a285410a7e30842608c1a9867150429f90e907ea02046198cd9090a301c2608bf29867161423c8ce30f561e8c9eb853d1866075c25c83cf192d418e26484c520c60fa401a905b215613a427183a50a7a41ac242847919b230dc6fe90bd032e00dc29d908f0e1e41ca85ec3a50a7e41b461b853d083e328485e85dd1a9a1bdc06782770e1e26dc56e853b01723a9285ecc370a7a423c01883d518c5418e8318034a157132485e508f874a41b484784bf0b1e103c85585a4a17b42f423884eb09c6416c01a83b11b8a11f46659063186a0e94265813f0f92104441e906d8b1a41b285ec4c92177131483550738bba14f49ea86f720db19342bf506b8a7e2fd282dc03520b60f9c831c5450a7e2fa42608521098e2f8c5f7861d17d9416e2a0853f180e16dc2b9841f0aba131c97f4f9f8a8214fc6034cf980fa02822dad3a7082a106c03e80c1003d0f966508f9f192e30f42ba8cf880eb15142a080750b6a0f927dfc3dd1f7e37421efc5450a820f7a7cfcca118e64b7c64b4e01892245626f1c491264537462a0853f2179338e2a085430bfa1142656c143199514562a085430bfa11d428a93b108a114562a0853f0d4211d428a4c6d80fa007a2f7c5ef1a751f062a0854308f217f4409912f08a10f762a285410b620f721efc07307bd00d601a8dd107aa0f3c6368de3086b163c67a823f099616aa01acf9f19c600d463683d31bc6163c1d9800b00760f2c65684b1019a380421a938d203110d62a2853f0f8a1f0421a85ed0b4a130c1d8505782de145a80cc5410a8603b4229500587be3efe3d487e29f3f3e7c0a18c6c9f3f0f548d78dd0857b180415e43e38b620f8a020c04104053e3ea35925b095d08ce019804d04653d5631693a69ea70e1432586f699d30a9c6744f01810e4cd202cc0591e013d1e2ce857e9e471c5c2ee8567037e106a78ac00f25e13c2e83182229e03166c1e44efb867a4a5a777c5730b553bb691482ca9dd31874a49460b8c1e182c37b4ecd8c9a1bdc30784be9d832fec5c1861f17f13aee05d82949d633b3476b8ec5266e3b5273ec27b1cc539c65f183bb17e1398e11e81fc9c9319fc8a44e378c0a180c37b4e23846e45fa70fc1e10e0a50fc1cb4d078d220d42674c1e106d60e525bec71321ad192638b843d21ad0bc638481e5085a0bc2323c6490c8e15fa5b0c1e116c12dee190884296cb4cbc85d83e096c3471406a4b558c96504219bc2af066d2d3e3838b4e96a71c3435c4b518da617ca5a7c1e3086615625a1c5dd14e31c3c2fc446588ca13f24a3cb4314e20a7c4a34b49969250aa5a6c3c5146e2d2e2cb86f6968f4f542d2468d8af21a32551d4a1154528265048ff8968b0f447cc498b99d2262a5a1c2af054224f25a0d1d3052e17a451b4b3f822a043c1c3919b03ae0564903468d8d1a2df259ec01f2336013414b4aa3971a2a6c3118aa292a301944a84b3783c20e5258ac5d5162a48b23afc1e10e124eac1ca428d8baa0a343af8b338e0217ca597c507089a415a0bdc5d30e0217cc40788150fa205ea592c12902992c8e3038466964315d42d24ad19162163c2d24abf96422afc1aa8ad096430d8c1ab8b76963f15d43eb49a393463e547db84851ddd2c6e2408f92962f11341dd9018962b4ffc2f94b13824a04a4a244b098796014c8534b05a6b20e5a580cf951f5e11ec777403f807e1da255dc5bb07dd06a60d581a915752bf63c9878f0ef61e0ca4c82f495eb14bc3604aeb8e0a2ba60f282f095ab167487a4ad382520c12564c59f21e92b1e2c785a89427162c97d417382de05cc77149d987462762507d3ff0cb5282e012930e8e7700a439d48458a0221123fec7110ff9280e347946893df193496749e58d1e521209ac6550269118e2cd944a825f04bc23149df86ee4a9a4c8c991061a0c645d945958b2a515a4eec4092789276e15682a114d927662c9857e93af07c42b34755a6f6302a117c22f0eaa1e4a489c90b1226113448249cb8b6e0fba4e4c9c920d610845f549c9a0d6303a4e3c29d166d2716026896293870ebc4e0c5150fcb1f943d049a788fa3b02494cb2306b2282a17fc92905fe45a24d1c9a31de211fc77249a3890612047cc499d83e210e48814997816e03724cac5b10b663d1a4c8ca93061e2a024c6c593081217aa4c2c07525b11d2e839875c808f011c3a54981a11a46124bbc0272685259677e8f0508f23c024b1c595043d24ce499848508f64012499cfef08fa3fa2497c92f1c3e388c23c8e24925f24bc242847b1cf924be739847d1ce124a6494916892573ba47778ee5266e3bb2494c47d090a3e4a493c80b116717f431548b191663e444588e4091671dbc45883cf1c851dbe3b78e4491630f4c1ea8f8e904b209457380e5276a1f5a41ed24909a9205e1ac941a8ffb14ac2b340a9881e02a23bfc0450086)) (q (ReplayFast.packedGroup 6 0x1c1c5a784332235252e2728466926724cc4b2446188c23b023a8c77d25650af607782bc8e5f1bb44e283028e4b16842bf47198dca0d322e4c9db138e2a421cec5730b4909ae1c387170bbe1bda11dc4372419082e0108383070a0e1c69c826b047634746ef820b19260ed46b393bb18b208a41408d9506522c4453582ef047a35ea105cd3900420e7411d8d1d1b9634e46ef82490eb21d44010820b1b6e17246dd86f50e32372420194068e3308ec68e8dcb1a72377c124875d0e5e4be4045826b04ca316461d90c08b9308ec68e8dcb1a72377c124875d0e4a1cbc045826b04ca0f841fc940718b230ec998423b84d608ec13d8d94847708ec4a58c931b9617246b38719220a34e411e8e9a8e330d4c64981c103920e1c664819d05b228021cec2292776316211dcd39053e0e1c1c192e71b76372c4a58c930b6209ac132827b1b2a17246b3823b18760e749978dcf0e62202488645c987060e146219311261a370c6e7873b199108ee38c826b04f636542e48d39220a08ec74d45c9870e0e0c9738dbb1b96252c64985b104d6099469c8cc900524cbc39888090542172238ccdcb0b02373c9888d6727760e761c3838325ce36ec6e5894b19264be41ce826b04ca00840f98c591876010c997872b0f521c641f180ef01d6135c6e184951991252e13e826b9b9634e44a5827704d63494649494b9a72398c6bd8021044e29645598d391cc635ec4a5802103a60e141c38aa705de359c8fa83b4956734e47318d7b1296074c6ef876b23d1252e1c3894b1566168c9fc4ab3870a0e1c559830f15d92b16562830f15c128060b68a009d370e246bd4ddf80420a1c68e4dc98b1e08fc2d485ab0e2617e2636c6750b550d1609483850dee0c141a293b882e7175ca4b417182e63a040b88e9a98cf07d4038871897cb34146e493bb17ca319a023c1f3008d30ae2a5854d081d2f962a5854d07a2103c6ef445581da11f42fe845486170c2c15a86430d0a2f94a1741a986160ad40d44be58eee1e0ca4d481788c6030c02c47db969e439419b47cf82ba07ac29181a08ce7141c41844df8a12137a317c7db0f9d16d6317857e8a3f07a404e81a2881f163c1e24035881e132401a8be482cb05942da44bb805e31b2207c5450a7e00d45f443bf985610c44e74035806a103c339905b102e1b7c2a1853f083e2ffc26283bf0962106c05c86350e1e4efa1dfc53f20b6107c20786dd0db61b7c40b90630a862ffc478851f09760f9c1df857ea0c73e7c5fec5410a8613245fe4817881e00d440b867316421c3c31e505b881e00d440b87158e2a1c4431e4817899e150c29f84c517fd147e20a851f214d12ee22c841a881f205c25d840f2175205e2af84bb806a12ec24c84c9081e150c5f844bb883e47ca207c41f102e47cc25d8817081e15042a1852117f930e62a18a40986f181430393ce897712ec32c8c38902f14fc2a188169867059c34d834c897714fc2a184bb102f103c5ff44bb881e150c2698c02881f30dc40b841f081e30cc25d841507ce0e9432881d30a7a00d471b857e89771b9425d851e9867074c0e6853d083e1bdc61983a3077e0fa2619c4bf09de1052611c8012635205e20780b9099217749df440f899230dc01a8c33096212dc20786750a7e00d42388c110c7a14fc86d8bcd0a7a06bc347908b0dee29141c28817175d103e2ee943d186e1b9c23884c9186612c4207841f18464cac1d180351eaa14ea619c035083e106c33a8c32987311c431e8034986f13247cf4c338bba50f239fc5410a8636f46e28c9501de115c84f83de8b6b058400f451f838e104427e40358a7e00d428f8541180d117e20a84170dda11660e684be8093071c27e4035806a012428f84590b6a0e9c22f855e8b6b150c29f841f082a12c45ff4459806a147c024841f0abe11641d185b500921b9c995841f006a147c2af8459096e0e8c6118b950dce13fc619851f0da206d40d7853f148a2f349d3861517120acca5c835d219e1cfa61ac415082e1b9c93b4c2389ea13dc373927c972b059c8f840358a3e30cc01a853f0a8a150c60f84cb184618845ca4c339866147c85d445f88be4e9a619c5430a7e2ffc28fc4d30a3d17be38885ee8a3f132401a8543186630d4290851f1806301430e8bf0986b15042a18bfc986713242a0854317fa012420f89d724fe4e924ebc4c917c917be2909351140511862308ee9183116d620a90a709620efc0e383e909f9118630e949c88b341e420a43e98d261a5c2bf43b38bba429a024c9d70992275c02484c5076101261d289d70a7e0ecc01a841f0bde16d461a85450a7e2fa42a08c0707d2275c1d983a5006a14f420f84b108c213c422c845f17ea4e9c619847f0836336c61c8ca5037e02e4888804918c916d62a2853f17d215046038c370962118422c845f17ea16d4619847f006e336a61bc53f186b13145fa847908fe37ea2f7c035076614fc2a08c071b8e37343508c130d1e1ae438785ef181d275e29f854317fe275c2a184cf17e1275e5f283b3074a00d42a0853d0a86107c61a8bfd18060f9c38a866b0ace275c0e089b3086230042ee8f470d261bda61ac41f0c3a07bc2b3871118092f962a2854317c930ce24284831b8d12e62588cce87670ecc2a085430abe12e45fe455f8a8614fc5ff44b9876600d428f85210a862fc460286231709) (ReplayFast.packedGroup 6 0x231c8e183530af615f42bb829b296e1fd4399869f0036017445c921701160a0c1318b8d116a0d9443b479b8af615f44168577053652dc267891910461c2c9f087f30fa20794262890d0746234c447879b117216940bf90ef1201234e41684cf12321c2c41193e10ff61e640f288c714d60e5a463c57b0afa20b42bb829b296e133c48c88230e164f843f987d103ca131448688c70b561e6c45c804b02fe243c480479b909e1e6c46948c7905a035426789190d3e219415782ab053e2474447805d11710a6e41684cf1232208c38593e10ff61e643f987d103ca13144868265118e0e54152829b0366223c45c88d9054e219246cc90f016e3324469c90123d62362463cacb105b131441688ec916b14bc1bb88b4905b234c41688c7085e215a416c4cf07460e944fb841f10592ab6210842d11fd27de46388d3899e23c2463c0d50e064f843f98827118e27dc43588d30c2e48b24fbc70303ca190418a936c91a70e841d381170a5e12a2463c70327c21fec3cc88d313ee507446349f78a0a27dc460492183ca0c54556490f87460e948fa49038e064eca469c525227522d638792368dfb1c0458a40d581aa248446783150e0a13144878641099e246c0f2936d0bc7240c216891e81ab230406a84c5099e178c45a88f5098a190432188d30dfa1fec3cc890986ce0c5482c48d387460e9420f842f084221745bc88d2916b230406a84c5099e178c47a88b510561fdc37e8909085e217c8ca4909883e0e8c1d2882d96f2477a37ec6fd27c1208e1d183a5083e10bc210886516f224022f1c9191212235437d8543105a178c41188b5862a50da416c919074647242eb891711fa43bca2088608bc70e941d3874d25a61a0c8f840d59182456426284cf01aa48c430f86fb06ce20b442788ad116a178c958482da47e235448488fd286e20ac41687d50f3251b40d59112a47f0d9c8ef941ea46322e448c884f291a240206ac57d003a0c1c18a88b906260c2444780d511b148be1b3836b1125456600882029207107c21091591205484e035918482ff175c0bf5209863251d246ac3a3074e190432188d4920f150c2a08906a4071c5c21e85f891a70e8c1d388d3256623ea8c6c70307460e9c32f93990c864632900c70b0dfe246a3adc6010eb547de1d183a5087e11248fac0b9083947c64888b9511bd472e38482a10be547262e985d511fa213c45a51b1815e02b48d8513383961bda40fc5850bfe0af43b6881f261508363a7820c8eb703bc19482bf0eb644ca493c9271009471e0ad834898471fe48508c22a38b447c264906e88af150c2a08456977f2e5429c48bd977e22f28ddc889077622128dac5d50ba646c6453884f11c908362c4820ca2d31b9435d48db861e0c245c6405d80ba153c42784408f3715f400e831d01ab083c939917b049a0b3a02ec1e30e1645a42ac87f50e661fcc41387af01aa01743cd85a324a22484a3988db063a49d486b479b8f360a7c45d870f0b46012c2fc4ec787a23b1a3cdc3a1074622c206ac79b22b246c43879251115217e42d180af009603528d8d15907460e9c48185a3124251cc8da918d91b64acc4875169883e10a48ac88e490bf13fc288850310bd2c4e0f4801b0022277c58992aaa2cf098c141515987460e9488d515187460e942ee84370829447e290913aa2070dbc88f488b8a7e150c2a2910311f922064408b951115235646a92b3121143ae95988d08aa31c0c2a8485f909243ac42f513b874a0e9c99c4ed79dae39fc0658fb6a25f148c875484f8bd2213a43dc3bb0d9247aa427c3a3074a030c20e484b90960aac14e884e9097212c14f887aa237177420a51118dca20f211dc23b11ca444488cc4c911d9444687588ef0afa0e841d183a7089a0eec824902d08fe495c8255103899223ea875c15d250d41860619060a1cb1a0c8c686fb0c3a1f64a2650e38c1e119a839d073151d43760f392aa98ef205c14a4bbf86da2efa45ecbbf117a31da867c2ab136143060f394aea17b0aac4db4fbb86b6441a548cfbb152142ee37b84ef215529ce539829f129142ae305846c94db29b44a1509f862a507a847c373234141ce4f894751529038e05c843b01c5418e27784a894db0a7c536505f956e529282dc93f053e299a7ddc2af12853b061538a589bbf4a144388dde9d370ab415589b89bbf173c1494dcf8f42200c2b54dcb80fe02042e04dc98c5a15fa6e1d05f137125b614e82ab12d925d6156829d12e936ee155829d12d125d615589749b6f02e405983f29b2b29641558952969f177c025424b84fa4e12003c329000e092a41fc0af23764a4c5a745cb8252172a136c3531d1e20fc1364d7b89c61df23c3d30522751d8e73680cb1f191d6612a869906a10d7e1af82b525221e1c87b42b18eb21d8c1584d678b7613a41fa4d399e02455c1f84d258102101c1f844eb89d606142994d1d8442087402882949993083c14b4c938cea0bfa5bdc64b16f51ede13785cd0f6e44ca1e0c5dd0782106a62cc5790c75310e143824896a311fc9eb4b11856a3eea576c54b24612ace2ba85aa94d70c4c5c642478bfa03b412346639e6a3d841948f6e8aaf1c043c98795104e20445a88662877f0efc217842d13a113862ab925909c12806366833093b74ea4070430b86be0c2a4e3c2ab0632438a15dc5ff06520aea4b2c2a30baa))) (q (q (ReplayFast.packedGroup 6 0x51ac42e817f10a518be268805c89db005c42584dd116d005e00b80118022080200bc011002e080a22fc8d7122e4934485417fa4b647aa00bc06b002e017426981ed109e02dc4cb91a3087e09f48e0401780ba13440f683a709960c1c1c4857d003a005c00883a3074a05fc45088ad11560c244518385232e04a459282cf023641ec5ca8373276a22bc58b88a882ff017426884d303da132c1c6838b060e007400b80110542117c18484dd122e242c46b817f070a465c0948b2511fe046c83d93b489bb168c02e435785520d5a22fc3a31196232446288a121de05fc46143fd87460e9420f8423085a2de447e435786ae05e21fdc57d0af615dc44c889b112210b438585d50ab2462c8e5439585ae207a11dc6e70d7907ae325830281ab188418a8e1e80bb08ec06a88f500ba0e8c1d283a703d6237447588f110ca21b45ca8153105a240c0ef85330fe20e543a0812b097e1b741fd9103118107ae0f580d511ba277c11d805d0afa00741d183a70d090fee432815303d6035446e8691047623c402e88eb0c5e1afa1cac4ed047713241d0857707460e9c11d88ed072a117c47283bb205a410c21283d510ae1f8473a423b8ffe08ec1cac05d07f623aa11dc23b077623b211dc3f903d6447c48388f500ba0e8c1d283a7207e156c82488eb10ca142426e878b047507ae47b81eb10ee141c43241eb911e220c2be805d0c6a07ac43b88f50c3a0e543ee88230d060ff437d854507460e9c3548833108a1d32341c3a3209a156c823439590ee23d430e86fb106203541d283a711be23545ca89110d061aa441c8827072a5002447c3671181220e341886490630e8c1d388312566153c276483191ea07ac43b88310a1a15443f9882711a2190c1879400906320c443b81eb01aa23d41d283a711c62e5448a85010aa21fcc413918d062a233a418c8f5106221da411c87711ea20c43ff88f1104623da432c0d5074a0e9c46e8b9511dd208e47a81eb10ee14342a887f3104e1c0c3ff805d11ea0e8c1d3883d0c7e196a3ffc8e508bf45449e543fb904641ba0f5c05d11d607ac447845f0afa017431a83cf07460e9c1fd847f08f241221fdc3a3074e229a0f5c45f1106107c2be805d0c6a0e8c1d283a70ffe219444981eb0ace1b7c20a88e507f6229e82584732099224e47887ff11ee219422f857d00ba18d41d083a70a1a45c408288928fff208c3ff489387460f3c1ea8f0f028639da3ffc45f0afa017431a88f511ee14c4477861d0ffe113488c47ff87460e9c1e7904a88bf03541d283a70ffe23d4418841f0afa017431a83a107460e941d390a3207623bc22688e508be23b2447c0d500ba0e941d38bbf11b9220e2be805d0c6a23d41d083a5110620c481848838afa017431a83a510ca0e8c1e7904090cb23d4418c61d11ed208e06a83a5074e1ffe5ca88dc8fbb0e94827855b20a11a1634282cc8f371a441ba916a8cbf190c187865e8f1b097c9214685a5661352317c0d511ea0d4c8c4862e8ce7404423c90248c5f22fc1ba889289db017426a40d591ea1e3437d805d07460e9c31780d5225e23ac477861d09da4acc47686410ce61f74413865a81ab0354436462f80ba23d43c688eb09be23c2276c8f50f1a234418588c089bf1a140f28fba85131e6c317867281ab017414488f509da03543c6868506c223bc47584df21ca44623c6c28911ed035614480d50d0a23da276c8f70a2623aa06ac0d507460e941d3878d09da18fc37286ed09fa13d40e384ff083a156c2fc828911ea017447b88eb11ca23cc37d861d0a8a46d4a32478d874a0e9c36d855d09e913b606a84ed250e13fc02e828911ea23dc47586fb06c218743548839104e132491688ec89db05a42be805d051218d447a801b074200441d3878d014213b447b88eb10ae144c30e8ed7028645c2276c3a3074e071425f81c90a9213b23c6c3a3074e071425f81c90a921e34276c4ff09da1bdc2e8828911ea017447b88eb11da1bec30e854315ed1f8603585aa8f1b035496393ca81ab0a2402e83a3074e035226fc8f500ba23c447b88eb03be441a1cac31511910a2614483a7211621b4144913b09fe447c47a887711e21c0c0ef91750fe21d04a5c88c0851323d441188ef0a821a2414483950f16137c02e88eb0a120e8c1d384c911da11341dd855b20911e2e20f843d11e646d443287d50f7e1f3488c44df872a0fe4144882304770174475886d0a5a08ec22143958512107c47786890a82208c47a83a3074e0e54472884f22a2229c47988570baa0a8c380884521490e5621c88e48513208c38891f31046475c47788f509fe137c43b88f310da494445381dd06b2446438281550d12150432088310fc21e343cc878b0ffe0e54144833290ef017447544df80ba23ac41191d709be21b2432c70107460e9c8da87ff108b190432190eb11d9137e47a8701104623bc3448359108a215c15784df166d21161ac85ed09fe208c47781550d1223d40f88845011621948e684df8f2e1e348e284de90cb4454832484586b21c042f68e0920ca0ab4879806b1105208e47788f100ba20b447a83a3074e23ac42288ed2566208c468482d8a0223aa411c703232a1fcc41394728f371134a3b429b8a9a02e458940d5a2220e941d384fd265a13d202ec577279616ac416879b10ca0354267891910461c2c9f087fb0f32) (ReplayFast.packedGroup 6 0x223e02d801e867f0cfc1bf488b806e01e4079818100d606ec1d1859f039607240e381c5003e08d4445488d8d1e1aea445c05b078a13149ec4095821e0252444c3790349221e2c98b4a910b0c544b9401180223722441c01125111c9600887248b6b00442da44bb802212ea1f4c01107d12206008906c82cb00440b2487f80222cf243ec011248921ee0088ac890f3004456a46478022191a43bc011167d21d600891f890db00447aa486b80222602434c011293d21960088a3090c700449d3486180222b3a42fc01127992176008927a90b70044960485980224b1242bc011240d2156008929c90a7004489e4851802247ba427c01122f9210600888408d870044361484d80224422425c01121e904b6008812c90930044846401f8022007a2bfc0110afd0bd63c9878f0ef61e0c17a48478b9e34e44e58eba908b1a842b54839839244ca3afc2af0ebd20ce2ea91ca90630dd490e42bb85b60aea416c68f29211f6e0f287da904702fc4a8481f8c1e252a1e0c0c107811ffe2ef8cc88feb16145a8433783c20cda135c54704d5119621b8f2282c3058423247e1806a33523eec0351a8d1e3601a8dbe8f1700d46fa4737806a35ba399c0351a451c1e01a8c9c8d9300d46fb46a9806a379a342c0351be51a0e01a8dd68c5f00448cd45f3862a2d6a2f1c64f108d171637d94588b871c14a39457d8b0617122bdc43723ad15de2698b8c803b1c1c00e44ed8e22487a26ec35506122c42257c0351b4d12ae26785388803341c1bd40178632005a144c64505110bd650082f481bf1c145b04095802207b408a92072582025406f406797c6109c5fb4063802207b4200806300ce47bc9304401802203848d180b523dd0ff60089213024a049c8f791fc87f700440358980874f17a443843a58962474a188c02d0b0a0c421d1c0b914590e860cb838b80fa478a1abc48108f6400a178c5df0e5d0ab61b38a4a8537004434a86991e8d011e2c4804682e305c475141b98e2642da0d8c975128d05fe27e84f70d1e14ea02eca9913e651d454e401b9d362a4200bc709269d004602e84d30022006c46440118022153c0f281b88023004400b82ad0535005e14d817f109e005a0bfc0110542006c45040178022153c0d8801b0bda005c02e887d02fe0c8c035843f1cb505fe008854f036217b421f817e8537004400b82f08373006c008801710a21f6c464401b80ba06e400d801709a651bc47841b98372017200dc05d003606e626981b1802210b40d8401b803605fc9dd8356836310c41fe886082ff005c02e83a10cfe0e2c1e88fe6803b078c21987368037017426988f1083e00442f6801b088e213c255401b883e00442f680170802507c150836706ca0d5400d801d087e213c434829b1149007645d887911c602dc908401b802217b405391f6802300740d88011002e01741d283a71196132c26984d1064601ac48b890500362abc489891f172a05fc4f28a38803b06e40d88011003a005c02e83a10746235c43184cb09a60c8c48589170ea621ec1fd88b68373052c0d881b8895722dc2004357802e01741d083a30cfe39541ab8e5688bf175c44e4401802e0e321fdc84f11fd0e363858ae88717005c1d083a31fca0f547f84357879e396a00ec1b1003a017419081b9802e01741d083a709a2050c4828675126505fe00b83a3074a507ca0c841f155a13fc61a401d80ba465c19083a3074e4acc2be801d074a134400d8913172a0b3a00dc01707420e8c1d38ff31fd20f4472e4017837206c402e801b09a20e9c265801707420e8c1d2870b06ae0e2c0bf88b1083e4f843fa8811071a243c05c8a3b0ba217cc482891310ea2e548c988e0871b005c1d083a3071622c40d8805d09a611221c5c357109e06c402e84d1002e0e842bb83a7028616a433a806b05fe241442d896511550d5e38581b100ba132c00b8aad27c21fd44088357121623ec2e985f286af0174268801707420e8c1d3835711f20e2c458814319250e2e0d8943500b90d5e00b81b1155a017426983a3077610fc7cd41b980ba134c47841b189ba00420bcc44d1a9d006e8cc801707420e8c00d868309ba0e2c0dc835706d605e448b806b036105e600b83a3074a07940bc841f16f22ab21abc0171236247c0f2842d06ad06e60dc838b8d06006c00b857d0af615dc31788971132227c286922f22c906e6341801b002e06e448d81e50bc60d5e0bc8363119d06e6341801706d606e4430885f22c906e600d8683240233a43cb87f7257623c20d8c5c30e45006e00d84dd11e5006e00d868311e24aec3fa87330862078400b8179112a46d48d881b904f2034a0bfc01707420e8c1d38e471f3a0f447c9401b8d06006c1fe842d10c1006e2f686830afa15ec2bb801b109a22640bf81e507f5006e00d88f082ff01ac4279450803717b400b81e502f20d5c1b1836902fe006c42780b710d601aca1d401b803615ec12f88bf248621aa0bfc01b0af605fc42a878d1091005e00b845f09da213c445838d07160c1c02e8389074a0e9c15588850996134c2688425015e46ec444888d110e1b2443d855910fe1fbc32587b908021b4c36784af095606c422692791101005e00b885688bf117c341c4d300b9117e276884f002e0e341c5805d09ba41a40bf82af11fe132c5aa845e82ff213c834805d10b2218443184cb16aa)) (q (ReplayFast.packedGroup 6 0x143417182d705c2147c9198cef295633da28fc6f303aa32d466382350b2209ec10082950a23002c10f450d8de607546889233046a1644672820105be002c6da933d043d140e0338be509320502253c271094d14063d487c3260d136e45185110a06287a214c2ef0579109e2a5854d078d06a62a3854d088e06a21fbc5910b510dbe9b183f68667315c1e88d9e853b0a746e083d118c10a761e783d318b909fe2688324835341a46a441798a8e15342d18446828319d48c0406782821ba403386e109fe1afa0a0c067028213fc0e181cb0a92234494c817880cf019c13f837902f213440d4427f835213fc37486e10d0e18cc46c41a986a6151c2a481a90eaa05040f288cf1176190418a8b6c83530d4c0a0806703aa15242a6837926aa229421381e50c820c54442941f17de107c2148ea51379050603384ff0a8e2e240d48bcd09b605041bc8179053a0ccc13f8c10853b151c0e581e1136e02748db414189b6151c5c481a9179a0d540a08549180e13fc0e181cb0a9a068c6d590f906dd09fe26d85470a92301c0a0854d00ce13fc0e5837902f209fc14e84d90a0243e48db429d8a8e1bcc0ea8295166a353c150829d181e168c547450189fe019c2a384db06f205e413f8c13028215246038def0a021a846f8427f839609fc8db45019a86151c37986e903aa0a5469085c1166a0a1c2da85911a01136e2a381a9179a2e2427f86e90dc21a1c46c8a4503ba0ccc3198c1086670d542a5854717fe190418a870517820ccc3c741a98a8e05045c48549180e019c0e581a911b229141ba914506ca4d7c6d5836f89b236920d4c54703522cd40a08549180e019c27f81c3039615341b9851f034626dc87c829f06de353a0d4c0670dd2072c090824d228a23620a0c5470a92301c9ab8501179a1a245c4854b17fe019c27f81d503a2070c0e586ef09b60d542868c110c821c14199878f13fa0e4c52281e1035226dc5d7809d14760c040a0819e8667151c2a48c0702aa1a242a68be903aa14f43c1874d0666174c2eb8243181e461c59a450da6ae136c2a38501179a2e2427f86e90dc2152c2a4850d18261f3435e87df16451f362a3806717124d5c2808bcd09b6143460984ff0dd21b841bc86870c6718cc35c450d8a8e1524603854b17fe0d7c8cb8bae8a03019c37481cb069a0dd41b988d889b707442a386ef060e0c045d7830917110dbe26c8d4280cf1b8437484ff00ce1ae41b788d880cf13fc1b785470a92019c6038add0a9a2914913912b0406136c006800f07e24e4c64d84d91945136e0b788d686df070c0e592272256067a0efc9bd0a0626d2033c1fd03be019c2d1918083bf077c1b784db0a8e1534280806b278211041208d848a0313fc0e181cb022e06841a981d50a8e1534a0f841f01ca4f0226dc1df09fe072c87d91b6884f4ad460c436f80ce15241b7842709b6140418a831317f2168c54444db8a920c541898c0b0b462a32213cb870a022e0a1b7c30700ce13fc0e881c30396045c8db814d26de1bcc37085f883bf077c34384d114920dbc18a88ce86df077c4fc836f06c6233a1b7d0351191077e2a481690a0a4e5c34381df09a2302a0efc5490c8217cc5c340678a92019c0b488c90d0e233c1b788bf1176141460485d303be15242688c0b28d61fcc3f787d10f721f321b7c54715ba303c1b785d30a8e303c56e854d05522724363406789b62354033811702f3151c2a4850d180e304c2838bf480cf235426d811709fe05e437486e10a9a1afc1a9842715ae2fdc03388d2884f15242a6850118122f9c56d82a9084e06b20bcc547181e151c56e82a90a92301c2a58bff022e4d2c0bc8bf48a1b23742868501181923765fd850317e523562a38549119229144fc8a47117e233c2a38a4505520d8c0d644db89fe070c0e585492256067c46484db117e235437488d90dc213fc35c88bb11b21a1c30b8633119e248452448d589fe072c0e1912b033e136c2a488c9117e23542a3854d02de10fc64f44db91aa13fc0e581c32256067c2a38a4502de232460785d311b21a1c37486e10d7218cc60887010a96151c5ff84ff0396070c0cf868711b218cc60886410c2e1524603853d09164dc426d8ca291b3151c2a488d11826301c2858a4491a3234452585031485235627f81cb038644ac0cf88c90a8e15242a688d5225631d42a38add11af4df466f48d5917e335a469c2a9035923462828511181922962a38549114a2e3a467c5470a924d9a465d131034122fe2138a470a0a3022343c549117e143e465850f0d0d232e5218501147d23262a385490a9a2f9c5f485051479231e1508a04918b151c2a6843e91872a8430f8a9e9183002c98c48bf8a8e29142a3937917e922ee9cb939491730e0c2a387110d22221a145c0af0bae0a7c14548b789d2418a45ac84f0bf1214e4298882915f0d6ca0c48ada5462dec84148ab8bfe160435185b30c5620648508767000d22a605e80c110a9229e17182468e43161423f86a10e42204a452cab11711228e510850b1749228638b85dd086e17e244fc1d103aa016a02bc0572785059e0b3869b258611ac1a6489d90fa067a44dc0870b7e097a44cc3f50b761afa44bc1e722c2067244acfdf1fba11cc7ea48938182007a270c35103ae0a3c8d4415382a6077c27042b1847a4412134c26905620922448c5910b1e) (ReplayFast.packedGroup 6 0x2c8a383d11d9125be132912a92a30e1c4248258929709949b9890f20420f546828926928f21ec35f493d9fda0f547ff4277a03609dc75b4927a02609dc75a49219ca63f541e88fd6923f383c75583d11d5924767ed8e5307aa3f5248dc1c103a6039248cce351e920f547a2491780fe031248ad19d0219244e09b813f03a924469ee825f069a15e4166490f9cd609dc70842a9921e3ae2153c2a70551243e06780cb1cd124360bf85329217081401081d5025a1532483c70d0d75241600a887e9207071c0df81a0920312dc0eb48ff832206240ea48fd8a3e436c29842a9855226e23e4c1e70f9123ee760894291f3405c73483d1201d23de00788d291eb4a0c1a748f3827223c630580a291df051c09c81d491db21f40ea48eb81ea007a472c6a10d4e3e32471ce9325dd2386386884b0d71237e03281e710fa068246ec30f1719235e46b842f254913d61f484f491b71b7437685f883d707ac181858d0b4923661cd839f1f39235e95288db176d23569778c670e55234e28882cc8f6f210c5bd858d0b550d165bd88870b5616341a243978b661eda117c22f072d23461a1828289f70fa427d48cf8b021a84493884485370e0c14d81d69193075c35c838306fd23160af801e8233177408c48bf904a22c245dc43b216d22962ea82a31665228e217838c913f06fc8fd4887870a04a40ea48858c7e50b243bc58f288d213673680cd204509660f680b703a901261f38697009210720b1c25902c6483c14a47498a8a1d220e5c513039510a616b842880ab015402881d4905f12449a447df8b2a31dc23147d18a8e06040ea47cd894a4ba2302c30920b1116e22d86051e2e11fc784460588e611d4786445b88b63c62301c3f307e216ec27c44e18c6a138430186050bea17dc0eb44e1964218d2004c00909c1015e00480568ebb0024443475580123bb237dc00920bd1bde00490ba8de7002485546ef80124372374c009215d05260048148868b00241a245f1801217c2370c0091d991b0e00493b68d0f00245a34633801221da305c009156d174e004860a8b6b002471b459980122d322a6c0091e15152e00491b28a9300247a9454780124f6229ec00927a9147e00490d48a23002491440fb801203ea286c0092455140e004882e889f00242cc442780121b0a199c00910990a7600490b884a7002486f4207801242c2078c00901e1075e00486f683ab00240eb41cb8df652b20d4c00900ae0f22004d3bb00110506026823923b1019e2ba85a8801300240a0806717ca126c8af400980121bcc0ea81cb007a48cc10082972302168c46291a3131606a20e5d15f028308f40a041c38aea18e20a0c201007219fc0e181d501ba019c5f286f30dc215342d692c90bf10026004814100ce2f940ea81c30a9a19fc0a58e63050203749648009047a1bcc3709312828300240a081cb26ea313c0048141047a44b41008d6b0016109c1e88d6c8397072c00493bb047a44b4100800b084e16d4004806717ca07ce3048677093218e20e8c03904fa080a0e5c009047a08040058427277644b40e582e5066636620e5c009047a0804005842727760ac48968c41199a0f4466840098282002437986e903aa0744370854b0386072c37785491ac21e7c6c3839f0a06364c2fe82531af20b9466193bb244e48cc6298265060633cc14b8d33251e07cc1a7935f04fa360c6c786bb191603742c085b10d46032c866899f040e25e2129c0090282358437981d504a609ec19a81fd040608d4006829704b5094e00493bb18a605046b0829d198600942a4854b0f3e361c076913119160e7c37981d51a32363c699829502f233cc0fbc23503eb1644288820082f301c40fa8043089d05060bc82d900120b6c0fb850d1986019c5f284a5028107de1298ce482f300240bc82dd03ee35e46da850d80ce2f9424c936883ef05e40fb800905ba364c0338be50d6e4d820fbc17905ba4eec11e912d0402002c21385b500ce4b745f24179801205e40fb8cc30de607540e193bb047a398c73e8c412262147c14a8cb918ea32fc06e82870452032c49e41f783ee00240338be526fe0ac46c3839f01de4eec913923318a644c413d8d8f19e6322c68c8d330086008c038844fa4da310a129c2b11b2505e66638009028a35e2004c06717ca00240bc82531a5e113c65f82df1a6e1adc33a9390889f48cc25288ac84a705e4004806717ca0b541698cbf26ba34da0bcc1c3060e4eec0e8814d00120e24919806717ca129445681d50de60a5c18386ef03a20c0c9ae91052776151c2a48cf71aca0bbc9c38c570386075406e8c911336032c2d192a480134eec18381d503a2070c377850d040a0c0c29e85d3220a002416b82e104a644c406e829d190e34bc0bc8c4e853b019ca558be482f3151c2a680cb254a168c0bc8c2b235e41a414e8dd884a70c1c01e86ef03a20c0c9dd86e90396094c6b24009860e174c0338be526fe00f429e86ef03a21434102830327761ba40e58e03001236d41698d7504a703d4947834f04a6007c615889e80130e7c63780431aba08140ea86f3052e07cc2a581c30a9244c413d80dd195e34ac7058023019601c462182870eba25c44b7844f0011174e18381d12776070c0a645b598de374c1e88de48a7b0c1c0e893bb03864852286c50d03fa489c11a8d1105c632d2286c06717ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2974031891b104a03dc08888db1079298e7f58ff507a2397a071c6650b3e29744fa809503da01ac8fe91e901c62bec9f980e1147628d48d780b3016a1f5c2fb885710aa28b429d84d503f2424c25f86030dca47b4230850f14bf40f482683d11cfd02ae7f280ab1e5929762d1866494a73cbc7a78ff701563dea21dc1ed012a1c3c45d88db00c610ec84981111079199604a866514a5296e07e81d494b3008411582271891295e0108d310452314252acf6f1ca608a47954a53a77627d451a910523092946a0f8a8e808f3bf47558fed1f7a3d147968fef1fca00a407585b30b02011a0beca3523ce05f48c248f791ee080251cca7706ce2a52510cc11229e507a332c09b040114e65b78b8d0cca28820b0c1610a7127d611e87b091f729141b68c128843108447d922284d30a1c13442cb859227bc165488d8d82223429949db96be2c645ae8b0b06162c9a4cfc5790b7a2c5c0eb4909909e2b523ddc8790cee45aa3d8c67f0649198604182628cab45c44cf903908b510869ce8536812b025438f865501632b8418a8abc812b1c7c04a843d15ba1c7c32a89f5012a107c058920b283e1fcc1a9882708422b82058c095087a1c7c56e8095083e1c7c3d84095816227d403591a301c202cc05a889f10aa025499246558b4627d2328c87b03ad175e02c858f026a0f1222fc84f03ad10ee8a3940723c102ae14380aa816302c411b89f4831319440eb40b1831246441838ba50e3e1eec21d843d08be02c42eb871f2961175e20f8655283e482c1a987f3104e108643d8b4b0cc102c61838a5114a60c9452d8a5f0162175c21047bb93ea01ac4ed46558e3e2b82210ca63206a1eec210835514ba2bac52b86551471117e190832314be29545288a5b08be132c52e4189860e1c7c0c4841f087a2b743d8cae327e2507a0c4c23d14b207b41838ba50e3e294c532832514c6187c1c283671212297c96387170992052c89390b70f62062407094532039242630f8c711211296619189f5974a1c7c52c45cb93ea2b0212cc5cb03da015412c821e974b08940fe4ba18c0e040a572cae510a92e5e19c82ca96f302141f84b6186721b0a5adc4e50a612d467b883cf1ee52d361898319171927d61b689f49697185c8b54a7d8d2245aa4ffc6e70d7d201e1b3836513fd0f3640390c683134b1c2c783cd143e062453e43918e0a0e4254fc6e5153d10062008380968f4b0c2358a4a889f008422742538ae615e432b8252944b1d7450f436b86c60dac512416582ca41aa59fc1ad17e9143e2878c0717ea1424522499d8b6a18d21e6c1f123a226741e6464d8c9a264a4e2c5df13892cf62658a36959700dc2a34a7f8aea18d2453c025114d29f695683ca94f33afc7638e12873716f412e40478736011a53ac5bd03ad299e53e8a7514ce29fc22f8a7895433a647bd82791edd1c7e5508aca84db09b40d9871f1d1d2c5e2c68656962b016c43e4b13847a28d40f69214962338fc7bf83d11f012c360d98f351ef609c474c4aa184ca44ac1328aa0860b0c1416b82e31ded0c1678982d51fa10c063298300854b194c8f24273910220f20d9c27303660a92130c08304c10a5e44f8296854f194c18241b3836609cc1534af7a2c22c9455641b384ca4dcc0d94acf8e0645e495c41b3847a4e0456782650b4606cc44f8235052d2ba60ad837c95b7133c1d84ad58b8215fa567d4b304e709cc565c26503f92b268bf92bc956f2c345b88b9702e62e824b9c6ad0d0d0d461a8869512e52ac603e841c84e74e04139823d23f901e603c891284e744c41394aad8b221532550c23d29851a6634a86990e4924f649e8e6093270e0c0eb825313252a7e2e0888095231b945484a999fda39841e88ff6867b16f419e4a918b82194a535c0f911a5292e34d944e879b015c1e6433d867a0972521c5d3229528ee0e081d301b928e60d9851e9463096c0068202945b16d431b4a1f80ae0f2a502c5b50c7107a60f4819e9403113c2a6417d807a05f2244c489076127f601e909309362432493c6af124d27de06d80d703a927ce32981d693cb1b9419c830093ab01441104905802624124e7c057078d23ee29d8537090e2e52152c265054a23ea4e5c70d0a91191e2ef83870e26191c0eb49a58902116a4cfc45b090a45c24c9c6950afd241600589048ca32bb4328857e926324c44e7947513a926064ea898313a6264c18589a492f329346169475185d028e01c80a292eb0b1c1a889738d3215fa4b8cecb1d8a0f4470b47478ae61d1a03dc03900f525be2458cb692af11ec2428ed481f703ec8a5494b9d063a2423c8e86924f1ad40eb4911922212042418fee92233fac2429008921f11fc78143c98eba0f22329c6530c9e15fa2ddc5bb03ad23e657691628e8f15e432b467d83ae0d4428886568cdf4fdc4c142778cde19f40eb427384ca09cc0fe427591f209d473383cf1cc909d61e983d5201909ce132804112de25c44ab9373046a08f4101922700160034007825f0ae616f41398927121e0f444a58277228e0f2c205813522c22442139c26512e225bc4ab8203001a096c1c1825f0b7a15cc3a3800b26e6010413a82731d8638541ea83d11da23b2410383cb0bee24024b8c96f04ca01044b8892726e608d4101890f250a002c8a383d104ed25c64b78265008209d41398ec326e608d41018e15250a) (ReplayFast.packedGroup 6 0x8b4188422b94da21441158b0a95e33dc47be8f7908f225da099c13315e10f3e4588a6d045a089c71883cf1c5d2c362588a368623089c70c8e29062238ca585ce4b1c760c4470d4b09879e39da3d3ce211cde39ec3d38e4e956301dc558427184e215f62be881284e33a741388f388f433dc43d08e3c95f7383c1148e8a95f3032c0554ad5919e2b54579ce3504523c7253ad415019629d2480ceab0ce22402578c0c124352b9e3a9840312ef3dc471e8f7b12ee3dd2488c9bd13421a9c45740ab919e02aa487c9111dfa243c7824a759caa383c9f58e5890071dac53a93a08f430f547bb426995921e8472a8f2d04d23d123d0d13515c61e842d988031e9a21147a84ac99c1e3aac748802715912b967b88f7b1d322b5479a4269819609a2480ceb326863aba19ec1b3161a0cf4480875295c700ac98a4ad580562b262d99314958302041fa4abba5524d1455d4aa58a7613e222ec45d279d1936973864d22c523e697588f89543264c37292a88afb43142be4a83813e026443a40a18c16028253dc5d308cd1ee62ef87b894df09542bf4a6d94da089c1168e2c94db39041158f2094d700e41004a658bbe220a52ece611e5e08a47bd48cf9ee239541148f2c911f2c2420748699fc23f747ef88cf1fc502260448869111d233e23a88ce94b70fac00f4a598b7a1a7252bc1b31541294e541830914f5293e519841a9477018c22045b78afe2c5c2db4a35883a1102519c58f143d28ae20d89f7818247624fad13715f23dda4f9c53d0afd26a62f489a893d3018c05249a981860a624d2d2210afd1d762c88d1c8caf075c3ae8656932f06cc7cb8f7f04f23a724b6cf991dca442c7b24671804e00b470e46678ce2199c19985b50c75256e24c853a92a30d541b38bd28c3318648a648dd91ba0f2a3fcc7f906da0d645eb494593d20d6c4d4491b97a2476c605490b97f60d9c5c142ad855a285c1b68b8e855b0d9415648dda2421d7238fc1c50e3d064e0c9818b03a91956356853c88b71bb454840f981f2296a1fec65508b6120c1fe43ef8b6e0fba1a0ca61059e0d0414148bf8b6e0fd216ecee11efa0b747b045bb92c216d22dbc5b70b7522ee45d89a28fdb21c43f648bb89c60bfa45ac4e308d11ef63de802d00563a02455c95b1715229e5c5897f08662e22452c4031a164fb2445c38513e51fb63f681d690c30d0497e82d090a33c7c7908ed906223c9a412c5730b51208e2ba85a6900f3dc4770847b1ef11fe6519835b149d1f460e0819c8f7b3a740148ee48f734a7c42e420d841a1e723c3c65310e91d660d98d948e871fe484d8cf08e3f06f40ce429b8e260a6a37ac47d114d054e28281528dc304a4579466585b622aa319c1e70c650d8e1b188068cbf073c5354649886222922f0c7050cbd0c4624283108aa31c04916417b884605ea253c02b094d113e52c8a5682c718445cb407b84fa01ea024c5e1009102ee05d8162887b049c411443b840a113a123c47d048d0eae2c18c22874709c43c340a78366029a1a2caa5151d0b166dd8a6c84b32bc430586e30bf107c64b68945053e29ba0becfe71dfe1214800416196a23dda072c4611ef902563048ba080c74eec031843d012a29c42c586f5258e4d9432481f101ca168c02588be81cb018c21e83a2812b018c963843d03e21c5c04a9203250617649dd8afb01ca36dc04e80b502fa214445a886102c105f603192c7012a480c9dd8afb013a07c421e80e50bb236dc9418ae7016a214408084fd0955038e32185f280c7038c031919701c604a4031817d01b504b62fa85f71071036e56485aa81af035c18a8b4d1525035e5a68a7680c7038c1c28095068a018c12c809b012e035c06c80db025a0c848c284d10fa109661a2859d02fa038c1c293bb27e609645bd4063812a038c1a287130bf2213c1628062868b0eac0f6817d01c60e1404a85f50bee2acc2d5917f0a7a0d1406b8201001e0b3c5b088d087fb11dc4d2903a875705f41d1c09525aa018a0c4c013043d05f603581ed0746038c18e8129029a02540be809d031213443a191968313025c18e806b03da04a40a68189042a214442a84d501ea430a0c4c31d00d607b4094814d026a246a0bec5a301c607b403580dd01660c74094814d016a215404a84d5218603d40fc885a81c719940f6806b08764fcc51d8997155a199404a80e314ba27d4035843b03da037405983fd016a215426a885701c246bc20f8997147628d49f981050e1e22ec34f871f018e17b457d887b228e05f40fc86e103121d6484986390b5e1aec35c835309fe27f41ed83ab104a14e45c685510fde1ee41878b690f7a2bfa412c315104a0c245e14825861228ac5de8bb923fe2ea22e3c3ad0b8e23745b345c7862a2ecc2f38a48875b304418a8b888757089413d8a530ea6247c2e38a0901560eac1d684790eea3d2a21dc09513ea199403583fd01c61c3c45d8a5d013a026c04b8849087620943758021040a246c89884c522d618e44f7811a887719944fa8095013602741fe80e314ba10ea412c88b13ed171e1128d0504f6294c48f87530156160c89a90c50b8d02ae0558f4481c7297433289f5012a167c071809d012e026c0f6806b07460ff4424888b12a2209406b89f712161bc4849891b098a12fc82e8015228d246e26a840f15c9209604a89f50cca01ac1fe81ed0b3e)) (q (ReplayFast.packedGroup 6 0x131425b84b3140a1c8c17f857d12d9038e025889f216a339c8b080830bea17dc03180e3158a45ec09a8843164a16340f782030016003c97086c3134a226c51a40e38096227c85a8ce722c217d42fb912b04da07f410192f51462167c00789930dca0d34469813525c2265c0d98b110e4609e474f83d11c1902ae0f78b248107489c101889f001642d404184c901564b843a940838096489c44f90b50406002c67381fd0b3e44ac2fa85f700c617b4433808281a328b42da8b4d0c71020e20f8ee10ea6020c1e584b1228e0cf44038ae6819f212c35d40ab80c6219a041ce991ede295c0b6838d13f5012e03180e30b3e012c08e8ad903f2020c5a78a710156033c0f3810f022e18f406892a5026e09640c181990bf248343718461075a06a44b8842f019639ea068c11d01c6020c5a78a710156033c08b8ad90096018c4fa80d103320dcc906898112fe26dc55789bc81a3012c08e80e301062d3c05580cf022e07e408781e715b2167c09b806314e227d448e88db0bf224f438b80d112222512068c6e320ce056c0d381a91079033e055811d01c6020c5a78a7103f22b64025859f044a018c06892a5019e0d4c2fc87170b85033e03192a50e76033a068c26500c617b44fa8939123a09ec1bf8137027e24f41c180d1038e151c238849b094209a2068c383064e0d4407a811b035211c457d40ab81c6020c5a7811d15b20994025859f00c6458444f8ce701a2079c8479155033e225c3e48125288e44a413d8a4f059217e438b8631278211c405592a514f2032c3d340ab8bda27d47ad80aa81a3227c85a916114e2018c06892a504b20d4c13d837f11b617e419383510df21c5c0d393910a7210bc82a82a9077220f473c8a791c7211c406587571cdd0aa695c87f30f5e10bc0f1833b07ae44040658e951d0a3a347678ed312ae0a1c07682e30bfa127a12cc063254a0e2406740d184ca018c2f689f51272247413d837f127a246419383510b66069c9c88933159242245718e548107038c08e81f915b2012c2cf87a111620aa4a2382e9027e020c0878a650352060c06841a980ae07540d480bd003d034608b810f027e0aa4458806311b6034414184d504b2056c43e86610782140c62c88d708c23eb212cc05703aa01fc00f408395b21e844588063254a020c1a980d10b85020e17480e3023a2b642cf804b055222c40fc8259212604fc46d928305061dc40e380f3010642d42a38861098a128442f861522c6223a3b8c1a90bba1cee53882ac85d3038c08e8ad90b3e012c3d088b1288e018c9529161113e05348aa81ef05d20d4c2e1c539085e171a29cc53906230c2418a8bc285d342d4458859f04b2018c952826525060c4414180870b7e458c3b894bb0c1245ac47d842f1d423bac7d68fa70e763eaa08ec04b01c6018c91382e903662d3c56c8ac513ea257c4a6894f19ce227c8b086430b8617cc41589250faa079c8aa87c9023a293c4ac942312a90ba691380e30b3e0ba48aa944711610ba6101800b05d20e0438788b1216e451a1b8c84f14e10ba602587a1244e227c85a8203001a002c56c8ac51162451c931826c8553082c6a283d5189103462648717216e103a067c2a9019e034470842599f0a38fc1ea8f7e8097038c2cf8063009644ac56c828110a209640f38099032e045c0c0920d10ae13541e088d705d22d3c2fc86e303520e2413a42e99162351402b425990a2038c025912b15b209f48688063254a0a0412c8b4f0bf229c438b88f5251e0e241b882e91e663f1c14382ef15fe0c5458e48f580c60a0483891e284b3214407180630b3e22c4a23813f04b2478a428c0e3009644ac56c827d00c64a0c46d82810072167c8b0889f16a223d44288b4f14e20e2413a8cf912450dc6068842f06e2276c17482871c55248e48483b3111e131425882cb247121462cf806316a2227c13280391162511c0a681ef19f20c4603185ed0766235c2078fab1dd63e447d184b1005a4d0c23d8fa68097038c895828104fa247402586e30e1e0c4409f813704b2214408b818110ae18f4230805714112146156891c862345845a888f51179038e5af80e284570c4411540e394d607f456c89f500c617b41009105001a003c8b0889f19ce42d4071889710a2250a071c9f500c629544a489231282038c49f4a55a506236c4fa85ed14aa214642887a094ab018c52a89390a0645ac840877096c3194c4214b5f93222b6646d884281ab2af4570895315b2035456b4a4fa2c2227c5274b5d91f610bc49c4b51813e02644249154934b14344d24b4d8932251a5a5c0f50d852cee1e283c70ae64c9a593c4c7078d2c6623f86a10af90a264de89b11342263c4d9828913691dd631e8a050d3e082c61d8c891a6231446c58d170b06032c3ba40e5a1a203944a3863d08c24024798900b1ea23f8c3538287167503966988a050d820392025d0d10bf2012c3d048678366219a37bc4b30ded2c5683b8b1496170ab4490420d8e4639047068e271c86083489a4afb927a247c48c90890eae3952579c471229624ca56ac6ad053929661a18a5894db30cc298424b8b7a092a52ec0630bda21441a28f5c919f09947b8913f220a09ec770848515c91bce0d98a5d227e4414100827b15f6003c56a84710de624ca428c1b3119e297489f910504f6160c4fa8afb0ce20f34579431194da) (ReplayFast.packedGroup 6 0x46c00c80f3262e0314141891306a61bc437588c90eea040e95281e101d22e34080c309176503a618a941b16cd038e0258061086e17d404184c9011a094c0fc859f0bee018c13e827b0b9e424c267855b0236251c27a82ad01e618f42308eb105d21d8c144406180960cf403040d186222e341878b6e80c3012c068808d04a6089404182650bda03a426a847109361284071913115ca09a475994151e5e39847f6900b200e00ac02180610e4e1fd2071c5f70506251c0718b0a81d30344046804b04a6020c0fc859f0bea17dc07491312126131408d80f301ea25d41bf887b0202040c2bf812f080627ba081c0630af209c4869844107ce37fa080c59f12122a7c3ba861481d3023404180630506131498b905c81a3012c20f85c701a2012c129808304f609f404682650bee17b426a8471093612844a382ad1faa3f847548fe31fbe44d4862884481a3012c19e812b0096094c041827b04fa02340fc859f0bea17dc031813f098a046c07982e901d2034445e8f6f1ca6032c75440d192720342074c0f30b3e17d42fb887b128e23e44fe40d19aee0754490840b0fad0236041804b04a607e42fa889f01a209ec19a808d22f604d44218b2510ca2a4432981ef09aa03a408184a90f3e04041f6801e8207023409a804b164a07bc26a847100c6094c42186530b5e020c068827b0bea2a441ed81d90c7e45ec159889f066a21948988353216a07e420f84ff08820fac1f3801f0582040c08e83ad0aa61fbc3c181ad053e2c0c18a8b2b21c22d5a08ec11d02a6154c3f787f10f061d0410682e3062a24dc8c789aa841b25f4870898681d3023409a804b164a07bc26a847100c6094c42186530b5e020c068827b0bea2a441ed81d90c7e45ec32782ed066a44c444f90b519ce458411282650bee107c2f68617145a44a4245869f06ea42cc16780e90206083408e83ad159e482c14f87ef165628445ab87d90a0a476a08ec11d02a7262418a89e6823b047449b89ab13c21c2c3448152823b1c0c8bb811c841b1c8c3de88d9041a15ac2be877f10023a746338f38823b1c0c32d4103810609942f68ae51532247c5718af91ca9023619a825300960344898889f216a339c2cf80830bea17dc046837f10f6075c08e90d30ab6012c20f85c7009617dc2fa8ce704a6018c06880830b3e227c85a9131066a02341bf887b03ae04740fc916104f61d5408184d5105a2c5c2bc8441083a0fd403784710bf61a7c13285ed008e2a6448f8dcf2269040e0958881153e12cc02d810314b6110208ec5b50c72131458b408d84f60d4c673889f22c2099420f80630bda0c9c1ba899306a20ce4516863f0c1a234c0d3867d0afe03e426484c50b5e07641c092a50a7214ec1fe811d0746023452685e7177902360468ace87472e341878b6a823b1ef408e438192662db44bc43358096094c04180d104f644c467391610b3e09942fa9447029a07640f783351086175c2018a90866b167c2fa85f7083e0cd41bf887b03ae18fc25b83c509aa100c23885c700c617b44bb8901144229d4a1689b6866b264c1a886e5096e183432b40d18096020c2fb85f519ce094c068859f019e0cd409a8b2503de1354421864f22c20ba48bd82cf219612a49e88653050616fc44f90b50032108219ac33500c6012c2fb85f50106094c2cf916105d2339c06880cf113e42d43aa837b254a22f4588838106770cec17182d71de90cee19d8f0687032e34187948886f722f44904335809617dc2fa808304a6167c8b082e919ce034444f90b5066a45ec09a88430c9e0b3c00a92e0866b511c0a681ef0bee17d48b082e919ce107c3aa85c706690cf620f85c686770b547e44335a88e05340f780630bee17d48b082e9019e339c13285ed067615fc2e98933066a0a0c13192e700262bc448083cb14ea13144d843358bee17d42e989330bda038c2628aed0ff21a4c19a433b84ca17d42fb833b01c6267c141433b819e17b426284b70962075c49983e90ff20cd629a8a2710d10ba62868a6f1349094e882825284e3128431c425980fe244a129c2530096020c13285f50bee018c2f6889f19ce42d4535827b0b561edc2c6858f0a7a264412c8271124e1a3c15486f31532282482d8a730c4209a212cc04b0f6e26442d5858f0b1a227c85a8ce704a60d4c04185f50bee107c03185ed145a0dfc86d82a90de6282412c905b14e6133c84f88c28553233c7be42718caa31b212cc9910ea62824551905a84a744140258eef010617d444f90b504a616ac2c6851f14d60804675828284a71edc673804b0bea17dc516889f216a2acc777808300c626448a4825314d608042d58283001a003c2c6826321b611b449981f10ea5094e0258ce70bea17dc516889f216a2acc7778083098a133c58b8a6b04020a0c006800f04c6436c2378bd481c7018c67e92e08107489c041804b03ce2c942fb85f522aa197c058916119ce227c3e48a33216a018c8958203278e00342ad92c90c621074297889b1ace4f92058d12b112d020e913808301c602c208ec723262a3e5474e8ee51e7205bc1d140e38096038c1c0837b13d217d428f869f0bda06cc3de811d22f604d4592833503de080c26a8653001611c42d792e1036609c4391411d809606cc3de85f50a3e0c9c34f889f216a339c8b085f70bda080c006800f11a6341c12f85af04a6))) (q (q (ReplayFast.packedGroup 6 0x3eca2e0d18713aa0a4a2ddc4771fd116de29f85430a8a307a2d7cffd1fce11cc7fd459f86921d94462429f853e29a20efc1df136d044e08984268afb3ebc23c8fb68ad70a3c48b450d86c22f2a0a0c1410a190e7e67e839e84e319d413845538b9e2aea137c26f0cc91176293845c8a731b7450240098706002229ac6b312e514366738af682f3008c0bc450580fa226227dd0751fdd13d6a068ade89770c745924427840a0084213446f971e0d6c5ba441b88de106a19dc33b144d12a601e8546893f3dbc7be82db1ec111be2378ef105be3e32237c2e105c63b8a227cb8b08430abc4bf441b9ede3df41728ee081f303e41644417a35e07621f6c84d1d790fae85384170bca0f2a1edc9bd055e305a060c41908c603021ecca61033d0f5e4e88423137d0f3e167812484574d240ae822a8783084442e43ad9eda3ecc7a0875b1f4908ee11d832485ef003c994857505ed0b0694282c0875704d420d43a787060b221d1c24f06690b0616083a6867f0dfc1c1833e873f4c5c25d438b841631241e88d3c87033e845a28e4a86f74ed44e7435185422c1a1a5c4c302fd0cfe0ea833f03ad0d1680a901d07a239b219ecb6313d902fe5a080bf01860f1a163c841058e0cd219cc23d27f90cd631782908623003410043058ab60ff2030c92f01960182176c46705fd0ba67c98f9908ea3e52160c5cf21b10ab68ab8f0120c10aa65808477163509a6150892884af16ec31c4253918e288a11dc653024907a60f480b92665030620b84150182258a115d153269215d427d4219a2ae01644208b1f052108361068ef705ca3f42106c2d905b63c4a0ecc52f111106a60e381bf0339047e149884105221bb4373862f01ea047a0c7c85b23cd054e1c188bc826b02f4449413380a2106a097c6df04750496569832480b7207c02d8a2509ce17c208ec399073e40ca081d28f210a184495440f38d1e438a072c5d322a5038e339902881a32fec1ad8bc8818b4d143be834b0692183ca2d408382ba13da03fc219025218cc8aa405d831a23c2023c0470b4601743898b7b00c6132c26884d30cea01fc04191050402294c44f8ce7001e42d406281a7148617742fa8345060a299a062c2ff00c224bc82d80cb06122502041c0470b4619d402e871316f6113c04185f5220a23dc1154083808e017438985f9216e2cf41e7405d808e168c8828083008e168c26984d109961674636807f0e26018c2f69161113e339c02e81e722aa225c50f8125216a0aa40f88933018a290a02ecce7113e020c02385a309a61344265859d18da1c4c03185ed00ba42d410082a90016003c0f892e115e624cc2e980c58bba17d452e405d913e011c2d184d309a2132c2ce8c6d0e262dec03180cf0402002c00792e1216a017449981a708d230cc1bd4083808e168c0fe407f8072011c2d1820080bb017449881f100be38f2037c3a3062a0c245de40619296255c4d38ec480b7071c0e98a24809710bc547404780c6012c2fb85f5010601840f380470992133c21b855b081e03140878115026e01bc02d837306f2060c0ca863d00fe02241c280e3254902260ea8a430102180a03fc35304f602240e986c322f6040a02dc08300c2012c023855b018a04dc08a84c9086e103c0f3807f00de012c03080630106011c2ad80c5021e04dc2648437081e17dc26782650bea17b404c818110ae016c0e98a0514861b043018a6b04fa167c55086c322f64a94068846107123db47d28f411f660b4c3ad40d18d822c442308f592056405480f829f075501be02580610106011c2648437081e133c03783790c7a0342062c1e722c22d440cf406f808e13240258437081e156c03081e722ba045409b806f00ff2c540d1406f80960184023855b22ba04540878a65026e132421b840f0bee133c04182650bea018c2f680990302215c02d81d3140a290c3018af1058a09f4072404780c2020c0258063008e045c26a8135018a01bc141818306f218f403f92a5088204cc42b80bd0f92038e2308d591956032c635407f80c2011c08b808300c6012c26a80c500de0a0c1bc863d220a167c0cc8183026e045408781e70bda01fc0d480d188c2282203fc20b1876345c6c58d891b2216cc58c406f810609ec031804b01060184023811709aa031409a8115021e299409b81e70bea17dc20f91050b3e193403784ff030a038c17492a501a24a3c0f185530fe61ebc220813310ae01fc12b87c9031e10742bf86eb01e60ee425883d90c2a185c08e82d31a5a032c641411d971a2ad456740f398aa34d40658c8c80df068c037887c81c7012c0308047022e135408a810f14ca020c03180c50bee17d4882859f0c9a09940c2844107f204cc42b807f0f9230ec6288d8b1a6232246bf80cb16c9031604c885700df04cc220404780c2079c0b4808304ca012c2fa85f7083e018c8b0889f19ce2d448aa8b250c6242d43e4819d211e067c32f847114660d4c27f91290a4e4b2420e83db25ce023410088490b3e01bc2db85fb008e4a9406881e30aa61fbc3ec80e91235011e02386711532247c9379134811b00340fc8eef07e9018602585f5010601841c2808d22f603d42fb86c300c6094c421865304aa1b942e0838b0c9e0d040fc811b2126244c24d92c31a49018604680830096094c0fc85f50bee018c030843701c64344267855b213a) (ReplayFast.packedGroup 6 0x3561c591d7096a15940b984bb01a905ce8eb84b50aca14b40348065113a0aa42be40d5871612d429680d52256069206ac14f0af6098426491d7083e018c1c588670a5a159425a836f099e4c0c8458617068e0d4c06a8173062a0e441c7878f134226d436c89688717053c25a87110a5a0de4444894714d509860a791d7096a1594388852d04c20de4444809f03421b044a38c6d156616440ab885284c3053c2ef8711070e09842da84cf0c710dbe00780151e2a22721a3c7110a5a1a44822429987b20692130c52d029e096638886b910f607f20a7cd05096a14b48eb856504b2067c0ab815d02b207240e3814f034a0d4c44492a10aae10e43888261099a131c1b7846922de0e2c1fe88bf05320d1c56b42618992133c25a852d23ae159412c819f02ae05740e481c7029e06941a988892542155c21c87110d1a11a42cf826120fa0a6429a83478d720ff43408bf717922cc488b89b085330a648304259a3ae155c25a85650e2214b412c899906f23d5c04f81a10d7e14140e3887d083a0f0c42542a98a5a44c432a4259899e14b489882590aae12d48eb87110aca0684920834722ae475c2ab84391e2a12d489887cf0a5a1c4435f868b08da14148d684b523ae159429681a102b61f3c2ab8439284224ac31982a9157d172629691310d810e3e0f0838f0f261e3c41387830b92387c2eb45c997a2302c5c692911765170e360843f887e1afa130c4b523ae15942968379274209822cfc95315be0abc06a457d8aca00bc06c88f284c309840cf4557a3ae14ce02484428a1f018c50086fb0276011a27bc7e5075d0ba617485c30af9138609a8912896b134c91383790e2214b436086bf094210fe0e1884a87f743e45bc819e87eb075c43d899c872b3f647ee8fdf266e3f521c5c6c11df62d4a1bdcab30c6d0d4633f917e866f28ec21f4273855e155c19b42698bfe03ac48a4177854205dc41942598dbe27fa12bc5f5053a2812129c06328fd01b6024806c844708d411f804683f70454087801f10fa09620f6c55b14764cca0f4c67509c104ce67f81330445074e7c88fa31f5a3bac7d585b10b9905ce5b38b81170a05cc581418f948e10b452240a98b2602a20bfc55b134503ee25a80fa82a7144452c81d6822306cc30840b78cea025a024d3bb0092044405b40e1904618e205bc0e1016e0124088c09d225502e64ef8a6c816f02dc05c40dd8dbe1b9c35d40b98092018c9f493f303d102de024810f022a063a04dc7110d75025e590863880cf035c5284049a776019c0248a6b01c101ae6d984851989019e9dd806b09a6132c05b804903f604440f6806301ba022c04b809b076e21ac05c843f0cb20e1c0e4820b076a019c33a915302a614cc0bf84030b920e2a0a9c0210dd6072427c850f1b1235c46fc8e0705de0e5205cc06300d6134c21f80b9016e07ec0f680dd012e026c0888acb10d5047620e808507ea20e205bc67f00d502d68cf83c68167003c370406b80c616b4024c1fb022207b4031806b0092071c0e681d3016602d405c80b70996134c191837b029a00f41d888eb01ba0a0413e859f0cea10fc13a867b0b42033c45e41019f8639341e88fc4816f012405c80b7016a02cc0e981cd038e07ec035811103da018c11e814d04e6132401f837b007a23ac849815302021c5412b4101816a02cc03581cd03da053401e88eb01c20a0413e859f022200fc05c80b7039a018c4588275073a169451183010b0e09a413a88bd0d3e453c08e81011155047608e90551cf238e430c82ea82a702e405b80b303a607340e38063083e158c2ad8257073a1694180858702a50406080892104a6127a0a9c60309ee09940a9869f0d820d4c13d8351156e2c0c50b85d505421b1a1a8c1011412298c54c899506a21604310861b11d2239c866415388c2282452f838106a20c542f08153170e2cbc5c2435197f229242848c0a84e7135401e9093228e0e74139415386a22e6a024c1fb00c601ac8d1863109a610fc33d866b0cea132c8f3809b012e08f41fd811103da2b2c84e938b21261bac97086150e4a44c402486bb1bfe143c0a98dac8c6307ec03591e70136018c04b823d07f604441db81ed164218e456586e307061bac10591310b4a1aec2c788bd1b360f4462a41fb83f618c232bc751218518c689586308c673e1c7c48f7f266e3e0a318cb1303f91846a1c8aee868f0d1c41c45e58d621aac41c4347868e200a166c631059913ce7f583571e0512fe33a85ac87eb13cc1fa436f90da2b521b4c68f28e109fe44084be842b02fc156411180c60dbc088812903da17941c2860b00c60c749098855042a07aa088c0630c2217943198097013609fc435811110b61344424806306d109fe11e827e8cab1b8c93545cd8b02173486290be86d322442d2436386c60da2326ca9914121a845314633a25617922e5c0630b590da61b485ca81cf06b4073463192c20e9a308c06b06dd17962f2806b00c60dba080c31502010dbe26885ac8533474c14c89a9146d03fe07f836e8bcb133c0f680dd80c60374070436f810a13c41b745e1961e0a845d340dd90de037228ec16f0a39175e2f08bac86d7056483e8747117d06467c48fb71f6a3da41378f3c814b02940c888f0841f083c942436986d20daa1d3c3a711a50176052803700b913667d28fb709b23eca2e1c47f08e6)) (q (ReplayFast.packedGroup 6 0x65c04591af032a4c741da846b0576092c15086a51892312c1af8c4684974c740108383070e35641c78d2903660a1c194824b013a2aa215dc08b235e06541da82cd04aa0e1c6a880490882262a150c46b220a0d34166801d04aa172404591af263a0ed401083870d4a0a846968d1503660cf4143809d15710a86352820b08fe008402182db0bfe10fc40c874f0ece0a841778401047a34c2150c021070a0aec1048bc50542344a235c08b235e065498e83b5059a00841c283871ac634d468d81b3050e0ac46bb82ef13360274553445f9ab211e46a5401d832a007424d8049003a109c0cb82550dd61b8c0e483a10d765152213c197006e424a00ec08b235e0ed410582cd04aa1bac3718387263a065435e8049003a0cf44c584270883381c6b882db1b59109e1b384139b661a846d7401d8dc61bac35e8383070e35646968d511a2634d423f86a5065209bc5ef89ad17c200745964195811646bc1da8281032910061c3835f1a520b6c2f0435f80420e0c1c3828706522cb21a6c22522090b360108205028646bc0a2804684ab012491391310dc6128433a863d0b86053c98b87cc84970e0c1c389671651091e8d58046832b1dac0e48195080108865c6830f16e5085e1c181bb038e056c25441fb869249a4161810d8afe085c5b040e7805a043489283ae817b2fec5f98bc917560d7c5f840b9a37e2e2202ec15b0706134c26584d1017a043c08a89130c5e04d402e81990172154c2358b950a621c34921845f03f601445bd82cc80bb134c02480bd021e056c1c18913022a04d49e0862f09a200fc0a281370286132c0f3822100ba41dc1a9837701ce465c161846b10ce2cfc31d82e881cf039c556804681cf4f04220942101ce3eaa110c0bd021e056c1c18913022a04d431784d1007e05140a181e706e6450c2138b7b008e091c11086e712c242141a6422186e6056c1d387190441091e36d827d069d08861b98383074e075c12591c6817b19fc0f3838302b6134412384d30092112419b87130bba088447780bd04aa4fbc0cf866b11f909562698247009211241b9846c8443134412384d30092112411083b1008d08868aa812709a6091c024844903ce2c942ce85a30441091e26884cb09a6056c0f3867b0cd6091c1b9814f211e45b40d080b9013e14c42358849268a2e5486d86ef04aa104c878424789a20ec40ad81e70706132c519866b0cea19fc26983270092196425a92052782091c05386e905361a64a0242479dd63ddc7d68f910b0a1214171802d2216091c7b3846b1f4d12d626883b102b6079c1c184cb146619fc0a093730092011ca1088b088bf1c4c1c18a7d0d5618b4334845e88db079c0ad819d070601248b6809f1092168c2a59154887f161431543338b7a511c19983e902a60c0221cd12d2776097a20bd24f10410fde02487db12590f661ec8a2f06aa285a1ecc35906ca2dd2099d1d3240a04ca1e7cd0504450e46024813f026e02821b7c23507ed00ee01d9300852f12348a9425f8b5a45fc023423984720134101c02f00d902461c7809104ca0a0413d8fd31d4e3db47a193bb1ca2008c06592ef0e56428462182491e520a140fb4091871e02448988ea6812301047e5836f1f8200ac9b981fd244e08d472882031df23ca40068f6d0366029c0658a0b0e521cb404892ef00e63d0c7e785bf052e097a1c7cf6d1f920dbc1c48fc086df052c728823d225a3f2c1e8836e871708f4100436f84b23f321a3c4e31e01096611e8e488483021447741d980e642b491e922483a72a0c83f8302829f074c11e8379029e1b040ec819703a6027c04c8849048107661bc81d3029e076438685a1019d07661bc81d903a61c7c11e8241847e45520ecc379029e1b0412c90e715ea076406a8b211c0216942c7883c829f19d40ec8b21029e09041388888829f07640a782418a5e025a0a7c1d90132027c2d28b2103a60de41a3824103ce09c48ad814f03410d1e1bc81d9068e45741bc81d903a60d1c04f88de868f2c8413841d383b212fc0e942598dba45a20e9c34706f2037404e81d906de074c0d883f70525074e1a383790d82065c873809d04b2076413280d50d3e209422493bf21d2074a1b7c27d068f4eec1bc91050e3e06a40ec81e722aa1bbc957867f0b4e45cc411858d079d0aa60e487d084b30ec48d6841684af1ac435585b513e50766387837903b2251c0fac52f0762088a0ecc25903b20ec40fa41d994d607620fac1f527760aa20fac06301aa095c220925103e90aa61bc80470f762acc31c825706f2018c06a844104c34a0c8b5425784b20de4130852f0762088c12b8a6b0351095e1bc82590bba098429783b11686095c38789990b563bbc2c7841d275a43a414142578e1e168c43c87bb120e095c8dc92f7008d0a2e4d8842f17e909862ee870f13320de435f8889109614142c789030839096612c91ab048909661bc916b10f64412122d105044708f41114173838616aa0a7c1c702ae224206ac0d50cea053c296817281ab14b40a780d502e71b041bc825881ab03541c591d7029e09841a3857b00c612d42b2852d02e61ab4122819f05520dba122c15d15c22f446058bed13762ce41228bdd0ec20a2a1b7c38b23ae053c9c482610af6018c25a85650e2214b40cf857d11821bec094850e82e714b438884cf087d035606a838b03f9) (ReplayFast.packedGroup 6 0x82c1c18cb12622352c22f8d5901da161485f87a31016082407392db1165082617181791a6105ae0648cbb041635540b5820919624d4c6a542099a5a32ec064816b0042073c1c281791a620b541778a15277645520bcc23d06a103268988c7e808705e49868d2d00920d4c1058021070a0ac488293bb1a62088c62482ef07aa010c1a6897a8087008400e817918fe35548828225261a34b41588d3105de489c13d8d1327763124021820904160e642d9826507aa088c015835305ae0ae46ac80c902ee0d02104c20904910ae647182b911a905e600e8049261a082c1cc8385070e0ac49139105277609ec111899b13160e3c1af83090042357c68b817918a10e3e010932119050ade2f6898a82f30adc0bc435f804236a46b94351870a1ec21a6c1e106790d062d9802b262a11c405b433d870a0e1c57f817716e10bf62ad849905fa19d426a432b86a60aa41ec42fd8932156c03884b103da102425b82fd121a102c9c4804908921f24681843504b2011a17ec5e526590b2e15589a0858b0e0c1ec8d34857705b469a42a1847a16aa003c6a30b0216cc660880121421d9c2ff800684ab156c0cd8254850f020409a83f284df012403b4209a12a0822133c5610d6214ea12ac6b712b508663768218845b160c86441ff8e2207fa028c0510ad508a637b8a4281fb03f41a042198de214e210bc58f111d081e4a8846e83ff1a3c50641fb80c64f020ddc7090dfe305a0c6cc15061e2ec2067c4311361032e942859b2409008e0118f131a0a06347864071880607b2011c02300e20dbc76d40719a0a3c349dd8e25040a01c40118ce1042e0f44787858f288e16a42d281eb0cd63bc4065827b019e1b9c2dc89d908122c344c68615078a093416540cf8046169433d80cf1e0e4eec2d48ce1040e1a648aa88bc8197163c05382070d320e6c4ae9285228d01c676e81fb1db6341478693bb1c4a009c78d8ef103660a1c0dd83d11e1e08640ff8e8900e20924065874a83ff3bc40d98aab1de208f4782828107123c1a0ddcd051e1a008c2d4858f037507ee011836e80b3012422440238bda3c6c77881b300b23a249dd8e250046032c6828f0d03f63b74031822303fe24ec13d8f0707123c1410bc3d104b23c3a0ffcd0504463bc49dd8e25045208b476d83511e0907ee2c183cc80b346b478d81fb1e2200e477881b3277638942f68f0d0446160c86481ff21fa20041408edd21421ea41e88f07130a3c3c13383f900b23b6a0fdc07d277633848d68f0d044643f40c68f130bee07ec2c784030fbe16ac3f6866d008d07ee8d68f0d277638940ddc3d11e1d064603e802f073e212447f418d87aa4eec712406d920a01b20bac049058904c683c932b083a1b9422c4113838e41f41f541038aea194c95e851f059d026e30380fa813304c417e407980f213ec804407980f2400c23c8fea80f341d423a8fe880ef489c0a28079006e0634250807680f301dc08b814f080101de03c828101363dbc7c58f8d00ee3d8c16b8099032e1b047c488e5171d026601b828104fa01e404d8f8b00ee02647c68f6f1ec60b5c79b82bb011604140818113023603dc7c3817508f211d488784a31f1105d65bb89831736286c1958709166e07840ba411385020aec00e8f8d1ede0b5c48984cf114e22a42238f848207007401b819081333e347b78f6305ae460c8548217054a134424d822111ca3e2203bc2a104fa0a0401b8099020603d4150801d006e4a3c16780770bc5026607a80370131026e150827d050200dc04d80f5022602669c5809904a9044e04d8281003a00dc1a680f5054200dc089928f059e22f404c85e2822709f41408037020706ec0c080990206044c910878683770a8413e8281003a00dc0fd819183760714050409b80f209f4140833d04de026c8e39345230642a410b82a509a211c4267849b0442136c0c8409b8502026c1af811711790d7e00e8037069b2bd41c8409b850201e419e809b16ee0d6c1ac8b9d1436065c360409b850201e419e827d06be3cfc7dc8f6b069a026c194842716fe1a947da435f850201e419e827d04ca0d7c7a0838f06520e5c36083a1084e0eb21cbc8bd16fe065c3538fb686bf0a0403c833d0d462e3c04dc2810d82065c04d426f9e6a3dec7be8f610d4609bc238821706be1b042518427072d085e10b8348831b4c5c08d4079803a01dc15082bb00f2478c00e8181031a026442b80570879100633a863c872f3cd47bd8f611ee23de423c826e86bf127c3318b7e869b3ec423c84751f2e128c7da433d893e0b4c170809085770f3c150c037040101e60a2807901ea06c413e8281003a00dc09b813f0c160e4412ac181020607ec2f182ce83f70d3c0fd86952109092e22d91e4832b343c1578dc280f301e48d78099030206544c58281003a00dc08b810f028605144898857169204d4029814f067a188c22180b704ea1934169838e80f300748f1807780ee01e20cac1970936026e98b92e8803b022c12a82cd235e082c1da801d032a092c15080490742126c98e86eb07060e1c04d82bb067a2d2445e898b0c4636ca15dcd351ab234b46898d551a7e161419486a3072d0a8602486e3011646bc0ca82550dd61af4125931d076a082c1668383070e0a8419e82bb117a104a150cd351ab234b46a88d131aaa11fc137424b82860b3400e82550b92)))) (q (q (q (ReplayFast.packedGroup 6 0xcc0258442806701ac0ba84c9017e012401984d3099e05d490283db0c7a019c1578b8b182a51046004067937225fc4dd8067259501ae024803307b64efc035800902ea0abc5c58c0f06ce427c60a941f16aa0c245d8406b809200240ba897f136e0d9c84f89bb283e2d54036403380920254210816b02ea0abc019836506aa24b492389a08067012401984cf012a0abc4db842109a201ac4dd40958066133c024816b02ea2e2c04a80b386ca0d545239247179d0256607804909a23054035d3bf213d018615789b0806700749dd8175009205ac8b0938f113e00241d888590066184c304860d282203e416481e703de4c5c035842100c22fd451f83bf0bce2eaa030c061126601b6184898e80d726e40308bf6806701240b581752776227c00488590af245849c782a500d62e2c5fb8bcf17620ad426e83091de60de4019406b809205ac0ba93bb113e002442c81f922c24e3c210806b22ae17a4127827b04fa006c4249253012a0f6419d406b80924eec44f842102d600240ba844300ce02dc106833b04f608d414840678862108c4d7404b80920024034806502d605d48ab85e9049e094443f8849028e007406185e9009207549408165042a429c26484488067041c523401b8782220a004c195006600240ba801b066e435a00dc063003605d43ac9157049a002485e803321ae107c036804b029e0f64a0f404b840e507a00dc0630012006c32c8943151e10bc03380630eb205d42ef8a391062053c1ec40338096018c3ac8009003601ac019406d84a6006a035c063217a1c3c36d817506320aac4de9209125a048416584df115e433c27f81df08ba05743dc809f236d012e0ba80630eb2002400d865901ae018c4a1870f152a1b6c8398121150a0d6c0258a5080671c3c36d80630eb2002400d865902ea26440198943151e2a548398121150a10bca5f403380c642f438786db00c605d40f282ab137a263c904892d02420b2c1ad941a801322840ba85df001200cc0364009803619640048adb064a097a004c01b0cb200241938ab31dde08048bf865301650026035806302ea1d6438b85df0596093441d8293038e06fc0e6800902ea177c0318759059609343ae829280d7018c0ba87590bbe01ac542824d05261d740ba85df00c61d6441d81cd037e071c12682930e2e002610d80090dca264a004c21b04d60bec004406b82ea177c00d865900d62a340aa8eef04ba2a541ad825a84bb1c5c347888a84b7018c4a181e100362a541298bc10f26209c2e28a890982155454542538cb2035a0aac06312861d6400d8a81064e0784a0d835b07b2053c54a406b80c6250c54380af03c205541298a810e9201aa129c01d02ea135c19387170bbe006c32c8eef156616ac329888b2242133c9288a050762007426b832703ae132434e8a8b099e035432080f315120f644f88e97020a0c1200dc17504a6012400d825b053e134c19b8b7c84b7097412d80491286094c00d859d02ea177c3ac85c1048609441268647150a0fa41ad8a8d23ba1e243fb84d325762a3a12dc25d04a6012400d859d02ea177c3ac825b05560aa42e0898f04860944126830d0c8e26841f4835b136a47743c1878f20b242f426784cb05110aa6129867f00920aac00d825302ea177c2ce87130a920fa412e929f053e451c15484d1003a26bc4d983bb136a1c4c0ba85df136229ec283844d209207b45be42a98986195a14fc01d0b3a1c4c2ef854907d2192c8ab82ad0cfe0cca12ec04904b626f41558a9484b7012412981750eb2006c2ef859d10f2191c4e582510b81094e54985cb055626ea0cac049003505d60ca83cf02e9092600e870f0ca106560248194844f100c59d4217803a01240a3854a8417007402481470272152c0ad80a08413007447841cf8c0e25ba0e4c279221907061188200836317749028a2a833b0124119417d803a09642c7823506de16548e9881722fe421c23185f7096e461c19986e882f308d48b9416b836613d20afc24d058d044621284311839039e2ee82172235033615792188193133c5fb40bb849a0d240e38416813b3eb42ad84d8803f093405d834f02be07e400f82110669024e7bb817d022101ae2648a8a8087177c222402184a6112200ecd050086032400e8021263a073c0498c8d009233141c3838325ce36840d9820b02f235dc6d780cd0b62358c988806b1b662b8c17182b681270e0c0e7832a8043039c68d82830706022c1da81b1013a0f6200ec0c90086082c0108383038207241c283871a6a344c9738d3f003a1dac12e825b1aaa31fc2bc801904f20b44696809305de34c4158819d02d627e2049c27907060e14561835906b6076200ec38707064b9c69f8d35041600841328209003a31fc0158073058a05a4049872b0e621d9c3d48809261a05e46968d311aaa0bbc16985b107c6443415e84d71ab212546a542099a6a0e0c1ec82a9013a01ec15441cf870e012416681948193090c02180c9003a0a0c913416b857632ea064c179039e07049dd814c808700841028043019205e4024816b044646e402341b182f234540668d1682d705e40e781c1070e06c411f814c81cf01241c38866819b00841c28387044e0bbc4cd8223053e2502064c04319760d4c0108205070a0324024816b01ce34b40bc8d3127760b541778c49008e0cf4066897a81cf) (ReplayFast.packedGroup 6 0x13241e383cb0ae6044c26984cf01aa13241e58a7f0aea0f1c09d830703ce159c36d920d00a2025420891d508ce02261fe806d89a6133c024826b019e0322034c1e70ace1b6c02884c9099e053444f9161024e511c9e393c90ae615d41f580fb09f243a2028c4c909a6133c06a81e70092050c0a28115022e18f402881c7030a06040ad81590306057443e815500d2474c023806d0ace1b74230820710ea0fb4144406da3a6060c0ae815b030a035431e8563044e110c204824f0132118410383952052409c80a847300dd01a6028818302b6045c0a184d3099e015606a805480a3045408784c903ce06fc09a820d00a1015631e8461040e0d12028c143022e01442ad810c80a3079c26480690ae6045408781bf0c5e012409a8117028a050c09b84cf00da110c2b180470bb2015402880f90112215c0b281a31b96092c4f2815080db01a4269920d073901a602484cf0992043c08a81bf00d204d406a84d3022e01b4906863d00121184174809b1f59043600488b080db01240878115037e01b43178135022e05140a181e70886011c02a81d5021a4762036c049028605140878115022e06fc0f385750c5e04d409b806d0886158c02380f906020b0c2fa815080db134c9068b2080d30a5c1158579050d0196034806500d909ae5fc8bf704e626c208bc117007d083602b83c6817b02f45c1411181661a3c10640e181c21c3c124409b82220f5a00ec01d0135064600e819084bb00741c84241803a090212bc01d04ad096e00e83f483d300740f440fb803a03ea129c01d0951054e00e8152814b00740524251803a0daa050c01d0141016e00e805a81cb00740724229803a08a2127c01d1695093600e8a7a849300745024089803a0222121c01d11fd08de00e88dc843700743334213803a290a108c01d1465083e00e88be832700740c9420d803a0fba0fdc01d1339077e00e892683af007450f41d5803a2ab20dfc01d122506ee00e88ee832b00741e44175803a1f2202ac01d00a9015e00e805682d700743aa4165803a1bea0a4c01d0291055600e85f082a300743614133803a1a1a090c01d0ba5047e00e85b4820f00742cc40f9803a1532078c01d0a7903a600e851081af007428140bf803a0a7205dc01d01e102ce00e81d6812b00740ea4067803a043c08a818509c1018600e86e8809707ec4e440338cee0dea004c04b001201240b540098096002200fc2ad066d006600680188013047c0198049060e03a4227809500121e4c3b9801f07b6019c0598061017d02ce08f80330092113c00f83db00ce025400487930ee603a4183898f00c30184173401f829e007a04ac175003e01241aa836707b6491c0594009803e00cc024830720b2002406a809503c226da004c009006603a40ba811f00920c1c0dd839303c226ec1ed89b90842263c18580f9134102ce05982af134102565ec9059181d018600f817505660ad406b83730175007e024804b012a018434f801f089d018601980090646012c04a83db020e0abc07480bf089e30541858061179d041e025844f01d20f6c01980950012263c19189bb061601844d040d781ae268207cc23103f2057a030c0f91426007c0338175001209348ab803301f2041c03084430d3e05d414281b30242135c2859053095614da030c01f006605d48ab869f20d20514267806082433d7c3a1904e820f08c416040678c3e019c15789ba80c311840308107004503e60198175049a00241188292818f007413b401f801205d407c80c706ea1a4400f40c7809203e408f8121018e00240ba83d917a226840ee870517820abc3c98bcf104e177c538824910f6107c31f865d0c2e188444290d3179214ac5e640f9818e2f4c07c804907b503e60ba824d0012434411b803281af0abc5e740c78012035c063813301f2168c05f8049131d04ce0048175009203a44c78bb3017e177c124863f0be504861838032818f047c0ee830900920ad41ae815102ea0a140d98121018e26ec32193d317824b3457e81b70f2e1e3c10286cf0d121efc3c19285136a0cb44d782430e860ffc8688293083e41a416085ee818f05441ae8121056a05d414281b3018e04cc3cb878f05ea1efc3c181b7065a4a4419882430e861b34367915705e60814868829305220b040e382af18122fac501906907fd04ce15a815106ba048487b8605178230442648c0282430ad43bc87770f0a1e3c19886c50725047e01983230011035e00480d718320c8c01940f980120c7c01940d783ba0d740a88705062a0e4c3c9878f0ef61e0c06b8bb501d3002418e803281af05d415a92cd065a0814121804921a20f6a05fc2af1761025652382af125901b600e81e711d901ae0f0941b01d215545d640338066012e1e78008806701240b5800902ea07e41b78033003300641d14033809600cc0a1804908860dbc0ba800902d601ac42b8855235e00240fc817502be02dc8a383d9023e09ec13a406b83f2005421e801b167a50f2030c06117ed019e9fd8b8a809700cc0a1801d006605d4024816b22ae093c00492850422215c8f1820f10aa084c12880c30bd200fc0258449277e481420c81331226132c1d285c7274627d42d789b080970074942821122ae093c42a8857018607bc0fc8546806701240b5800902ea01ac0f780330886455c127804b029a07e4424404b8092)) (q (ReplayFast.packedGroup 6 0xa8c4f1409981ee4f6a033c0670f1a14549b2878a80cf00ac3e0405b80aa016c04f802b0f8203a402a805b00ce027c0158581075e1e8c3f38dd10f3a1c6c04c8057020e377404dc3d1017a31940ce8d08813300ac2c083af0f461f9c6e8809b0a7e02646f5409f9a0a03e204cc4870ab62fd2033c47100aa016c2c0808b0a8a4e3404f809900ce03fc6e285fd08fa332c0898dbd0e7e42646b4827901ea4f6c6cb41138ab60cdc20384eb037d03fe2a281071b7a42640d98d3a80cf027c04c805500b616042a2802b0f821214074810700ce334c84c81b3197903a60048d4c817b15142a1934c80cf02642ad833708e203dc033803d0235026604c80e8813f0264074855b00aa18742a1853f17fe132c608409988e2015423f8475090602646e291af19b1026602d80550d4202641d885430a7e36e466584b126922ffc0ff8c0481331a842a285410a7e0ec466580f7017a146c3f1871b0f5202641f08dbc813303dc04f8098817b00f49c1409f808a15142a183bd0b1233ec1b785f50bee08a2039c0730a8a150404f405b80b634146e6409fa00a02f202dc0550b0a016c6f081131bfa12c402b8ded0136027c238847f19ba454c702882f0aea139c09f81d680af12c420183c70b6e03fc2b280568227016c6f080550b0a11e404d8ce31bda1eac03887a30fea381202dc0550b0a0f446348049022637f423c809b19c637b43d5805b0f461fd4702855b1ace112401080610bee03c4610411387a231a402a8585022e38142ad8487024e121408941278a8214fc04d8c2909c637b208bc0550a8214fc3fa847f0f461f9c28b816f0227050c66e41078a8214fc271855b180d03ee24d812101ca380425984e5016503e60048d3a81d300246a940e180121f72064c1b3190102f62a0853f20ad028e38386a90f1a161404fc485013502762a0853f0fea11fc4e0409b87be1ecc9eb40998286316a044c14318c90206258822680df101c0df406b88fe121466d406987ba425c116405b8102090202ac0091ab5007e292801e80a3038431e404d9a0a01ac028808900aa10dc034805b00de02ac094855b009a0324032404d80d60144044856300aa10dc034805b00de02ac04f855b042e080c1058187009a074c8bd86ed277101be269831d0b59016e034806b0112015421b804903ce133c2648563013602642ad805109a603540cf908f0c7a0c1402d933f277201bc0288049015608cc8bd405b80a2022402481e7099e13242b1809b01320354269855b0c7a0c140cf81c700d204a402a843700b6418420e806f0156019439740698112015421b804903ce133c26485630136026402884d301aa18f4182806880d7035402880890ab601ac0d281e715d2067a035c08900aa10dc269943d00aa012402d8ab10145015602480e90112110c02a84d300d645fc85a406b80921324044856303ce133c04d809900a203540f480fb099e0224024844300aa03a43ff84c909a603544858bf900d626c202ac0890ab6026c02881e70092133c26485630132134c06a8055033e056c07c8307029618f404e84bb017a03ee1d88304813b0354028808903ce012426784d30c7a13242b1809b013202746828304813b133c07c814b00a202242ad81e701360fec02481f10092079c26784c90112158c04d8099083e134c06a80fb013a017c53b8a9b153a510454b409d8c7a27344e9866f013903ee31e84611c9503e602880890ab601549e381e7033e03a404d8049099e13242b1809900b6134c06a916124ca019431e83050c7a11847388a8917f22e0c18b8ff880ab03a4044855b013601440f383fb0092133c26485630132134c06a83b701f207140ad818700aa019431e830501a207c43194055899e0edc07c818702b6016c269805481f303a4044805103ce012422181bb0292050402340e980a202242ad81e7038e067c0e6804901d200e410440e980a202242ad81e7038e067c064c281120502660aa824d081a110c2ef809881370224028855b21821f3c06a80c90ab6158c26484cf0092026a064c0890ab6014486082810f9d026e78a837d168e4b0c8e7940f0425022604d808909a608fc2d6409b899e0ec402d810c8133189c197846881130224906805b26ca0432044c05b09a6133c09c814b047e499438b85f905e200244c8816080df0c1c036406980de01b202dc1e70992084403484c90a46079c06a855d00a2134c0e2815b046e002c027814d00b6094418e820080b701440e281e700d2157426480d50a46056c11b804f029a002c24b855b0112071c267805b0766002418384d3099e01b431e82fe811308341e2810702b64482034c4c903ce01a404481c708160832044c05103ce0224465819e811301a42b184c901aa056c0ae8089078a4484083408980a207140f380690ac6132406a815b02ba08dc027814d060e133c005876902aa134c21b808900d2158c26480d502b6057411b83c3081201440e281e7009e053418384cf00161da40aa91d309a615fc0fd80e907fa0a9c05e4069899e01a41d8809880d3014426481e7009201a409c804f19ea4d1c2b98113033e068401782810411026618381e70ace1b7c90684c900a2134c26780d50132015c029815d02aa026c853907d01132334044409b899e026402984c903ce015c0ae8155060e483402884d301aa0f1453f80888133) (ReplayFast.packedGroup 6 0x30fc9de8cb280d3000401a809f19b611cc66c80558c0e11c492b404180d200d4003809f0a8214fc0208deb19a605bc24085170fce1e8c89a8dec808301a401a8007013e00ac035804100a901ae0348035013e11c40388cdb08e63364034805b01c201ac000407188e201a402d80e1013e0004240847b1bf601ae03584c9164501ae303856303d219d4501868f06d204cc259812c80d301ac02dc5410a7e301c03480e100020bf4034805b01c20004038848f09ca099c03e853f0a8601bc5ff407180ea151429f8be90a862ffc02d9079083a071c1a5807080eb14fc2a28be900d2038400084e309d2101420180bf00e314fc608854317fe4acc5d780090002185c36a81af061e31ea037c4b3016501a602d853f148a00d400380091aa605bc65e405b806a150429f805b2182301a02dcf9f0a4e14a407081e9000100d603a807100de00d4070807700b646f4034807d80920082034c1c70a8a14fc5f480010c0e4b7c20e405b80de14fc038803500ee473c5e6805b17ea041400086170da206d40d786cb182601a400080750c0e016c037853f0a8a2fa407b915300e2057403e4077800201d4303805b22a603dc03785450a7e2fa403884e700ee14ec03ec175022a04d203bc07500e2139c037853f0a8a2fa400080e10d6203ec20681be80eb016c038806f006a041407080010a8a14fc2af8be917ea01d403b86ab09fa071c17e9079083901de082803500de01c429f805b17ea01d42a28be90abe0384000853b05fa04c203acb950a7e2f3400086170da206d40d786cb2672020c609806980d22912038c5410a7e301c037c00109422ff4070804d006a00042ad84c925e64ce408280010c2e1b440da81af0d96150c9798bf1187230145ca850d292900d6037807101c201d420184650012000430b80350dae1b5436585430992134c6008c03141e2cca03ac9d700e101ce026909c80e3151429f8be901c2101c0008071092a13c40df407181c2100c2af8f9f07ce09fc037805b01c200040e290b303d101be070855b01c2000425284eb00de038419b806b8ab60382034c3612929016e250800080ab337470280731bd9011623b9018807f17dc05f80f10b5500de30080ef08ad00be2a0853f090200b42c189c2800f002464040019a0a001c02a8001009200bc01b8c951b8e120c03b8cca806f00bc0248001000e015423f806b00ee3292017c001007e00dc013805500b60f443e1804519c60154034802f0012355a034c0e11c0a37ec02080811bd5016e01f8037004e01542c2879d075d011602a8ddd005e378201fc0490002001c02a85410a7e32546e68dc70d423efc6de807d007e1f8c022403f800e325402a8dcd0002371c7df8dbd00fa1a8402485410a7e00fc022c51902d2510a01fc007192a01243f4881d00ee01543e18ce31b8a1c6c0708dcd0002371c7df8dbd006e332c01f80811b7100fe2a28543008a0ef42c3856d106e18941718659054235f201bc0490002038400380550a8214fc01b8c951b9a371c62d86a1007e3efc6de807d114a0e7c6dc81690a321f8c38d80bd046633ea01fc03718b600046e38055090632b201bc00100aa00dc23f808900d500de00080372776319201bc055006e00b401793bb18d100de024803700ee002465e403780aa012400080071952329461e847f0a2a374401b87e3005a1c6c1198c79017a0f92017c585005d00de02a8585000e32a4652802f89ee3742000c0f9000200bc01b803e805f0004070802f00d201c402d8c3f07a2333a02dc0e10116156c02a848500b601d41e88c690f82318a03ac0e100e201546f087c1013101a6000802f011603842ad805500d201d462f8cd307a212146ea809d0f8237a204ec5430a7e121c2588c2680eb022c2a1853f00821f045ff8485187e33641e884b880d300bc07081ed19ba37b463483d11bc2102c2c794470486012402a854119fa4b8c6fe84550f8e1ed403a807b1a4d00be070802f01b24bb4033814b0bda04e40a380a5014209940cd809d00d236346ab83891b6102766c08da30712350204cc0e10ab601546678ddb1bc2121402d80411ba9022e013802d187d019e06c839f0322013420383368003001c64a800118e6001c654802d00aa12140208c9901c2156c02d87c11941016e2a0853f090e138c6144041a6d60f72000c0071952038402a85410082328423c8ce3000232640a18c3d07a201c464b4041800e124404c805b0082326202dc007191e124407085410a7e138c1a38d7b1bc64cfc63e80c5190a0484194856117b5010602a80071952323c35185410a7e16c41ee87a9100201045f98bfb09da2fd2020c007195201542388479194203dc9ed8c8f0192443201fc19704b9001e02d80550d92019c34280070f161a8404e878d00821f84249803e80831a8404e878d0a7e120c28e87e7100a4c24399808b05ca010413d84ae8117120c03986a90d4214fc28e87e7100a4c2439980870b7e1fa440e816f0052160441b82690ade1cdc41a81c904ca4cec257400780b6015436480670d0a121c003808b07621e32045c0670d0a121c04585410a8614fc1d484850146138c61284c91851001e02d80550d92019c34284870b0215142a087e101ee026401e84af04f21a8c84c86a909c635ec45a873709620b6c00387330b9e0eac90285dd01ba2d643ee80491862))) (q (q (ReplayFast.packedGroup 6 0x3eaa01ec2b11eee00f416b80a6805f01ac7d68fa7005e3bac01e80a31f2211e41588fab04de3a8489a879d0ece0294053cf67040248cc1e780a0814b0ac47bb842924663c92051c02f235e3baa017c06b0762026a014c1451dd629ac017802880d74eec1d8806b116102867bb93bb1162027c7c8858f086a01a403b81a71c8a3eb432c867b1f4e026c013858508f217f4775803d244e03d4947908504ca0e9c193815f0af202a42f58fa307f2028431482e110523e1413d8f3a81433e443d2881c813f22c443b81ea80533a840148679039e3e9c076809f1f5211dc9c48fa91d423e447d58813094e01543ce8f3b000a140431b8fa3186e3c0204fc1cf1f4e19e424c81f325ba449c7b38f85000a0b6450d847b07623e42017cea1020a00bc0b68fa925ba3e1204dcf911f4e4eec7228fad0b0a026c458809d8b1e01da04dc6590cfe1bd47bb4071804a08d479240259ece0b54075822505de08fc72283cf004a01c439c878102160c6c238865907622b42018c0310235026627983570b7501462c8821b00a100be0178ea0812715cc03b403b80760baa045c1530d360542044d12101e1020e0788076808319ec3358040810310c460a407b800a14c203bc5ab079e169203ac69900c101c63a787670ae24a6a035c58f00d1006600c8dde80d34bec1e78c6c80cf0024770403f879e00fa032d12304bd015e0e3811c807700ec1ea8b0880ab016c382805500ae29043208009009224b40f08b0480ab015402d405780ae016c2648a4500122bac451818f00c624b202dc065148e016c5248049125a019c0348b5512ca281a034ca2900b601945238049125a10cc0f1854f1492132c52081230c8a112495d883f1f1e28f41dc9205223a281a033c9f100ce0c4c50b406780ca291c1fb805a80cb019451e85dd00c624b402d8a49001210bc45181ad07b20f3c14d89f10c960c34514406580ca168c524406580c624b402d89f10e16002402f909080b729242698a4480af132c5248055862a285a027c3710c6d01161e88ee68087107483089f6808302cc1f4820e807740dc81783d31ce500de29593c0806b091405b402f82de3baa016c43b043d00ae20483c4800b0014015400180021d3200dc6b30d5a02ca002c14f225600140a792271cc600ba002c14f000a035429786b70d62006c27f81e7244e494c38f81a9234205640328897196e0c1c118811f27ba029c13690ff15b9006e0a7912a800b053c9138037003614bc0248005006a508401683b101aa44e49df80931f5a0b8c7754037803600dc1a98049000a00d4a1084ff01aa229c05c4037805a4dcc0584035805607d400dd227005a00dc0154005806a079c002802b06f207e4097801b02ae48ea01ac02b005a00143608035006f44ac01740358306043c08a862f037d00be0f3819f278e071c0329160800b00bc928802f006a10640a780050a5e012406a869f02d241a41d8803700123e8c7c28f911f563a8413c81d8806f00e478a807b0c5e037414a40358a524eb48ab8846805f00140158049227221ec8b5400580920354017804303be1abc35a852901aa0cdc8ab9285055a085425e8004805f1ad40cc837706f20d4c27f802d0092035486b914120d2002405c8fad1dd60b8c7bb402d847a00ae0a781fc800f45fc11d4005851e064c35c400390f20182000c001000a000c01d80f880070ea400180010b1e19d42d2822318d9000e0008003000a1a0c8d686751b72378489880351b3a333c0158ddd0932156c0f481730abe0f3c003812b073a09fa015c6a7005d001e000848b0c0e156c0f686ab0d62001c26a40038006000424592d68007000c074400790c601ba001c005235a000c00380351995001e003800320321f1438e80bd19f6000433a9234800f000c2388035000e00043c6800508ee371c12a8d97005635a4304802d0ab6000430485430a7e18e42658b9e805b000416f8cb71af900ae00180010f1a00142388035000e11dc6e382551b2e03b416c8601006e1f2c3b682bf0652074468f4007800a0edc6654003800611cc23d8471000e00dc3e2871d0059001e1e8802d0f5a1ed40008007040a00ac61f88ad189900ae00281430fc2336c0338cdd07ba334a003c00100564ef465988ad19d9000e001879d0e361f0c80c802c800700042a08543000e40642298451000617ec1e8804104e230fa020c14310263372003c7c50e3a001c016c0bd000200b49de8143196500b605e83d1005731149198c3e800f1f1438e80bd07a20ea40008007188a19d42c8917f04461692003c02d0f8a1c7405e80050472204c686400581c2016c2ad8055000e027c2a0853f009e0014015816f0a2e1f8c3f387c30f46011489a804101c2378402b8dfc8057016c0708563008200d40008ccf080619d42c7840f0b4a16ac26084b70bea096a002c007013e00d4000800519ba44d4035879c800b001c04f802b0a8a15042a1853f02de145c3f187eb0fce1c6c39e87a327ae15a41de80050211013e02a809f000e01a40278ddd01361c6c3ce8070809f038402d856300820004201804f13ba4d1c5938195023e130460d868f0c6901a601a8cdb00aa027c003800100d2073c6fd90190f561e8c038d1351c0901a60008c65013e0ea433a825f044616942c783d11bb9015604f8069090211ec6fd8055000101ae38d83d1017a) (ReplayFast.packedGroup 6 0x3941744029971a2e145c5800900e6158c299841f0052185c0e1925d04321bf41e58b03018617a402b80948053107c2b1800917162e145c68b670246012400b855b00510126320844b01ca12b42e880990fa500ae26784d3012e01340f781430992009c26784d3009e04dc01580490ab646bc1a9801700aa14cc0ee841f164248d4942807900d605dc0c64049a51e46bc1ec80491242040400782d7068900ae02a855b235e00ac02e40498092094a015c05500e6156c8d7802b00ca0dd49134065802e469c2308a0914be144c054402b8ac60f2c01580491172165c19f405d802e059c9a48365112a0c540078c0b0a12038a027c4d3009d00ee2308380804f133c03991af09a6050c2648027002e017404b803a80bb022c310808100b900ee970803a80730ba400b4037811e1d1405c847d08ea0282018c4cd002d00be250802e8023004400b402f8c7a1c3c01b813d006202ec0178248806f091c84e81c3079e00dc10f4021a1ae087200ed3bb00c900560de801c800f002403b8005809a00fc2ee867f0072029c00285290a4e18f41e78009000e009c03683b1002a22ec20a4007809a00e4003867f000a0f3c0c581e7064a221c01f852709aa14a42ee8407081604c42fb806e800b013401c807b1cc6001c1b980390a5e19fc00285f701120a82002c04d007e19fc01c80050a621314049802101cd001e04d8321000d026e33f83cf064900e61e780390f62029c0f393c7079e0c84559829901b502664088b3280b307740f280588117016c2188b8a80f3243c8a98078808b386c0228ee481070f3c882405983c2016203bc04d00950056238801505fd012602480b2806b012401a406d80920a2a034c04912d5019e02493be80c701244db405d809226ea02dc04912fd0166024893480a70f3c535404b80924efc029403f809600fa01cc0390715014611880bc809f024c0bc8b60807f0cdc01340378bbe0142019c31107e100b610292851669006e16e82e305ae3b7a008c09900cd003e024801b0022003c26780b6801f19d400740118cea0044224800f800e003a008c0a5005a003e0348591007d002e2ea8b32800700442c88003001e01dc2ec803280070f3c008917f079e002400885910006018c43c88e100c2177c4b1804f004a002c3b485dd006d013e1e789c50b2a22c201fd3bb2712011a019c879017d00869d18ac102910046008867f00061c3c2fc85db00ed0046001870f0bf217642ed800f273e4eec9b28046801f004403b4003801e0f3c0018438801f008400185f5079e0c940948093079e0804150800f0205008600183cf22fd000e2fa8002802f008400b803317f22e0c18a806c8067134c010c03f002f0f3c00b8009006600fc031804f004a00840018bfb0cb2027c068836d00ba016a01fcbf500122fdc216803e8067134c00bca8900122fe400b806313620164012805f01062fd421b8be3015e00cc06f408380c626c438181e30ab21fec3cc89c680b3005c03189b1294e005c450804f80c60a2a00bc01717ee01240674017809226c4027804d00aa076c0048bf917ee1c045448033002e10ac2ea8be316624a14102805f045d013e5fb8bf5009226c401987da807f01640124031814e00c2019ca8906322fe2003c03301260f3c0034033879e2acc731838b003e29ac150800f0e2e03c446882ce803f19fc1e78a6b006607dc89682b12776007c731806301262acc150858f007e08ec07e9253004e2d7413a403f85421634049838b001a0f3c53581f71cc617dc141808304c60d0c0924033803e398c1e785df0cfe00cc2fb809307160a84535800f1c46020c2c68283011608ea019c67f0066032c15040338096009a016c033003f398c3dd83cf156600fc049870f000a00b43cd888d0d820e2c12c8a6b001a007c8b3402d9a0a0024016403f809e0982016c02d007e1c3c35f92410cee018c34883cf1566388c0028325262e1b8201fc70f0cee1aac041402d80661c3c33b802d0d5a020a016c245005a17d404d86e5007d026e00280d704ae026a016c38b00161c3c1e7867711b64a0c928804f01ae00b4304823a80670f3c019406f96b601ba05ec1c100160bda00dc67500d246942c6858b003502e63ea8735095a06dc0d580d28167102c22140b19a0a011a053c0a7220901c60388302815308841848315178d029e1e7804d00921124052d3bf004d0196731806481470f3c0d8402b8b2600aa00ec48b003900be031802e814306cc04781db21d9027e0048b3e803b073400e409b82e2015201fc5f5007d01c68bd864f26ed01ae5dd89eb1719014e2248024807b177c2ed85dd031221c201ac41f277e446c9e0402f8bbe17741974029a35e0ba2013c009004b0094013802f0052121c258934909ce4b8c02981be805300a47c893bb0edd00960138489004900be0138489006a0096775802f079e08d411e8f251eee02840124035a77600bc1e791af1f22009c2468fa905620dbc01a8f771e4a3eb423f803d013e02847b382ef16d500562c784b125c60f1400a914b0c1e2acc08c8060805f00a401393bb11620e9412c8047158d00a62448027a77600bc0138fad093a19d4014825f005e009c7d684a11dd600a47bb849d046a0f3c05080708053009c7d6823d0051009e7d385fd0c2e00bc9dd8e451a0a3e44013809b1dd6126c7d4803d0e42)) (q (ReplayFast.packedGroup 5 0x34008800100b6002c15784c9002605ec50c836d019a1b1c3c886cf1036072c2678b908027016c5c98a1d06da1d7a000c00b00b60034157800500022e640bd84c91745002e0028001171e0034384805b055e00440058b370f261e54413881116661b4c00986591dd2196a005c36d00b600341578011000a00040268363117a49c4439800b101e209c2648a1d0aa2133c5664013802e133c002c05b001a0abc00240118862016a000c0010ab6003c0138d050e22132426780170d7203cc1fe400183de1c442b385210ffa134c26480271a0a005c004801105da000459040118002025a006c0011715001e0038011001a006a008d3bb000e003420d8011008a0b8c3a9401180020dbc04e887703d6058c0d3806105fe004401280010062019a008c001081214ca006c0010671001e68293bb000e00045638380800f00049dd8e4b1a0a3e64011823d046a3df416a809107aa00941c0809d0a6621dc204867b0cd60c0c03a816a800b0004025400380120004013804a80034eec0018001000a001c389859d09a600fc2ee801f0cda264c1bf400780020f3c8968009000e228401384c9099e329c05a801702fe22c2003c001000a0c1c003809d006a0062000c001277602c40068007007e01f40be83cf008500069dd8d05001a0f3c2ad85650026133c00080170022053400a890e8027134c0148990801b001c1e7800d018200fc38b93bb00520082006d3bb0161001e9dd800d0162001c0098403079e118c041908723a6104400693bb230e49444509283005a3c02009c3cf000e00340518d05080e16449dd85dd0026461c043801c8027001c6828591001a4eec2ee83cf23b2004c00ec04104bd006602c83cf00120e34547806300be00aa006c3cf001e00642fb8d050cfe0074150838b056203c4006808d116e00246b384ef0071006600381b91a0a4eec04e810c800f0f3c01780330b9e00640288a4b007a07f40298283000e1d741bf82f90e1e044200cc3cf03fa006401b8069040100de01783cf006600dc43883f30d2e031c0494037805e02140a4402f8b9e0f3c68293bb008e00f4919875d015600fa016d205074a01fc8b084c5154900ae004803f079e3044547806300561c14056802d045d00ae0048c1101be018a014c1ef02520534013c1450003050c02684c90002134c68280b123a6133c0178009000600ea000c4cf004e156c2b1813709a6107c26481ef009a002402a80170056016c5c58b85171a1c043208029012e012458180ad0c92175437e828d102a20340008461040a1cd401b86810d7a01c41ba8abc8093009c29984cf09a6132404b80170012156c2b191af0bd2) (ReplayFast.packedGroup 0 0x480010006003c6828006800300142bb8005009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28653 : (runProg 6 (evenMask 217) (s28653,get4 s28653 0) p28653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h76 h82 h88 h90 h96 h100 h102 h108 h116 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28653 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,Z7672,(R u1 Z4 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5088 u90 90),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z2002,(R (R Z5804 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u49 Z2932 49),Z6671,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4208,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1119 82),(R (R Z5238 u38 38) u102 102),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2154,(R Z6047 u88 88),Z2154,Z2154⟩,⟨Z3124,(R Z6887 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4644,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R Z5419 u90 90),Z1390,Z1390⟩,⟨Z2349,Z6264,Z2349,Z2349⟩,⟨(R u63 Z3269 63),Z7112,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R Z4818 u90 90),Z702,Z702⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5551 u38 38) u90 90) u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),Z6463,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3581,(R Z7513 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7716 u118 118),Z35⟩,⟨(R Z967 u81 81),(R Z5111 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u36 Z2035 36),Z5828,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2981,Z6741,Z2981,Z2981⟩⟩,⟨⟨(R Z295 u102 102),(R Z4316 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 Z1191 32),Z5309,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2178 108),Z6079,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3194,(R Z6952 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z530 15),Z4732,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1430 76),Z5446,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2377,Z6320,Z2377,Z2377⟩,⟨Z3324,(R Z7310 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z720,(R (R Z4840 u38 38) u102 102),Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5574 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2682 116),Z6502,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3635,(R Z7538 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3882,Z7775,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u116 Z1016 116),(R (R Z5159 u38 38) u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5960,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3024 63),(R Z6796 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,(R Z5339 u90 90),Z1273,Z1273⟩,⟨(R u108 Z2269 108),Z6122,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3228 u118 118),Z6995,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u76 Z605 76),Z4771,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1490,Z5485,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,(R Z7410 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),Z4877,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,Z5645,Z1809,Z1809⟩,⟨(R Z2750 u118 118),Z6544,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3690,Z7577,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4036,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1074 u81 81),Z5205,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2122,Z6004,Z2122,Z2122⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6827 u118 118),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z402 u88 88),Z4504,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1301,(R (R Z5388 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2319,Z6166,Z2319,Z2319⟩,⟨(R u127 Z3251 127),(R Z7083 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4798,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5506,Z1510,Z1510⟩,⟨Z2494,Z6404,Z2494,Z2494⟩,⟨Z3538,(R Z7489 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4896,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1894 u38 38),Z5706,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6595 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3741,(R Z7641 u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,Z7684,(R u1 Z18 1)⟩,⟨Z938,Z5094,Z938,Z938⟩,⟨Z2009,(R (R Z5808 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u113 Z2947 113),(R Z6710 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,Z4232,Z244,Z244⟩,⟨Z1133,(R (R Z5278 u38 38) u102 102),Z1133,Z1133⟩,⟨(R u108 Z2164 108),Z6054,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3140 63),Z6900,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4680,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u32 Z1395 32),(R Z5425 u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2355,Z6279,Z2355,Z2355⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7131,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z706,(R Z4822 u90 90),Z706,Z706⟩,⟨(R u32 Z1617 32),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2610 49),Z6478,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R Z7518 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7729,(R u1 Z40 1)⟩,⟨Z976,(R (R Z5118 u38 38) u102 102),Z976,Z976⟩,⟨Z2039,Z5843,Z2039,Z2039⟩,⟨Z2989,Z6766,Z2989,Z2989⟩⟩,⟨⟨(R Z299 u102 102),Z4340,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u32 Z1197 32),Z5315,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2187,(R Z6095 u118 118),Z2187,Z2187⟩,⟨Z3200,Z6971,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4755,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,Z5451,Z1452,Z1452⟩,⟨Z2384,Z6346,Z2384,Z2384⟩,⟨Z3353,Z7331,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z726 15),Z4845,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5596,Z1712,Z1712⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),Z6510,(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,⟨Z3642,(R Z7548 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3980,Z7783,(R u65 Z115 65)⟩,⟨Z1046,(R (R Z5163 u38 38) u102 102),Z1046,Z1046⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5974 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z3049 127),(R (R Z6804 u88 88) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,(R Z4408 u90 90),Z364,Z364⟩,⟨(R (R Z1282 u81 81) u90 90),Z5348,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6130,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3234 63),(R Z7007 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4782,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1494,Z5491,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6376 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7427,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),Z4882,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R (R Z5673 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2776 u38 38),Z6556,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3703,Z7587,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4132,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨Z2131,(R Z6023 u118 118),Z2131,Z2131⟩,⟨(R u108 Z3100 108),Z6832,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z406,(R (R Z4595 u38 38) u102 102),Z406,Z406⟩,⟨(R Z1312 u18 18),Z5394,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2329,(R Z6238 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3255 127),(R Z7087 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R (R Z4804 u38 38) u102 102),Z671,Z671⟩,⟨(R u32 Z1514 32),(R Z5513 u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2509 49),Z6411,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3557,(R Z7497 u88 88),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z786 79),Z4900,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,(R (R Z5792 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2852 127),Z6607,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3747,Z7646,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7693,(R u65 Z23 65)⟩,⟨Z949,Z5100,Z949,Z949⟩,⟨Z2016,(R (R Z5812 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z6720,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4256,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z5282 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2169,Z6060,Z2169,Z2169⟩,⟨(R u127 Z3154 127),Z6934,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4696,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1403,Z5431,Z1403,Z1403⟩,⟨Z2364,Z6292,Z2364,Z2364⟩,⟨(R u127 Z3293 127),Z7151,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z712,Z4830,Z712,Z712⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5559 u90 90),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6490,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3615,(R Z7524 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7747,(R u65 Z63 65)⟩,⟨(R u82 Z998 82),Z5130,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u36 Z2049 36),Z5867,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2997,Z6772,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),Z4353,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1205,Z5321,Z1205,Z1205⟩,⟨(R u108 Z2217 108),Z6106,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3215,Z6975,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z555 79),Z4761,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1470 u31 31),(R (R Z5474 u38 38) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2395 u102 102),(R Z6354 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3380,Z7342,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4869 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5622 u38 38) u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2706 49),(R Z6527 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3656,(R (R Z7555 u88 88) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3996 u90 90),Z7814,(R u65 Z126 65)⟩,⟨Z1053,Z5193,Z1053,Z1053⟩,⟨Z2104,Z5982,Z2104,Z2104⟩,⟨(R u127 Z3061 127),Z6817,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z372,(R (R Z4436 u38 38) u102 102),Z372,Z372⟩,⟨(R Z1287 u81 81),Z5356,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6136,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u63 Z3239 63),(R Z7020 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4787,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z5497,Z1499,Z1499⟩,⟨(R Z2475 u44 44),(R Z6386 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3500,Z7433,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),Z4886,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1822 36),(R (R Z5678 u38 38) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2806,Z6567,Z2806,Z2806⟩,⟨Z3719,Z7617,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4168,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,Z5219,Z1086,Z1086⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R u116 Z3108 116),Z6842,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4608 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1362 u31 31),Z5401,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2339,Z6246,Z2339,Z2339⟩,⟨(R u127 Z3259 127),(R Z7094 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z690,Z4808,Z690,Z690⟩,⟨Z1519,(R Z5518 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,(R Z7502 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5064 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),(R (R Z5796 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2883,Z6628,Z2883,Z2883⟩,⟨Z3759,Z7653,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,Z7699,(R u65 Z28 65)⟩,⟨Z960,(R Z5107 u90 90),Z960,Z960⟩,⟨Z2027,(R (R Z5816 u38 38) u102 102),Z2027,Z2027⟩,⟨Z2968,Z6732,Z2968,Z2968⟩⟩,⟨⟨Z281,Z4300,Z281,Z281⟩,⟨Z1181,Z5294,Z1181,Z1181⟩,⟨(R u108 Z2174 108),Z6071,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3165 127),(R Z6947 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4716,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u32 Z1412 32),Z5439,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2371,Z6304,Z2371,Z2371⟩,⟨Z3317,Z7169,Z3317,Z3317⟩⟩,⟨⟨Z716,Z4834,Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5565 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6496,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,(R Z7530 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3876,Z7755,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u116 Z1006 116),Z5135,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2065,Z5939,Z2065,Z2065⟩,⟨(R (R Z3015 u90 90) u114 114),Z6786,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z335 79),Z4364,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1241,Z5326,Z1241,Z1241⟩,⟨(R u108 Z2224 108),Z6112,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3224 u118 118),Z6985,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4767,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1480,(R (R Z5479 u38 38) u102 102),Z1480,Z1480⟩,⟨(R Z2399 u102 102),(R Z6362 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3412,(R Z7401 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4873 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6535,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,(R (R Z7566 u88 88) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,(R (R Z5199 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2110,Z5990,Z2110,Z2110⟩,⟨Z3071,Z6821,Z3071,Z3071⟩⟩,⟨⟨Z392,Z4464,Z392,Z392⟩,⟨Z1294,(R (R Z5384 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2300,Z6147,Z2300,Z2300⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7054 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4793,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1503 32),Z5502,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2479 u44 44),(R Z6398 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3519,Z7443,Z3519,Z3519⟩⟩,⟨⟨Z758,Z4890,Z758,Z758⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5693,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u127 Z2834 127),Z6576,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3733,Z7635,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4188,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R Z5227 u90 90),Z1096,Z1096⟩,⟨Z2144,Z6039,Z2144,Z2144⟩,⟨(R u108 Z3113 108),(R Z6867 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4624,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5412,Z1376,Z1376⟩,⟨Z2344,Z6254,Z2344,Z2344⟩,⟨Z3264,Z7106,Z3264,Z3264⟩⟩,⟨⟨Z694,Z4812,Z694,Z694⟩,⟨Z1546,(R Z5527 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2534 113),Z6452,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3574,(R Z7506 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z5079 u38 38) u102 102),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1977,(R (R Z5800 u38 38) u102 102),Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u118 118),Z6658,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3763,Z7659,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,Z7674,(R u1 Z5 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z5089,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z2004,(R (R Z5805 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u113 Z2940 113),Z6672,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4220 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5240,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2155,Z6050,Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z6891,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,Z4648,Z455,Z455⟩,⟨Z1392,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1392,Z1392⟩,⟨Z2351,Z6266,Z2351,Z2351⟩,⟨(R u63 Z3270 63),Z7114,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z703,(R Z4819 u90 90),Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6464,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R Z7514 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7717,(R u1 Z36 1)⟩,⟨(R Z969 u81 81),(R Z5112 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u36 Z2036 36),Z5833,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2984,Z6742,Z2984,Z2984⟩⟩,⟨⟨(R Z296 u102 102),Z4320,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1192,Z5312,Z1192,Z1192⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨Z3195,(R Z6955 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),Z4751,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),Z5447,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2378,Z6323,Z2378,Z2378⟩,⟨Z3325,(R Z7311 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z721,Z4841,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5576 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2691 116),Z6503,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3637,(R Z7539 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,Z7776,(R u1 Z91 1)⟩,⟨Z1023,(R (R Z5160 u38 38) u102 102),Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u102 102),Z5966,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3025 63),(R Z6797 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4392 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,Z5340,Z1274,Z1274⟩,⟨(R u108 Z2271 108),Z6124,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3229 u118 118),(R Z6999 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4775 u38 38) u102 102),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1491,Z5486,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6372 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,Z7422,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z746 79),Z4878,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1810,Z5648,Z1810,Z1810⟩,⟨Z2768,Z6546,Z2768,Z2768⟩,⟨Z3697,Z7578,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4040,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1075 u81 81),Z5206,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2125,Z6007,Z2125,Z2125⟩,⟨(R (R Z3096 u44 44) u52 52),Z6828,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R Z403 u88 88),Z4512,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1304,(R (R Z5389 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2326,Z6167,Z2326,Z2326⟩,⟨(R u127 Z3252 127),(R Z7084 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4799 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1511 32),Z5507,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u108 Z2497 108),Z6406,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3546,(R Z7490 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z767 15),Z4897,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),(R (R Z5789 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2847 127),Z6599,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3742,Z7642,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7687 u118 118),(R u65 Z19 65)⟩,⟨Z940,Z5095,Z940,Z940⟩,⟨Z2010,(R (R Z5809 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u113 Z2952 113),(R Z6712 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z4236,Z247,Z247⟩,⟨(R Z1153 u31 31),(R (R Z5279 u38 38) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2165 108),Z6056,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3151 127),Z6920,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4684,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1398,(R Z5427 u90 90),Z1398,Z1398⟩,⟨Z2358,(R Z6286 u118 118),Z2358,Z2358⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7133,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z707,(R Z4823 u90 90),Z707,Z707⟩,⟨(R u32 Z1623 32),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6486 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3596,(R (R Z7520 u88 88) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7732 u118 118),(R u1 Z42 1)⟩,⟨Z978,Z5125,Z978,Z978⟩,⟨Z2040,Z5847,Z2040,Z2040⟩,⟨Z2990,Z6768,Z2990,Z2990⟩⟩,⟨⟨Z300,Z4344,Z300,Z300⟩,⟨(R u32 Z1199 32),(R (R Z5318 u38 38) u102 102),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2210 u44 44),Z6098,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3209,Z6972,Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4756,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1464,Z5452,Z1464,Z1464⟩,⟨Z2386,Z6348,Z2386,Z2386⟩,⟨Z3372,Z7332,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z727 15),Z4847,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1726 36),(R (R Z5618 u38 38) u102 102),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),Z6512,(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,⟨Z3644,(R (R Z7550 u88 88) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,Z7786,(R u65 Z116 65)⟩,⟨Z1048,(R (R Z5164 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6805 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z365,(R Z4412 u90 90),Z365,Z365⟩,⟨(R (R Z1283 u81 81) u90 90),Z5349,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6131,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3235 63),Z7008,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4784,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1495,Z5493,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6378 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,Z7428,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z750 79),Z4883,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R (R Z5674 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2777 u38 38),(R Z6562 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3706,Z7596,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4136 u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1080,Z5210,Z1080,Z1080⟩,⟨Z2133,Z6026,Z2133,Z2133⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6837 u118 118),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4596 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1314 u18 18),Z5395,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2330,Z6242,Z2330,Z2330⟩,⟨(R u127 Z3256 127),(R Z7088 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z682,Z4805,Z682,Z682⟩,⟨(R u32 Z1515 32),(R Z5514 u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2510 49),Z6412,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3560,(R (R Z7499 u88 88) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z788 79),Z4901,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R (R Z5793 u38 38) u102 102),Z1913,Z1913⟩,⟨Z2855,Z6615,Z2855,Z2855⟩,⟨Z3749,Z7648,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7695 u118 118),(R u65 Z24 65)⟩,⟨Z950,Z5101,Z950,Z950⟩,⟨Z2019,(R (R Z5813 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z6724,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4260 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5283 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2171,Z6062,Z2171,Z2171⟩,⟨(R u127 Z3162 127),Z6935,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z492,Z4700,Z492,Z492⟩,⟨(R u32 Z1405 32),Z5435,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2367,(R Z6294 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3295 127),Z7157,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z713,Z4831,Z713,Z713⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5560 u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6492,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,(R Z7525 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3873,Z7748,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z999 82),Z5131,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2050,Z5879,Z2050,Z2050⟩,⟨Z3003,Z6778,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z328 79),Z4355,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5323,Z1235,Z1235⟩,⟨(R u108 Z2218 108),Z6107,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3216,(R Z6980 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z556 79),Z4762,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1471 u31 31),(R (R Z5475 u38 38) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2396 u102 102),(R Z6356 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3395,Z7346,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4870 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5623 u38 38) u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2707 49),Z6530,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R Z7556 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,Z7829,(R u65 Z127 65)⟩,⟨Z1057,(R Z5194 u90 90),Z1057,Z1057⟩,⟨Z2105,Z5984,Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z6818,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z377,Z4440,Z377,Z377⟩,⟨Z1289,Z5361,Z1289,Z1289⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6139,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3241 63),Z7021,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4790 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,Z5498,Z1500,Z1500⟩,⟨(R Z2476 u44 44),(R Z6387 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3501,Z7434,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z754 79),Z4887,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1825 36),(R (R Z5679 u38 38) u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2814 63),Z6568,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3721,(R Z7632 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4176,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1090,Z5220,Z1090,Z1090⟩,⟨Z2141,Z6031,Z2141,Z2141⟩,⟨(R u108 Z3109 108),Z6847,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4612 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1363 u31 31),Z5404,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2341,Z6248,Z2341,Z2341⟩,⟨(R u127 Z3260 127),Z7095,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z691,Z4809,Z691,Z691⟩,⟨Z1534,(R Z5520 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2530 113),(R Z6442 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3566,(R Z7503 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5066,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z5797 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2884 u52 52),Z6631,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3760,Z7654,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R Z7703 u118 118),(R u65 Z30 65)⟩,⟨Z961,(R Z5108 u90 90),Z961,Z961⟩,⟨Z2028,Z5818,Z2028,Z2028⟩,⟨Z2969,(R Z6734 u88 88),Z2969,Z2969⟩⟩,⟨⟨Z285,Z4304,Z285,Z285⟩,⟨(R u32 Z1184 32),Z5296,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2175 108),Z6072,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3166 127),(R Z6948 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4720,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1418 u12 12),Z5440,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2372 u38 38),Z6306,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3318,(R Z7172 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z717,Z4835,Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5569 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6498,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z7532 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7758,(R u65 Z68 65)⟩,⟨(R u82 Z1010 82),Z5137,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2066,Z5954,Z2066,Z2066⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6793 u88 88),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z340 79),Z4368,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1257,(R Z5328 u90 90),Z1257,Z1257⟩,⟨Z2229,(R Z6114 u88 88),Z2229,Z2229⟩,⟨(R Z3225 u118 118),(R Z6990 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4768,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1481,(R (R Z5480 u38 38) u102 102),Z1481,Z1481⟩,⟨(R Z2400 u102 102),(R Z6363 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3418,(R Z7404 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4874 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1770 36),Z5635,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),Z6538,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3683,Z7567,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z139,Z4024,Z139,Z139⟩,⟨(R Z1070 u81 81),Z5200,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2115,Z5991,Z2115,Z2115⟩,⟨(R (R Z3092 u44 44) u52 52),Z6822,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z394,Z4468,Z394,Z394⟩,⟨Z1295,(R (R Z5385 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2301,Z6155,Z2301,Z2301⟩,⟨(R u127 Z3248 127),Z7067,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4795,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1504 32),Z5503,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u108 Z2491 108),(R Z6399 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3521,Z7446,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),Z4892,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R u127 Z2837 127),Z6579,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3735,Z7636,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4196,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1107 82),(R Z5228 u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2145,Z6042,Z2145,Z2145⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6868,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4628,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5413,Z1382,Z1382⟩,⟨Z2345,Z6255,Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z7107,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,(R Z4813 u90 90),Z695,Z695⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5528 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z6454,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3575,(R (R Z7510 u88 88) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z5084,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1978,(R (R Z5801 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2912,Z6659,Z2912,Z2912⟩,⟨Z3764,Z7667,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3814,Z7677,(R u1 Z9 1)⟩,⟨Z917,Z5090,Z917,Z917⟩,⟨Z2006,(R (R Z5806 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2943 113),(R Z6695 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4224,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5249 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2156,Z6051,Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z6894,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,Z4664,Z459,Z459⟩,⟨Z1393,(R Z5423 u90 90),Z1393,Z1393⟩,⟨Z2352,Z6270,Z2352,Z2352⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7117,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z704,(R Z4820 u90 90),Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6468,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R Z7515 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,Z7719,(R u1 Z37 1)⟩,⟨Z970,(R Z5114 u90 90),Z970,Z970⟩,⟨(R u36 Z2037 36),Z5838,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2986,Z6747,Z2986,Z2986⟩⟩,⟨⟨(R Z297 u102 102),Z4324,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u32 Z1193 32),(R Z5313 u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2181,Z6087,Z2181,Z2181⟩,⟨Z3196,(R (R Z6957 u88 88) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4752,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5448,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2380,Z6326,Z2380,Z2380⟩,⟨Z3326,(R Z7313 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z722,Z4842,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5577 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),Z6504,(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,⟨Z3639,(R Z7545 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R Z7780 u118 118),(R u1 Z92 1)⟩,⟨Z1025,(R (R Z5161 u38 38) u102 102),Z1025,Z1025⟩,⟨(R Z2080 u102 102),Z5967,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z3037 63),(R Z6799 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R Z4400 u90 90),Z349,Z349⟩,⟨Z1277,(R (R Z5343 u38 38) u102 102),Z1277,Z1277⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6126,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3232 63),Z7000,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4777,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1492,Z5487,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6374 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,Z7424,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z747 79),Z4879,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),Z5651,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),Z6547,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3699,Z7579,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4044,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1076,Z5207,Z1076,Z1076⟩,⟨Z2128,Z6015,Z2128,Z2128⟩,⟨(R (R Z3097 u44 44) u52 52),Z6829,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4592 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1307,Z5391,Z1307,Z1307⟩,⟨Z2327,Z6168,Z2327,Z2327⟩,⟨(R u127 Z3253 127),(R Z7085 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4800,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1512 32),Z5508,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u108 Z2498 108),Z6408,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3547,(R Z7491 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4898,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1897,(R (R Z5790 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z6600,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3745,Z7643,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7688,(R u65 Z20 65)⟩,⟨Z941,Z5096,Z941,Z941⟩,⟨Z2013,(R (R Z5810 u38 38) u102 102),Z2013,Z2013⟩,⟨(R u113 Z2953 113),(R Z6717 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z4240,Z258,Z258⟩,⟨(R Z1154 u31 31),(R (R Z5280 u38 38) u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2166 108),Z6058,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3152 127),Z6925,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z484,Z4688,Z484,Z484⟩,⟨(R u32 Z1399 32),(R Z5428 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2360,(R Z6287 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3291 127),Z7136,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z708,(R Z4825 u90 90),Z708,Z708⟩,⟨(R u32 Z1624 32),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6487 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3613,(R Z7521 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7735,(R u1 Z44 1)⟩,⟨Z987,Z5126,Z987,Z987⟩,⟨(R u36 Z2047 36),Z5848,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2992,Z6769,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z4348,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1200 32),Z5319,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2212 u44 44),Z6099,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3210,Z6973,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4759 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1468 u31 31),Z5453,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2390,(R Z6350 u88 88),Z2390,Z2390⟩,⟨Z3375,Z7333,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z728 15),Z4848,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1727 36),(R (R Z5619 u38 38) u102 102),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),Z6518,(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,⟨Z3645,(R Z7551 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,Z7793,(R u65 Z117 65)⟩,⟨Z1051,Z5176,Z1051,Z1051⟩,⟨Z2084,Z5979,Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z6807,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z366,(R Z4419 u90 90),Z366,Z366⟩,⟨(R (R Z1285 u81 81) u90 90),Z5350,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 Z2280 108),Z6132,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3237 63),Z7015,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4785 u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1496,Z5495,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6379 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7430,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),Z4884,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R (R Z5676 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2778 u38 38),(R Z6563 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3716,Z7604,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4156 u38 38) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1084,(R (R Z5213 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2134,Z6027,Z2134,Z2134⟩,⟨(R u116 Z3106 116),Z6838,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4600 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z5396,Z1341,Z1341⟩,⟨Z2331,Z6243,Z2331,Z2331⟩,⟨(R u127 Z3257 127),(R Z7089 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,Z4806,Z688,Z688⟩,⟨(R u32 Z1516 32),(R Z5515 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2515 49),Z6416,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3561,(R Z7500 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4902,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1917,(R (R Z5794 u38 38) u102 102),Z1917,Z1917⟩,⟨Z2859,(R Z6623 u118 118),Z2859,Z2859⟩,⟨Z3756,(R Z7650 u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,Z7696,(R u65 Z25 65)⟩,⟨Z951,(R Z5102 u90 90),Z951,Z951⟩,⟨Z2024,(R (R Z5814 u38 38) u102 102),Z2024,Z2024⟩,⟨Z2961,(R Z6729 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z275,(R (R Z4280 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1179 u88 88),(R (R Z5284 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2172,Z6063,Z2172,Z2172⟩,⟨(R u127 Z3163 127),Z6939,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4708,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u32 Z1407 32),Z5436,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2369 u38 38),Z6298,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3296 127),Z7159,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z714,Z4832,Z714,Z714⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5562 u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2633 113),Z6494,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,(R Z7527 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R Z7752 u118 118),(R u65 Z65 65)⟩,⟨(R u116 (R u82 Z1000 82) 116),Z5132,(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨(R Z2054 u38 38),Z5915,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3012 u114 114),Z6781,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z331 79),Z4356,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1236,Z5324,Z1236,Z1236⟩,⟨(R u108 Z2219 108),Z6108,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3219,Z6982,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z557 79),Z4764,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R (R Z5477 u38 38) u102 102),Z1478,Z1478⟩,⟨Z2397,(R Z6358 u88 88),Z2397,Z2397⟩,⟨Z3397,(R Z7399 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4871 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5624 u38 38) u102 102),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2719 49),Z6532,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R (R Z7562 u88 88) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R Z7832 u118 118),(R u65 Z128 65)⟩,⟨Z1058,Z5195,Z1058,Z1058⟩,⟨Z2108,Z5986,Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z6819,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z378,Z4456,Z378,Z378⟩,⟨Z1291,(R (R Z5382 u38 38) u102 102),Z1291,Z1291⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6143,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3242 63),Z7026,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4791,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1501 32),Z5499,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2477 u44 44),(R (R Z6394 u88 88) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3510,Z7437,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z755 79),Z4888,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1831 36),Z5685,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2815 63),Z6571,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,Z7633,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4180,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1091,(R Z5222 u90 90),Z1091,Z1091⟩,⟨Z2142,Z6032,Z2142,Z2142⟩,⟨(R u116 (R u108 Z3111 108) 116),Z6850,(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4616 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1364 u31 31),Z5405,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2342,Z6250,Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z7096,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z692,Z4810,Z692,Z692⟩,⟨Z1535,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1535,Z1535⟩,⟨(R u113 Z2531 113),Z6448,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3569,(R Z7504 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5074 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z5798 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2891 116),Z6639,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3761,Z7656,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3848,Z7704,(R u65 Z32 65)⟩,⟨(R Z965 u81 81),(R Z5109 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2029,Z5820,Z2029,Z2029⟩,⟨Z2977,Z6736,Z2977,Z2977⟩⟩,⟨⟨Z287,Z4308,Z287,Z287⟩,⟨(R u32 Z1187 32),Z5297,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2176 108),Z6075,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3175,(R Z6949 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4724,Z512,Z512⟩,⟨(R u76 Z1428 76),Z5441,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2374 u38 38),Z6310,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3320,Z7295,Z3320,Z3320⟩⟩,⟨⟨Z718,Z4836,Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5571 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2678 116),Z6499,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3632,(R Z7533 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3880,Z7765,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u116 (R u82 Z1011 82) 116),(R (R Z5157 u38 38) u102 102),(R u116 (R u82 Z1011 82) 116),(R u116 (R u82 Z1011 82) 116)⟩,⟨Z2076,Z5955,Z2076,Z2076⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6794 u88 88),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4372 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1259,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1259,Z1259⟩,⟨Z2235,(R Z6115 u88 88),Z2235,Z2235⟩,⟨Z3226,Z6991,Z3226,Z3226⟩⟩,⟨⟨(R u76 Z602 76),Z4769,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1482,Z5482,Z1482,Z1482⟩,⟨Z2401,(R Z6366 u88 88),Z2401,Z2401⟩,⟨Z3420,(R Z7407 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4875 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,Z5636,Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6539,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,Z7568,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,⟨(R Z1071 u81 81),Z5202,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2116,Z5992,Z2116,Z2116⟩,⟨(R Z3093 u52 52),Z6823,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4480 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1298,(R (R Z5386 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2303,(R Z6163 u118 118),Z2303,Z2303⟩,⟨(R u127 Z3249 127),Z7081,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4796,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,Z5504,Z1506,Z1506⟩,⟨(R u108 Z2492 108),(R Z6400 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3524,Z7454,Z3524,Z3524⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4893,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1892 u38 38),Z5703,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),Z6587,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3737,Z7637,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4200 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1108 82),(R Z5229 u90 90),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2146,Z6043,Z2146,Z2146⟩,⟨(R u108 Z3116 108),Z6873,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4636,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z5415,Z1388,Z1388⟩,⟨Z2347,Z6258,Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z7108,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z696,(R Z4814 u90 90),Z696,Z696⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5529 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6455,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R Z7511 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),Z5086,(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1989,(R (R Z5802 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u49 Z2920 49),(R Z6667 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3765,Z7669,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R Z7683 u118 118),(R u1 Z12 1)⟩,⟨Z935,(R (R Z5093 u38 38) u102 102),Z935,Z935⟩,⟨Z2007,(R (R Z5807 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u113 Z2946 113),Z6698,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4228,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1130,(R (R Z5277 u38 38) u102 102),Z1130,Z1130⟩,⟨(R u108 Z2163 108),Z6052,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3139 63),Z6895,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z478,Z4676,Z478,Z478⟩,⟨Z1394,(R Z5424 u90 90),Z1394,Z1394⟩,⟨Z2354,Z6278,Z2354,Z2354⟩,⟨(R u63 Z3272 63),Z7127,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z705,(R Z4821 u90 90),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6472,Z2594,Z2594⟩,⟨Z3593,(R Z7516 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7722,(R u1 Z39 1)⟩,⟨Z975,Z5115,Z975,Z975⟩,⟨Z2038,Z5839,Z2038,Z2038⟩,⟨Z2987,(R Z6765 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4336 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u32 Z1196 32),Z5314,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2182,(R Z6094 u118 118),Z2182,Z2182⟩,⟨Z3197,Z6970,Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4754 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨Z2381,(R Z6343 u118 118),Z2381,Z2381⟩,⟨Z3352,(R Z7319 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z723,Z4843,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5585 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2695 u114 114) 116),Z6507,(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,⟨Z3641,(R Z7546 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,Z7781,(R u1 Z104 1)⟩,⟨Z1045,(R (R Z5162 u38 38) u102 102),Z1045,Z1045⟩,⟨(R Z2081 u100 100),Z5970,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3045 127),(R Z6800 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,(R Z4404 u90 90),Z353,Z353⟩,⟨Z1280,Z5346,Z1280,Z1280⟩,⟨(R u108 Z2274 108),Z6128,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3233 63),Z7002,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4781,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1493,Z5490,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6375 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3458,Z7426,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z748 79),Z4881,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5652,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2775,Z6555,Z2775,Z2775⟩,⟨Z3701,Z7581,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4128,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1078,(R Z5208 u90 90),Z1078,Z1078⟩,⟨Z2130,Z6016,Z2130,Z2130⟩,⟨(R u116 Z3099 116),Z6830,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4593 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1310 u18 18),Z5393,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2328,Z6234,Z2328,Z2328⟩,⟨(R u127 Z3254 127),(R Z7086 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4801,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1513 32),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2504,Z6410,Z2504,Z2504⟩,⟨Z3553,(R Z7494 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4899,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1911,(R (R Z5791 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6603,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3746,Z7645,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z7690,(R u65 Z21 65)⟩,⟨Z948,Z5098,Z948,Z948⟩,⟨Z2015,(R (R Z5811 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6719,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z4248,Z261,Z261⟩,⟨Z1167,(R (R Z5281 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2168,Z6059,Z2168,Z2168⟩,⟨(R u127 Z3153 127),(R Z6932 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4692,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u32 Z1401 32),(R Z5430 u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2361,Z6290,Z2361,Z2361⟩,⟨(R u127 Z3292 127),Z7144,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z710,(R (R Z4829 u38 38) u102 102),Z710,Z710⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6488 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3614,(R Z7522 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,Z7740,(R u65 Z62 65)⟩,⟨(R Z995 u52 52),(R (R Z5129 u38 38) u102 102),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u36 Z2048 36),Z5852,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2994,Z6770,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z309 15),Z4352,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1202 32),Z5320,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2214 u44 44),Z6100,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3213,Z6974,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z551 79),Z4760,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1469 u31 31),(R (R Z5473 u38 38) u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2393,(R Z6352 u88 88),Z2393,Z2393⟩,⟨Z3378,(R Z7341 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4868 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R (R Z5621 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,(R Z6526 u118 118),Z2700,Z2700⟩,⟨Z3654,(R Z7553 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,Z7802,(R u65 Z118 65)⟩,⟨Z1052,Z5177,Z1052,Z1052⟩,⟨Z2096,Z5980,Z2096,Z2096⟩,⟨(R u127 Z3057 127),Z6811,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z369,(R Z4420 u90 90),Z369,Z369⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5354 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6135,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u63 Z3238 63),Z7016,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4786,Z618,Z618⟩,⟨Z1497,Z5496,Z1497,Z1497⟩,⟨Z2454,(R Z6380 u88 88),Z2454,Z2454⟩,⟨Z3498,(R Z7432 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z752 79),Z4885,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1819 36),(R (R Z5677 u38 38) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2779 u38 38),Z6566,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3718,Z7611,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,⟨Z1085,Z5215,Z1085,Z1085⟩,⟨Z2135,Z6028,Z2135,Z2135⟩,⟨(R u108 Z3107 108),Z6841,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4604 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,Z5400,Z1343,Z1343⟩,⟨Z2338,Z6244,Z2338,Z2338⟩,⟨(R u127 Z3258 127),(R Z7091 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,Z4807,Z689,Z689⟩,⟨Z1517,(R Z5517 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2518 49),Z6423,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3563,(R Z7501 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4903,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1918 u102 102),(R (R Z5795 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2875,(R Z6624 u118 118),Z2875,Z2875⟩,⟨Z3758,Z7651,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,Z7698,(R u65 Z27 65)⟩,⟨Z952,(R (R (R Z5106 u38 38) u90 90) u102 102),Z952,Z952⟩,⟨Z2025,(R (R Z5815 u38 38) u102 102),Z2025,Z2025⟩,⟨Z2965,Z6730,Z2965,Z2965⟩⟩,⟨⟨Z276,Z4288,Z276,Z276⟩,⟨(R Z1180 u88 88),Z5292,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2173 108),Z6067,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3164 127),(R Z6944 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4712,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1409,Z5437,Z1409,Z1409⟩,⟨(R Z2370 u38 38),Z6302,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3298 127),Z7162,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z715,Z4833,Z715,Z715⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5563 u90 90),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6495,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,(R (R Z7529 u88 88) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,Z7753,(R u65 Z66 65)⟩,⟨(R u116 Z1005 116),Z5134,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2064,Z5931,Z2064,Z2064⟩,⟨(R (R Z3013 u90 90) u114 114),Z6782,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z334 79),Z4360,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1238,Z5325,Z1238,Z1238⟩,⟨(R u108 Z2223 108),Z6110,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3222,Z6983,Z3222,Z3222⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4766,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1479,(R (R Z5478 u38 38) u102 102),Z1479,Z1479⟩,⟨(R Z2398 u102 102),(R Z6360 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3399,(R Z7400 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4872 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5628,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2738 113),Z6534,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z7563 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4016 u38 38) u102 102),Z7839,(R u65 Z129 65)⟩,⟨Z1059,Z5196,Z1059,Z1059⟩,⟨Z2109,Z5988,Z2109,Z2109⟩,⟨Z3068,Z6820,Z3068,Z3068⟩⟩,⟨⟨Z383,Z4460,Z383,Z383⟩,⟨Z1292,(R (R Z5383 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2295,Z6144,Z2295,Z2295⟩,⟨(R u63 Z3244 63),Z7033,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4792,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1502 32),Z5501,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2478,(R (R Z6395 u88 88) u118 118),Z2478,Z2478⟩,⟨Z3517,(R Z7442 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),Z4889,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5692,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u63 Z2826 63),Z6575,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3724,Z7634,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4184,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1092,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1092,Z1092⟩,⟨Z2143,Z6038,Z2143,Z2143⟩,⟨(R u116 Z3112 116),Z6855,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4620 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5406,Z1369,Z1369⟩,⟨Z2343,Z6252,Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z7100,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z693,Z4811,Z693,Z693⟩,⟨Z1536,(R Z5525 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6450,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3572,(R Z7505 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5076,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R (R Z5799 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u116 Z2902 116),(R Z6647 u118 118),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3762,(R Z7658 u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3849,Z7711,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z966 u81 81),(R Z5110 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,⟨Z2978,Z6738,Z2978,Z2978⟩⟩,⟨⟨Z290,Z4312,Z290,Z290⟩,⟨(R u32 Z1190 32),Z5308,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2177 108),Z6076,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3177,(R Z6950 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),Z4728,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1429,Z5442,Z1429,Z1429⟩,⟨Z2375,Z6311,Z2375,Z2375⟩,⟨Z3321,(R Z7307 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z719,Z4837,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2680 116),Z6500,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3633,(R (R Z7537 u88 88) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7770,(R u65 Z70 65)⟩,⟨(R u116 (R u82 Z1012 82) 116),(R (R Z5158 u38 38) u102 102),(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5959,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3018,(R Z6795 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),(R Z4376 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1260,(R Z5333 u90 90),Z1260,Z1260⟩,⟨Z2241,(R Z6116 u88 88),Z2241,Z2241⟩,⟨(R Z3227 u118 118),Z6994,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4770 u90 90),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1483,Z5484,Z1483,Z1483⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6370 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3451,(R (R Z7409 u88 88) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),Z4876,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,Z5641,Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6543,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,Z7571,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4032,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1072 u81 81),Z5204,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2121,Z5999,Z2121,Z2121⟩,⟨(R Z3094 u44 44),Z6825,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z401,Z4500,Z401,Z401⟩,⟨Z1300,(R (R Z5387 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2318,(R Z6164 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z7082 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4797,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,Z5505,Z1507,Z1507⟩,⟨(R u108 Z2493 108),Z6402,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3536,Z7473,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),Z4894,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),Z5704,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2841 127),Z6588,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3739,Z7639,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4204,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1110,(R Z5231 u90 90),Z1110,Z1110⟩,⟨Z2153,(R Z6046 u88 88),Z2153,Z2153⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6880,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4640,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R Z5418 u90 90),Z1389,Z1389⟩,⟨Z2348,Z6262,Z2348,Z2348⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7111,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z697,(R (R (R Z4817 u38 38) u90 90) u102 102),Z697,Z697⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5531 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6462,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3579,(R Z7512 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u114 114),Z5087,(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z2001,(R (R Z5803 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u49 Z2921 49),(R Z6668 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3773,(R Z7671 u118 118),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28653 ok28653)
