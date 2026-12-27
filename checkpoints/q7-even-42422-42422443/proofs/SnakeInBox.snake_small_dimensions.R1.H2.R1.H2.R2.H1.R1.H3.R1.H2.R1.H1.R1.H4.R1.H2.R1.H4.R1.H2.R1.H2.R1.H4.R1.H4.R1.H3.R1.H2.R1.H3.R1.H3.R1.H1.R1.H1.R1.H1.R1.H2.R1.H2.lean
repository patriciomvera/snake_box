import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 7305793462074738245692) (lf 57349)) (node (lf 1564833) (lf 1116999921649516590) (lf 1564833) (lf 1564833)) (node (lf 128106595131529) (lf 13691224140) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852597349) (lf 1004418179181199434) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205143286557491204) (lf 3293509) (lf 120959835799626) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 1008926176385433690) (lf 11745452175) (lf 11745452175)) (node (lf 999912930287337614) (lf 8265060189303468556360) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906726059) (lf 111059801817096) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 991287) (lf 95665833492504) (lf 991287) (lf 991287)) (node (lf 48934106603593) (lf 972852292678778888) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662515) (lf 8707610881700160389140) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972893717) (lf 131954482479128) (lf 5972893717) (lf 5972893717)) (node (lf 1614019) (lf 8043699236229295472668) (lf 1614019) (lf 1614019)) (node (lf 53332555702301) (lf 11140849702) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 972886377069330468) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597575) (lf 3375385) (lf 134153036005436) (lf 1597575)) (node (lf 4362346521) (lf 900827140340645946) (lf 4362346521) (lf 4362346521)) (node (lf 129206509478091) (lf 136354072559706) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892455) (lf 15571083368) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3359055) (lf 129756868477016) (lf 10403029131)) (node (lf 1974417) (lf 1008885487810838544) (lf 1974417) (lf 1974417)) (node (lf 133605092909203) (lf 1117002667073142856) (lf 133605092909203) (lf 133605092909203)) (node (lf 13429788193594314358860) (lf 7969660049559096819724) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1543675923) (lf 3309941) (lf 1543675923) (lf 1543675923)) (node (lf 138001394393267) (lf 918844280247222296) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332287234073) (lf 1004413776973873164) (lf 53332287234073) (lf 53332287234073)) (node (lf 136355885498596) (lf 7748515297854340235284) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12550627475) (lf 963877533110681628) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311429) (lf 117659421818926) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826911) (lf 891810589130145842) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 1098999263142838308) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 8117477227315245695044) (lf 4630683653)) (node (lf 1368227) (lf 981894683016511560) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 7896071254737473241142) (lf 59929625468997) (lf 59929625468997)) (node (lf 1908841) (lf 630578717038575624) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 3178841) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 417829) (lf 136349106503696) (lf 417829) (lf 417829)) (node (lf 51133264076869) (lf 981902372551442516) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194343) (lf 7969840193544191967244) (lf 16175194343) (lf 16175194343))) (node (node (lf 46730922074131) (lf 13086916643) (lf 46730922074131) (lf 46730922074131)) (node (lf 8389107771) (lf 1008923970718318616) (lf 8389107771) (lf 8389107771)) (node (lf 136354476007624) (lf 909832138022010900) (lf 136354476007624) (lf 136354476007624)) (node (lf 16577880247) (lf 8117513229723985657876) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736230924) (lf 13423108168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127007486189767) (lf 136351656640566) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890961569) (lf 12617244732) (lf 123709890961569) (lf 123709890961569)) (node (lf 2023663) (lf 9003001991155533185062) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 9003002007648207601732) (lf 11208302727)) (node (lf 1400875) (lf 1008919579315667022) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 8855337980866691924032) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712016101) (lf 7231925392399170682888) (lf 16712016101) (lf 16712016101))) (node (node (lf 3154255887) (lf 3408225) (lf 3154255887) (lf 3154255887)) (node (lf 7852236821) (lf 13422362648) (lf 7852236821) (lf 7852236821)) (node (lf 103367511432038939215151126) (lf 1004379691844468744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657395039200706664) (lf 129751768203276) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1677910035) (lf 548888) (lf 1677910035) (lf 1677910035)) (node (lf 516151) (lf 113260167282716) (lf 516151) (lf 516151)) (node (lf 9224371956382669815962) (lf 111063492804644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283609) (lf 1098976173398310948) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6936696433977169445004) (lf 16107462768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166964745) (lf 112163608428616) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 1098986074036666436) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 8707709977384637136946) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 8117450201319434911804) (lf 90119)) (node (lf 1826971) (lf 878307492667850806) (lf 1826971) (lf 1826971)) (node (lf 1044945627757707400) (lf 13825441870) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693637) (lf 1099000918181838922) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004103) (lf 3227975) (lf 9002956974950468698186) (lf 13490004103)) (node (lf 16040452239) (lf 1080987068958376032) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 963880277192114248) (lf 1728595) (lf 1728595)) (node (lf 16846250155) (lf 127552476479496) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224996691971784716) (lf 3244397) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 532505) (lf 963870381587218456) (lf 532505) (lf 532505)) (node (lf 66526963769431) (lf 1062972116733624328) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315699) (lf 97866467393556) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 10940022812) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1008892084881096732) (lf 1613893) (lf 1613893)) (node (lf 68725718556701) (lf 1004423674323501094) (lf 68725718556701) (lf 68725718556701)) (node (lf 1130536563082215610) (lf 14093533220) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 1335443) (lf 3391773) (lf 8117540273311982485564) (lf 1335443)) (node (lf 6510092321) (lf 107214866645050) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 15033401440) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7047274535) (lf 16375513151) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3539279) (lf 134155183489116) (lf 13624270987)) (node (lf 7718002739) (lf 95667175669776) (lf 7718002739) (lf 7718002739)) (node (lf 1089990970752647314) (lf 1008918473160163404) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 131957302051044) (lf 882782497342259212) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5570453523) (lf 3473785) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 1117002666804314136) (lf 102816351084699) (lf 102816351084699)) (node (lf 103971162662587912732344344) (lf 1004418175020449804) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443654372) (lf 8707745989688981749780) (lf 16443654372) (lf 16443654372))) (node (node (lf 14698373275) (lf 1116999920441557020) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 136351119769646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 778319) (lf 11946156082) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 93469628776486) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 120959433146436) (lf 13221568645)) (node (lf 1368103) (lf 112155823800355) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 864791192335286326) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642313) (lf 666607514057605128) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093899) (lf 3391835) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094058517) (lf 7527136352371890192400) (lf 4094058517) (lf 4094058517)) (node (lf 48933972254741) (lf 1117012562409111636) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 107761535320076) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 9664225296) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311901) (lf 1008926169741606936) (lf 68723839311901) (lf 68723839311901)) (node (lf 104576584825608357357961242) (lf 1004418175557320724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 9002983966861419020308) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 13691543628) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023109831) (lf 113262180548666) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564941984) (lf 1004411581708681284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 111062083518506) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 115462009143366) (lf 11208417415)) (node (lf 102816082649227) (lf 113262784905294) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 8265060184905422045248) (lf 1695823) (lf 1695823)) (node (lf 16175145161) (lf 103363220307976) (lf 16175145161) (lf 16175145161))) (node (node (lf 5301723143) (lf 3514795) (lf 5301723143) (lf 5301723143)) (node (lf 3691405351) (lf 14362001432) (lf 3691405351) (lf 3691405351)) (node (lf 119311441748119) (lf 1004393985495842824) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177961) (lf 8707854071681992327180) (lf 16175177961) (lf 16175177961))) (node (node (lf 3691175955) (lf 107214866432024) (lf 3691175955) (lf 3691175955)) (node (lf 1564855) (lf 123155772080156) (lf 1564855) (lf 1564855)) (node (lf 68725987057755) (lf 1826852) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 990895278289027108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117414155484147122316) (lf 16644595832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 119860189937736) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 13288333382) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 7969876243231931924530) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 108864268189756) (lf 1106053)) (node (lf 1564815) (lf 107214598209590) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 16107044948) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 14497079384) (lf 6778560549) (lf 6778560549))) (node (node (lf 900799099506311300) (lf 3424585) (lf 9003002010946742485066) (lf 900799099506311300)) (node (lf 131403384938639) (lf 131954482577520) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757748243) (lf 109959484964936) (lf 63227757748243) (lf 63227757748243)) (node (lf 68726792478797) (lf 9002983960264349253640) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956877) (lf 3375473) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058732671000) (lf 900825483422728216) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 66526426882073) (lf 105012755988492) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727597867123) (lf 8560090972305744085012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 6107144219) (lf 6107144219)) (node (lf 46734412128261) (lf 1116978477817331740) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709890977949) (lf 891806191083634730) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 15838576676) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 872488965) (lf 3473695) (lf 8560280145480326545468) (lf 872488965)) (node (lf 12953329809) (lf 102265521143866) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 7084369475098456277038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257863) (lf 1004421478253002834) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 8117540285406610391122) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 109960827043856) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610195) (lf 9150548943038434689100) (lf 64327403610195) (lf 64327403610195)) (node (lf 131957302001868) (lf 1062926485121433612) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1008918473160097816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930391) (lf 1062972117002059788) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 8707773011286746021908) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 13087653934) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 109963377180726) (lf 56630687948871) (lf 56630687948871)) (node (lf 1827023) (lf 1044940128856637490) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 7231970444888118886438) (lf 2105591) (lf 2105591)))) (node (node (node (lf 882786900221427845) (lf 3244331) (lf 7969939303522319876164) (lf 882786900221427845)) (node (lf 12282290311) (lf 1008918479804039244) (lf 12282290311) (lf 12282290311)) (node (lf 121509793849485) (lf 1008906378532257846) (lf 121509793849485) (lf 121509793849485)) (node (lf 13282196226605860044872) (lf 9002677715489687502856) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112710479093893) (lf 3539291) (lf 112710479093893) (lf 112710479093893)) (node (lf 499749) (lf 900799095949033488) (lf 499749) (lf 499749)) (node (lf 64327672045589) (lf 9150593984532266614870) (lf 64327672045589) (lf 64327672045589)) (node (lf 8855513644349823500462) (lf 8707754992490189996044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980732527781374738436) (lf 900827137522073616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12886450362) (lf 123153624596504) (lf 12886450362) (lf 12886450362)) (node (lf 121510733439131) (lf 122606955348004) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121131097) (lf 11140382756) (lf 8121131097) (lf 8121131097))) (node (node (lf 103914654638229) (lf 13826023502) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486430125394151096454) (lf 109964048269376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942181) (lf 14966882372) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 129753781469226) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 129755660517446) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 131954482479188) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322848423038629232654) (lf 1008911876090396736) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7315742795) (lf 107761266884616) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3228003) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418967) (lf 16643981336) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 882780300131205128) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 945837291111481364) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 112161125400600) (lf 12282159239) (lf 12282159239)) (node (lf 12953559201) (lf 819740899725983772) (lf 12953559201) (lf 12953559201)) (node (lf 51133398294557) (lf 127556167467044) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410180968664) (lf 13153894436) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 270351) (lf 878304193596047406) (lf 270351) (lf 270351)) (node (lf 119310502125765) (lf 13422788680) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 990900776048754758) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 8560181060790966075442) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 115461338054716) (lf 1597573)) (node (lf 2214830097) (lf 1080971125167358006) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 131955757547606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443613413) (lf 14764728412) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885902347) (lf 3244363) (lf 129756465823826) (lf 2885902347)) (node (lf 1974447) (lf 819734300642705424) (lf 1974447) (lf 1974447)) (node (lf 102158438020455122562727954) (lf 8265123239698251857992) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13429788193594314408036) (lf 6272559594774731063308) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 67623924949019) (lf 1008911876090232856) (lf 67623924949019) (lf 67623924949019)) (node (lf 66526426865737) (lf 1004400582834143244) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306045013) (lf 8117414150532183326740) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537361555) (lf 900827138327379996) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115943859833552900) (lf 109962840309806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123160135155868) (lf 1004406082942500914) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672658419772) (lf 1098993765584617508) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 7969885260326791331908) (lf 1409392645)) (node (lf 303139) (lf 918844286085726280) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 7084387493895012302902) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 1099000919121363032) (lf 16577781959) (lf 16577781959))) (node (node (lf 42332338626565) (lf 3359063) (lf 9003056061838852423768) (lf 42332338626565)) (node (lf 1089971177395601554) (lf 117657408552976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 1008918475039309900) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449960527) (lf 6936777489418304241676) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 4362575931) (lf 119852807913496) (lf 4362575931) (lf 4362575931)) (node (lf 123159866687688) (lf 1004400583371014164) (lf 123159866687688) (lf 123159866687688)) (node (lf 16712130791) (lf 127553281785876) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127537679366701088780) (lf 13087752250) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 117659958689846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106390194929471084095537184) (lf 1004410481660166204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056439) (lf 107763280150566) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 8560262135479863541828) (lf 4764803079)) (node (lf 1908903) (lf 113262784577614) (lf 1908903) (lf 1908903)) (node (lf 130305886822541) (lf 9150593966940080570422) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712016103) (lf 972852292208590856) (lf 16712016103) (lf 16712016103))) (node (node (lf 918820095555379338) (lf 3277149) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 958501) (lf 11677319192) (lf 958501) (lf 958501)) (node (lf 102762974726248130400518164) (lf 122608834625599) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577380161132323242088) (lf 115458116829196) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10000416900) (lf 107212048400400) (lf 10000416900) (lf 10000416900)) (node (lf 12886450332) (lf 102265050841116) (lf 12886450332) (lf 12886450332)) (node (lf 9224371956933029675210) (lf 122608163455012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 882803388063301668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386137229) (lf 14631329882) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 117660629778496) (lf 48933166964805) (lf 48933166964805)) (node (lf 843811) (lf 1004423676336767044) (lf 843811) (lf 843811)) (node (lf 8658034785) (lf 7305757427780161077298) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40133852209157) (lf 3178821) (lf 9003002008747719229510) (lf 40133852209157)) (node (lf 11142328850567594852390) (lf 1008923977362178134) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 113813078204559) (lf 1116998269026631744) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 108860778528776) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220062870) (lf 927837185984806936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061472918) (lf 12818907144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7718199347) (lf 1062930883167944724) (lf 7718199347) (lf 7718199347))) (node (node (lf 13745439023113) (lf 117658683621400) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 8043681221830785957916) (lf 565315) (lf 565315)) (node (lf 53332555767885) (lf 1004400584578973734) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389615675) (lf 1044942872669356068) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614215221262) (lf 107214061338670) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502125705) (lf 119860458373196) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990819) (lf 1099000917913403462) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 134152364916786) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 107764756545596) (lf 90117)) (node (lf 1269911) (lf 107214061666350) (lf 1269911) (lf 1269911)) (node (lf 128107668906121) (lf 123159127523406) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258181) (lf 1004421477716131914) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143287027277830) (lf 3342661) (lf 127556905664586) (lf 9740205143287027277830)) (node (lf 16040452267) (lf 1080983770423492698) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998050958) (lf 9150503904843137646664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943819) (lf 115457848393736) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143082815497) (lf 3342697) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362526745) (lf 864791188308672536) (lf 4362526745) (lf 4362526745)) (node (lf 66526426882133) (lf 990896930509520904) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880275) (lf 93468420816916) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214797321) (lf 136352529055768) (lf 2214797321) (lf 2214797321)) (node (lf 1630403) (lf 8265060165114212745244) (lf 1630403) (lf 1630403)) (node (lf 68725987057693) (lf 14966636582) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1044943972181000228) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3424537) (lf 7969939299124273365052) (lf 1204363)) (node (lf 6509830169) (lf 918841538850160698) (lf 6509830169) (lf 6509830169)) (node (lf 113813212455051) (lf 14630748250) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449944167) (lf 15839256684) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3440975) (lf 134154915053656) (lf 11476770955)) (node (lf 131954281660560) (lf 1116971880478343184) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 927853679062138956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 132507057873101) (lf 8559955859918876213260) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 109956800512024) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769369) (lf 12818939916) (lf 66526963769369) (lf 66526963769369)) (node (lf 136355885498596) (lf 7969876226739257507860) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14698111123) (lf 981891931620196380) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878649893058) (lf 119858445107246) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 794719) (lf 1004411580500721714) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 1062977062656868388) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 8707773037675025088580) (lf 4630814725)) (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 8265006136212335362102) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642343) (lf 7231754255613330292744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797112474035109892) (lf 3211609) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 417813) (lf 9664692240) (lf 417813) (lf 417813)) (node (lf 64327672078421) (lf 1008923970718318676) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194319) (lf 8117414146134136815628) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946329107) (lf 878287698908119056) (lf 1946329107) (lf 1946329107)) (node (lf 68723570860061) (lf 1080981565829988376) (lf 68723570860061) (lf 68723570860061)) (node (lf 1794139) (lf 12819005460) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 13422362691) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986823) (lf 12214829110) (lf 113812943986823) (lf 113812943986823)) (node (lf 1153045214564942040) (lf 1004418178241675324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2023647) (lf 6936777505910978658346) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 1080977173353726030) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1062970472097464460) (lf 9150485886046581620800) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638241481) (lf 7305712368694143107080) (lf 15638241481) (lf 15638241481))) (node (node (lf 5301739535) (lf 3440993) (lf 5301739535) (lf 5301739535)) (node (lf 7852040213) (lf 13690830872) (lf 7852040213) (lf 7852040213)) (node (lf 103367511432038939215052822) (lf 1004384089891045384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910023) (lf 1597464) (lf 1677910023) (lf 1677910023)) (node (lf 516143) (lf 10469670940) (lf 516143) (lf 516143)) (node (lf 1810525) (lf 122609103093796) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 882808885621522468) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8117288054694580748428) (lf 16107044931) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 113263120072776) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 1099000917779185732) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 9002857882564526833714) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 8560172059089269456956) (lf 155655)) (node (lf 1237135) (lf 900827140072210486) (lf 1237135) (lf 1237135)) (node (lf 8560262138234951729288) (lf 14362001492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 14094426194) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731907717) (lf 3260743) (lf 8707836091368343273546) (lf 9731907717)) (node (lf 96218744414351) (lf 1117015865977405536) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 981894675970031688) (lf 50033618231379) (lf 50033618231379)) (node (lf 15772246187) (lf 129751499767816) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691971784712) (lf 3260781) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 991297) (lf 1008906378532012056) (lf 991297) (lf 991297)) (node (lf 53332287348761) (lf 1098983321566609416) (lf 53332287348761) (lf 53332287348761)) (node (lf 16309182643) (lf 7748434233061047418900) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378259) (lf 10469531676) (lf 1946378259) (lf 1946378259)) (node (lf 46734412161093) (lf 8265123215508996046876) (lf 46734412161093) (lf 46734412161093)) (node (lf 68725718491165) (lf 1062972118746890278) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732084845) (lf 14496235556) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597587) (lf 3490077) (lf 8560262131081817030716) (lf 1597587)) (node (lf 10805813393) (lf 963877535123947578) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 136355548954736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 6912794663) (lf 16376127604) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3162451) (lf 129757942218856) (lf 11476885643)) (node (lf 63225878437907) (lf 100065222246416) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 1117004865827668044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1080994218402152652) (lf 909804095509135372) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 109959484866584) (lf 138001260109995) (lf 138001260109995)) (node (lf 103972048137830297584173080) (lf 1004421473555382284) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16645005540) (lf 9002893894868871446548) (lf 16645005540) (lf 16645005540))) (node (node (lf 1286173) (lf 89620667662364) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 11677958190) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843423) (lf 945860937054306354) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 6936777503711955402790) (lf 974959) (lf 974959)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 127556503011396) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 112163272949836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 7527172402059630149686) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196226605860044900) (lf 6567707497755597504520) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 86321394720901) (lf 3440987) (lf 86321394720901) (lf 86321394720901)) (node (lf 3422855189) (lf 8265006115321614434320) (lf 3422855189) (lf 3422855189)) (node (lf 64327403610133) (lf 1117015860944044116) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911055) (lf 8117450174931155845132) (lf 16040911055) (lf 16040911055))) (node (node (lf 46730922074117) (lf 13087408144) (lf 46730922074117) (lf 46730922074117)) (node (lf 8389107741) (lf 119855089664024) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 1004421474092253204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147497) (lf 8707854076080038838292) (lf 8121147497) (lf 8121147497))) (node (node (lf 121506572230797) (lf 13690830915) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486173319) (lf 12482936890) (lf 127007486173319) (lf 127007486173319)) (node (lf 1153045214564909216) (lf 1004413780731969604) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445859000902036996286) (lf 118758665027626) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 118760544075846) (lf 13355901063)) (node (lf 129205167055019) (lf 117660831105108) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 9150503900445091135552) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712016073) (lf 7969840191345168711688) (lf 16712016073) (lf 16712016073))) (node (node (lf 5301985295) (lf 3539297) (lf 5301985295) (lf 5301985295)) (node (lf 7986405415) (lf 14630469656) (lf 7986405415) (lf 7986405415)) (node (lf 135804250415303) (lf 860280996443275272) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248952557) (lf 8707908114877520871436) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838921751) (lf 105564055535640) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 131951865233436) (lf 1564847) (lf 1564847)) (node (lf 53332555816989) (lf 122609640030244) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284696) (lf 1098981670956531748) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8117414157133615890572) (lf 1335420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745161) (lf 123158724870216) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990887) (lf 14966898758) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 8560172053591711318066) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 8560181066288524214332) (lf 1138821)) (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 16643981396) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906709733) (lf 14496292952) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3457353) (lf 118761349382226) (lf 1138699)) (node (lf 8781505959233624260750) (lf 136352529088632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 8265105225299742343240) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727060930661) (lf 9003056017858387312648) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731956873) (lf 3408241) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 918839882200645656) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 122604942032908) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867109) (lf 9002812830075578630164) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959644179) (lf 837759151358033948) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115943860034904130) (lf 100067235512366) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 121510733389981) (lf 12819185706) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727329366077) (lf 16375513124) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 9003002003250161090620) (lf 1409359877)) (node (lf 15100813457) (lf 107214866972730) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 9150404811357684154414) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1004423677276291154) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3293523) (lf 9002984000946279481426) (lf 1155085)) (node (lf 133603213598867) (lf 112159850332176) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369429) (lf 8265123241897275113548) (lf 48933972369429) (lf 48933972369429)) (node (lf 1957999) (lf 1098955282677268492) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1117004865827602456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 122605478903828) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986896951) (lf 115458653700116) (lf 7986896951) (lf 7986896951))) (node (node (lf 51129237020685) (lf 12215148598) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 112162400469046) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843297) (lf 1062954527366152242) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 8117414160427787976742) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3309867) (lf 8117513256112264724548) (lf 1105927)) (node (lf 15503646887) (lf 1080976073842098252) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 1116992771199762486) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282196226605860028488) (lf 882780298319003656) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 702640716170477700) (lf 3178845) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 499733) (lf 10469212184) (lf 499733) (lf 499733)) (node (lf 64327135043605) (lf 1008923972597448790) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 111060070252556) (lf 1974385) (lf 1974385))) (node (node (lf 85771907383428) (lf 927848735286345744) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565801365660) (lf 131949717749784) (lf 105565801365660) (lf 105565801365660)) (node (lf 138003542139083) (lf 105015306240036) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034793) (lf 909820588183601188) (lf 8658034793) (lf 8658034793))) (node (node (lf 121506840682645) (lf 1335380) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 112163071557696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876647) (lf 1004418178778546244) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 134151828045866) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40133315338247) (lf 3506497) (lf 134153707094086) (lf 40133315338247)) (node (lf 1053944578863022218) (lf 136352529055828) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339945998) (lf 1116998268757901376) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7315742763) (lf 7969876220142187741192) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3260771) (lf 11745222795) (lf 11745222795)) (node (lf 855784546461073558) (lf 1015832) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571270) (lf 891817738707189768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679251) (lf 972858889278357524) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 112163272884248) (lf 14429642887) (lf 14429642887)) (node (lf 17248559293) (lf 7379562406379015110684) (lf 17248559293) (lf 17248559293)) (node (lf 68725718605901) (lf 129757338239012) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 945863679390810148) (lf 2056315) (lf 2056315))) (node (node (lf 221207) (lf 900827139535339566) (lf 221207) (lf 221207)) (node (lf 128106595147973) (lf 113263388508236) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 1004423676470984774) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 115460666966066) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 120958896275516) (lf 1138823)) (node (lf 4362346525) (lf 1116999922186387510) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 136353804124246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676933) (lf 14967079004) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033385995) (lf 3260747) (lf 134154512400466) (lf 5033385995)) (node (lf 16174817455) (lf 864770297587499024) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020456222074355730) (lf 8855446071655795523656) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13429734148749317144652) (lf 7231790286609372577804) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10805715081) (lf 3506545) (lf 10805715081) (lf 10805715081)) (node (lf 94905178124558541550665754) (lf 1080969471201902616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48933972287513) (lf 1004410478438940684) (lf 48933972287513) (lf 48933972287513)) (node (lf 8121131093) (lf 9002857866071852417044) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537361547) (lf 918841536836894748) (lf 10537361547) (lf 10537361547)) (node (lf 125907840344261) (lf 112161863598126) (lf 125907840344261) (lf 125907840344261)) (node (lf 1008927827197264028) (lf 882810542271004722) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 114852675792889672658288700) (lf 990910671452045348) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 7527109351664846848054) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577781927) (lf 1099005865245966440) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3408215) (lf 9003074078436385194076) (lf 42333143965709)) (node (lf 1089973376418857106) (lf 119856431841296) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 1117004866096398412) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449927759) (lf 7231925394598193938444) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161436819) (lf 3408255) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 123151745450008) (lf 35738222026781) (lf 35738222026781)) (node (lf 136354476007638) (lf 1004406080929234964) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130775) (lf 129752305074196) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280084) (lf 12886237248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 119858981978166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12987084341976450695200) (lf 891816086688284732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 118758396592166) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 8707836088069808390212) (lf 4765048839)) (node (lf 15637733513) (lf 963883583041880142) (lf 15637733513) (lf 15637733513)) (node (lf 130306960629901) (lf 7527172407557188288576) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257865) (lf 1044909887320260616) (lf 15638257865) (lf 15638257865))) (node (node (lf 918820095354028164) (lf 3342685) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 958485) (lf 12214255640) (lf 958485) (lf 958485)) (node (lf 1761367) (lf 1826879) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171752) (lf 118756651761676) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771907383428) (lf 107212852920344) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564735) (lf 105563585773596) (lf 1564735) (lf 1564735)) (node (lf 8191345281055680184474) (lf 107764957872164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554777) (lf 11945787428) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572181645) (lf 15033720928) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 131954281152576) (lf 57729259987013) (lf 57729259987013)) (node (lf 942115) (lf 1044942878508122180) (lf 942115) (lf 942115)) (node (lf 8657969249) (lf 103366038880306) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 9003056051943247773766) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 1080981571400237142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717199) (lf 7600977402648716738632) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892968591) (lf 3211625) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 963865983540641816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 9127583752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 1098959680723779604) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910025) (lf 117660831105048) (lf 1677910025) (lf 1677910025)) (node (lf 581699) (lf 8265042150715703230492) (lf 581699) (lf 581699)) (node (lf 68725987057749) (lf 882796792805621798) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255332411) (lf 1062957271447273508) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319067) (lf 963877534318641198) (lf 1319067) (lf 1319067)) (node (lf 128106595147913) (lf 123158993305676) (lf 128106595147913) (lf 128106595147913)) (node (lf 8929278100447367282850) (lf 13557555274) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 8560262125584258891826) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 7748515319844572790844) (lf 155653)) (node (lf 1269903) (lf 878304194132918326) (lf 1269903) (lf 1269903)) (node (lf 1044953874296258756) (lf 131955220676686) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047258149) (lf 1004423676739420234) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143287027277828) (lf 3162439) (lf 129755928952906) (lf 9740205143287027277828)) (node (lf 11745419407) (lf 1117012567442522202) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998018190) (lf 918844283468480584) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943787) (lf 118756383326216) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120705079) (lf 900819985864507416) (lf 8120705079) (lf 8120705079)) (node (lf 48934106603545) (lf 1044909887320743944) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880243) (lf 7231925398996240449556) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893705) (lf 13087244312) (lf 5972893705) (lf 5972893705)) (node (lf 1663171) (lf 9150503880653881835548) (lf 1663171) (lf 1663171)) (node (lf 68725718556749) (lf 1004418176765280294) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 13556596772) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3522841) (lf 8707809062073997606972) (lf 1335435)) (node (lf 4362346513) (lf 927843788759089210) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 131956428636256) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986815079) (lf 15838576735) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3457359) (lf 127558113624156) (lf 13624254603)) (node (lf 1466419) (lf 85771570872336) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 963882476215369804) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057823949) (lf 8707529812508821061644) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 963880277192015896) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526426767385) (lf 9396019212) (lf 66526426767385) (lf 66526426767385)) (node (lf 16645005554) (lf 8117450179329202356244) (lf 16645005554) (lf 16645005554))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 12550627467) (lf 12550627467)) (node (lf 918844288368394372) (lf 123156980039726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 778331) (lf 909832140035276850) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 1099005860212703268) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 115461874925636) (lf 9463472261)) (node (lf 1466531) (lf 1117002671837872200) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 8855301946572114755638) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454243913) (lf 76974940848136) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 86321394720907) (lf 3277145) (lf 86321394720907) (lf 86321394720907)) (node (lf 958515) (lf 7084369458605781860368) (lf 958515) (lf 958515)) (node (lf 51133264076821) (lf 1117010363385823316) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194287) (lf 9002857861673805905932) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190509587) (lf 9663963152) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362575901) (lf 1117010363385823256) (lf 4362575901) (lf 4362575901)) (node (lf 51133398278219) (lf 9932890132) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 8117540251321749930004) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186389) (lf 13423370312) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023060679) (lf 105565599039546) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764448) (lf 1004423675799896124) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2023615) (lf 107763548586026) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9003056050843736145988) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 1117005970372755534) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854107422429315212) (lf 900825486912454720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 8560090965708674318344) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301723147) (lf 3473761) (lf 5301723147) (lf 5301723147)) (node (lf 11363716799950563344404) (lf 13825064984) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 119311441748167) (lf 105012487553032) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194349) (lf 8707836057283482812428) (lf 16175194349) (lf 16175194349))) (node (node (lf 3691192343) (lf 100066497314840) (lf 3691192343) (lf 3691192343)) (node (lf 1581247) (lf 117658213859356) (lf 1581247) (lf 1581247)) (node (lf 53332555817045) (lf 1564708) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185305) (lf 12616957988) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117414157133615939732) (lf 16107724912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745221) (lf 13422461000) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 909835982755938374) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 7305793456577180106802) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 8707746011679214305340) (lf 155659)) (node (lf 1564823) (lf 918841538581725238) (lf 1564823) (lf 1564823)) (node (lf 1044953874296258696) (lf 14630469716) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7852564549) (lf 14093639762) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3293511) (lf 9002983996548232970314) (lf 13490004101)) (node (lf 131403384971431) (lf 123158389555296) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 1008916274136907848) (lf 63228026216531) (lf 63228026216531)) (node (lf 1941613) (lf 134149546344456) (lf 1941613) (lf 1941613))) (node (node (lf 1224996691971768328) (lf 3342701) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 991257) (lf 1080963973643681816) (lf 991257) (lf 991257)) (node (lf 66526426882121) (lf 860268902083624972) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056519836713138) (lf 7969795161945964691476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378251) (lf 13087506460) (lf 1946378251) (lf 1946378251)) (node (lf 55531042054213) (lf 981870488995971100) (lf 55531042054213) (lf 55531042054213)) (node (lf 105180088500219139439820828) (lf 1099000915765919782) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68727732019261) (lf 14764703780) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 8707836083671761879100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 1008913531397734458) (lf 12953329821) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 16107143280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 16375513183) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3195219) (lf 134155988795496) (lf 13624369291)) (node (lf 92487031319406406267060242) (lf 102264245534736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133264076883) (lf 112158508220492) (lf 51133264076883) (lf 51133264076883)) (node (lf 131957302051020) (lf 9395535884) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 112155823800344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 103972048137830297449857048) (lf 1004423672578670604) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 107212853706780) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 102266795671606) (lf 1630279) (lf 1630279)) (node (lf 1827035) (lf 1004418177570586674) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 7231925408891845099558) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 129755526299716) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 963882483530252364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 9150485880549023481910) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040712) (lf 7231790284410349322248) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112709673787525) (lf 3473755) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852154917) (lf 9150449830861283524624) (lf 7852154917) (lf 7852154917)) (node (lf 64327672045637) (lf 123153624596564) (lf 64327672045637) (lf 64327672045637)) (node (lf 16040911023) (lf 8707745985290935238668) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704458261) (lf 878301992559493136) (lf 5704458261) (lf 5704458261)) (node (lf 106115557187741) (lf 1080987063388209176) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510733439179) (lf 1099000914557960212) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077785) (lf 9003001981259928535060) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719730843) (lf 13691805772) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489772093634) (lf 131953878499386) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 843877) (lf 13154902084) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 120957688315946) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 120959567364166) (lf 13356032135)) (node (lf 837765199679471754) (lf 119859854393428) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028197556239) (lf 918839885421969472) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579048063176) (lf 8560136001704948105224) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956875) (lf 3162467) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 15033171992) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 860285394489851912) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952553) (lf 882786895388770324) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159251) (lf 107215269134360) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 136349911810076) (lf 1581121) (lf 1581121)) (node (lf 51133398294605) (lf 122610042732580) (lf 51133398294605) (lf 51133398294605)) (node (lf 1121531563521933528) (lf 891820483057057828) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 270363) (lf 1597564) (lf 270363) (lf 270363)) (node (lf 12101532535098123534344) (lf 131954818023496) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1892547) (lf 1004418178912763974) (lf 1892547) (lf 1892547)) (node (lf 1157561459784024256) (lf 9002893911361545863218) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 111063291478076) (lf 1204357)) (node (lf 1318945) (lf 981891933365026870) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1015892) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443580645) (lf 14967046232) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3162443) (lf 120960372670546) (lf 2885787659)) (node (lf 1581231) (lf 702640708586242064) (lf 1581231) (lf 1581231)) (node (lf 102157552558725185994768402) (lf 9150548940839411433544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727060930637) (lf 666609713080860684) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520417976457) (lf 3441009) (lf 88520417976457) (lf 88520417976457)) (node (lf 33539064487979) (lf 927847081589604376) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769429) (lf 1004393985764278284) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867093) (lf 7231970434992514236436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107127827) (lf 878304192388087836) (lf 6107127827) (lf 6107127827)) (node (lf 97926681079912863791333380) (lf 102266258800686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890863261) (lf 14966669354) (lf 123709890863261) (lf 123709890863261)) (node (lf 68726792364093) (lf 972892974139195428) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 9003056046445689634876) (lf 2483101701)) (node (lf 15101075617) (lf 1116998271643877440) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688581) (lf 7527136368864564609070) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911047) (lf 1098993770618060882) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559947) (lf 3391829) (lf 9003002015344788996178) (lf 15944059559947)) (node (lf 837769598262853778) (lf 113259361976336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 981896877275037772) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 113255335444504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930377) (lf 1004393986301149204) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 118757188632596) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 13087719478) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 113261912113206) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 12987084341976450695256) (lf 1062972119552196658) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105567) (lf 8707709970787567370278) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 9002956971651933814852) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1117004870861127756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 8265123229802647207990) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803303) (lf 891787497707962376) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7526974222789667537028) (lf 3195229) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 958525) (lf 900805692213133336) (lf 958525) (lf 958525)) (node (lf 102762974726248130400632900) (lf 1117015861212676192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 8117477196528920117260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85771907383428) (lf 107212048072720) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565801365660) (lf 95667980976156) (lf 105565801365660) (lf 105565801365660)) (node (lf 121510733373595) (lf 122607492284452) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121032793) (lf 11408850980) (lf 8121032793) (lf 8121032793))) (node (node (lf 103914654638221) (lf 1597524) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 113262583201856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942183) (lf 972885278027612228) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 9003001993354556440618) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 40133852209159) (lf 3522881) (lf 9002956972751445442630) (lf 40133852209159)) (node (lf 8633913991695749628042) (lf 13087244372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 8265105220901695832128) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960523) (lf 8560172030501967134728) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161190) (lf 819750793317302296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191327264458147414166) (lf 1004411577682149384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896947) (lf 990873288056274964) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429905047) (lf 113262784528408) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151776) (lf 7527172387765978988572) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 51133398229021) (lf 134153237332004) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615731) (lf 972885277557686308) (lf 8389615731) (lf 8389615731))) (node (node (lf 221199) (lf 918841538044854318) (lf 221199) (lf 221199)) (node (lf 110514274869385) (lf 13690896460) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 1062972120894373958) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 118759201898546) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 127555966140476) (lf 1204359)) (node (lf 6509830173) (lf 107214598537270) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233316286277107722) (lf 123159932829786) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547845) (lf 15570821224) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3293515) (lf 120960775323736) (lf 5033517067)) (node (lf 1581201) (lf 900799095143333904) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 9150593976835685220424) (lf 133605361377491) (lf 133605361377491)) (node (lf 13429788193594314408012) (lf 7453151215494289850380) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 720655664502898824) (lf 3539313) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648939) (lf 1116998268757737496) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426865689) (lf 891817738975625228) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566549) (lf 7453367392674450538516) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 12550643867) (lf 12550643867)) (node (lf 112713432342661) (lf 113261375242286) (lf 112713432342661) (lf 112713432342661)) (node (lf 121510666272924) (lf 1004410480989077554) (lf 121510666272924) (lf 121510666272924)) (node (lf 114852675792889672121417788) (lf 1044953867785797668) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 9002902928456405270596) (lf 4630618117)) (node (lf 352291) (lf 109964249694280) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 7379562420672666271798) (lf 51132458688525) (lf 51132458688525)) (node (lf 15503777959) (lf 1099008064269221996) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3424599) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 123154966773776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 981897974504915022) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449731119) (lf 97865930522636) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 136347495596056) (lf 68723839311931) (lf 68723839311931)) (node (lf 136354006221000) (lf 882810540257738772) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130743) (lf 134150351650836) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 123157516910646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12987084341976450662432) (lf 1004411581171810364) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056415) (lf 129753513033766) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3522863) (lf 9002983993249698086980) (lf 9597689991)) (node (lf 1908873) (lf 981897979403911246) (lf 1908873) (lf 1908873)) (node (lf 1062970472097464516) (lf 7896107289032050409536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905372803301) (lf 1098953083654012936) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918820095555379332) (lf 3318163) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4093943829) (lf 12482723864) (lf 4093943829) (lf 4093943829)) (node (lf 48934106587207) (lf 1564767) (lf 48934106587207) (lf 48934106587207)) (node (lf 1657395039200723052) (lf 120955675049996) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10470203524) (lf 286744) (lf 10470203524) (lf 10470203524)) (node (lf 532543) (lf 109961632350236) (lf 532543) (lf 532543)) (node (lf 9224371956933029675162) (lf 122608700391460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456473) (lf 972875381952888868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121508719730837) (lf 15033983072) (lf 121508719730837) (lf 121508719730837)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 1044942872669577284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 7748479285549995622450) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 115462277578826) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 1117010368419266646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532684431) (lf 918844280784126024) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 8560181037701221892104) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842263877932630150) (lf 3228009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 532535) (lf 1008901980485435416) (lf 532535) (lf 532535)) (node (lf 1777753) (lf 14966390792) (lf 1777753) (lf 1777753)) (node (lf 16846332147) (lf 7231871355800711905300) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677893641) (lf 119859854393368) (lf 1677893641) (lf 1677893641)) (node (lf 614467) (lf 900805695703154716) (lf 614467) (lf 614467)) (node (lf 53332555767837) (lf 1004410480183771174) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255135803) (lf 1098986069003108388) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 1319063) (lf 1319063)) (node (lf 128107668906181) (lf 131955086458956) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 13556768842) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9002983983354093436978) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 7969876248729490063420) (lf 286725)) (node (lf 1564827) (lf 864791194952532022) (lf 1564827) (lf 1564827)) (node (lf 972888033719779464) (lf 136353267253326) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852630117) (lf 1062972121162809418) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907719) (lf 3211591) (lf 134153975529546) (lf 9731907719)) (node (lf 16040452263) (lf 119859854671962) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 927851480038883400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 120955406614536) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224988445433233416) (lf 3195245) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120623129) (lf 100061195714584) (lf 8120623129) (lf 8120623129)) (node (lf 53332287348809) (lf 1062954524547579912) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315731) (lf 7305712375291212873748) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054144109948558278664) (lf 10469269532) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1728707) (lf 963856087936303132) (lf 1728707) (lf 1728707)) (node (lf 51132995575837) (lf 1004421475300212774) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846119099) (lf 1062960569982205988) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3375389) (lf 9002956967253887303740) (lf 1597579)) (node (lf 6509830161) (lf 927848738104918074) (lf 6509830161) (lf 6509830161)) (node (lf 129206509461643) (lf 136354475212896) (lf 129206509461643) (lf 129206509461643)) (node (lf 7047274567) (lf 15839518828) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3490127) (lf 129757136912476) (lf 11476787339)) (node (lf 7717969971) (lf 8264843985735028801552) (lf 7717969971) (lf 7717969971)) (node (lf 1089988771729391762) (lf 981896874993287244) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1080994218402152652) (lf 801717702841630732) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5570256915) (lf 3449251) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393243) (lf 1008916274136809496) (lf 138001394393243) (lf 138001394393243)) (node (lf 103972048137830297584173128) (lf 14966423564) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136355885498596) (lf 8560172037099036901396) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14698111115) (lf 1080971123422527516) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 131953073193006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778327) (lf 12819251250) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 1099008059235991588) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 118760409858116) (lf 10000343173)) (node (lf 1315106069256880132) (lf 927853686511222860) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625468941) (lf 9150449851752004452406) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528037642341) (lf 7969624018563054534664) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112709673787531) (lf 3359067) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094058533) (lf 9150404794865009737744) (lf 4094058533) (lf 4094058533)) (node (lf 64327403610181) (lf 1008926169741606996) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943823) (lf 7453367388276404027404) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946361877) (lf 10939924496) (lf 1946361877) (lf 1946361877)) (node (lf 8389140541) (lf 117656066375704) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608357357961290) (lf 14966489108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577650871) (lf 8707836061681529323540) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 13690830883) (lf 121506572230805) (lf 121506572230805)) (node (lf 118210990497927) (lf 112162668904506) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005191840) (lf 1099000917242314812) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1958111) (lf 108863060230186) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 111063962566726) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 113260637421646) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970472097415308) (lf 7600977398250670227520) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712081641) (lf 7231970428395444469768) (lf 16712081641) (lf 16712081641))) (node (node (lf 3154239495) (lf 3490145) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 688152) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 122604673597448) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175194345) (lf 9002983962463372509196) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838675991) (lf 107214597963800) (lf 5838675991) (lf 5838675991)) (node (lf 1564859) (lf 119857237147676) (lf 1564859) (lf 1564859)) (node (lf 53332555817037) (lf 778276) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302812360920) (lf 972880879511109668) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8117414157133615939724) (lf 16644333688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166948361) (lf 117661166649416) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 13289119814) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 107764085456946) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 9002893916859104002108) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 927848737836482614) (lf 1826967) (lf 1826967)) (node (lf 1044953874296242312) (lf 15033172052) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7852564517) (lf 14966997074) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490069641) (lf 3342663) (lf 8707854105766852788298) (lf 13490069641)) (node (lf 131403384971407) (lf 1117024662070427760) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618214931) (lf 1117002666804412488) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727060930667) (lf 8560262102494514708488) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 79724190736521) (lf 3285391) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120705049) (lf 1116992771199516696) (lf 8120705049) (lf 8120705049)) (node (lf 48934106505241) (lf 1004384090159480844) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007157) (lf 8117369114535909539860) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 878297595318222876) (lf 3959660571) (lf 3959660571)) (node (lf 55531042086981) (lf 9150593952646429409308) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890977997) (lf 860285396771553322) (lf 123709890977997) (lf 123709890977997)) (node (lf 70926889492541) (lf 15570108452) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1089541) (lf 3359007) (lf 9002983988851651575868) (lf 1089541)) (node (lf 15100813469) (lf 1080971125435793466) (lf 15100813469) (lf 15100813469)) (node (lf 8634058123378647646346) (lf 16644014200) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577798375) (lf 16376389748) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3227987) (lf 134156257230956) (lf 13624500363)) (node (lf 102816619585683) (lf 105562780467216) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369477) (lf 8265105227498765598796) (lf 48933972369477) (lf 48933972369477)) (node (lf 130307833233612) (lf 990868890009763852) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 963882476215304216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509769) (lf 1044957718492545036) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 111060607123476) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025421) (lf 11678277678) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 105565330604086) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827031) (lf 1004423675128807474) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 97867675353126) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 134153572876356) (lf 13221666949)) (node (lf 12282355879) (lf 981896882039767116) (lf 12282355879) (lf 12282355879)) (node (lf 130306960629963) (lf 963870381587464246) (lf 130306960629963) (lf 130306960629963)) (node (lf 13282196222757368004680) (lf 81372987424776) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112710479126669) (lf 3490139) (lf 112710479126669) (lf 112710479126669)) (node (lf 7852154901) (lf 7527172381168909221904) (lf 7852154901) (lf 7852154901)) (node (lf 51132995510293) (lf 8265123247394833252438) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040714415) (lf 108861046964236) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704491029) (lf 878304191582781456) (lf 5704491029) (lf 5704491029)) (node (lf 105565801365660) (lf 1117015860944044056) (lf 105565801365660) (lf 105565801365660)) (node (lf 138003542139091) (lf 122606686879780) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121131113) (lf 8707908119275567382548) (lf 8121131113) (lf 8121131113))) (node (node (lf 88521223348365) (lf 13825761358) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 12483264570) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 876645) (lf 13154115652) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 127554758180906) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3440961) (lf 127556637229126) (lf 1122313)) (node (lf 1053944579064422562) (lf 123158389325908) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339946054) (lf 963875879145603136) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3195235) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 16107044888) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 882810539452432392) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153054011731837160) (lf 9932406804) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 109964249595928) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 10469998620) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68725718605909) (lf 122610311200804) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315186392) (lf 909834881834975268) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 270359) (lf 878301994572759086) (lf 270359) (lf 270359)) (node (lf 12101532535098123517960) (lf 136352864600136) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892515) (lf 1004421477447696454) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 108863597101106) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3440913) (lf 9002920938456868274236) (lf 1335429)) (node (lf 2214830105) (lf 1008913531129298998) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385855918146) (lf 123159664394326) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638241477) (lf 14765514844) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3195211) (lf 127557442535506) (lf 5033271307)) (node (lf 1433745) (lf 9663873040) (lf 1433745) (lf 1433745)) (node (lf 102158438002440724053245970) (lf 963880279742267464) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110016824881924623630630988) (lf 6124985642184786214924) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731940489) (lf 3457393) (lf 9731940489) (lf 9731940489)) (node (lf 33539064422427) (lf 963875879145439256) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287332377) (lf 860285394758287372) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389599349) (lf 103364025614356) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107389979) (lf 864780749122306076) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 105564793733166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123160135155916) (lf 1098983323848310826) (lf 123160135155916) (lf 123160135155916)) (node (lf 114852675792889672658419804) (lf 990907372917112868) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 108864805060676) (lf 4630585349)) (node (lf 1008911880453062800) (lf 105564056027200) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551710789) (lf 9150449847353957941294) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3424597) (lf 9003002018643323879512) (lf 15944059559941)) (node (lf 1089973376620322978) (lf 9664364560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 9150593979034708475980) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584210991) (lf 93467883945996) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 117653516222488) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570696) (lf 860285395295158292) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130803) (lf 120956211920916) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569869) (lf 12483584058) (lf 51131384569869) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 12214501430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517664) (lf 1098983324385181746) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105535) (lf 9002857875967457067046) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 8117540277710028996676) (lf 2617319431)) (node (lf 1368201) (lf 112163273277516) (lf 1368201) (lf 1368201)) (node (lf 121509793800333) (lf 981884782647132214) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145191) (lf 9127100424) (lf 16175145191) (lf 16175145191))) (node (node (lf 918813498284261508) (lf 3244381) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 303125) (lf 85767544340504) (lf 303125) (lf 303125)) (node (lf 102762974726248130400632852) (lf 122606687084582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186217) (lf 8707773006888699510796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10470203538) (lf 963877532305375248) (lf 10470203538) (lf 10470203538)) (node (lf 12685099164) (lf 100066027552796) (lf 12685099164) (lf 12685099164)) (node (lf 138003407855819) (lf 105015977410596) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943320) (lf 846774590507466788) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121508719763613) (lf 14362894422) (lf 121508719763613) (lf 121508719763613)) (node (lf 1646665) (lf 12885590080) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 1004421477313478724) (lf 843843) (lf 843843)) (node (lf 8658034801) (lf 7231970451485188653106) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 8560262136579375169606) (lf 13745036271621)) (node (lf 1433647) (lf 981902379597906006) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 9150593972437638709312) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255266891) (lf 9002893888271801679880) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222791) (lf 3342691) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161174) (lf 864786790262095896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 909832137216704520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255332403) (lf 1044916484390027284) (lf 8255332403) (lf 8255332403))) (node (node (lf 963870385950048390) (lf 13086916632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 900805693018800156) (lf 1597507) (lf 1597507)) (node (lf 68725718605853) (lf 134155384815652) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 990899676335603748) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 927848737299611694) (lf 188431) (lf 188431)) (node (lf 128107668906183) (lf 117661435084876) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990851) (lf 1098987173548294214) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 127555295051826) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 129754989428796) (lf 1335431)) (node (lf 2214797329) (lf 864793393975787578) (lf 2214797329) (lf 2214797329)) (node (lf 120410416455883) (lf 131956025983066) (lf 120410416455883) (lf 120410416455883)) (node (lf 1099008067021611204) (lf 15570108511) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9597722763) (lf 3342667) (lf 127557845188696) (lf 9597722763)) (node (lf 1974465) (lf 79170474541072) (lf 1974465) (lf 1974465)) (node (lf 120410953375891) (lf 1008916276016054344) (lf 120410953375891) (lf 120410953375891)) (node (lf 13429788191944845590604) (lf 81373255860236) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 105561438289944) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 1004411577950584844) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434676557187077582389332) (lf 107762072190996) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698127515) (lf 107212853379100) (lf 14698127515) (lf 14698127515)) (node (lf 125907571875973) (lf 11677630510) (lf 125907571875973) (lf 125907571875973)) (node (lf 123160135041180) (lf 891817741525762098) (lf 123160135041180) (lf 123160135041180)) (node (lf 114852675792886373586534460) (lf 1098997064119549988) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 111063828348996) (lf 2483200005)) (node (lf 417827) (lf 963880284506996808) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 864791189650931766) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 1099008066416705644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 499763) (lf 131951059927056) (lf 499763) (lf 499763)) (node (lf 64327135158293) (lf 8265123242996786741326) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194347) (lf 103363488743436) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 8322187288) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454570696) (lf 1004411578487455764) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577880279) (lf 7969939277134040809492) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663780156267462668) (lf 13422362659) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 131953610063926) (lf 118211393167559) (lf 118211393167559)) (node (lf 141302345474265) (lf 12819333180) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056383) (lf 134151559610406) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 8707854102468317904964) (lf 10134560903)) (node (lf 15570616456) (lf 981897981551394894) (lf 15570616456) (lf 15570616456)) (node (lf 990904631520952460) (lf 8265042170506912530496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175145189) (lf 93467615510536) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 7852236837) (lf 12885426200) (lf 7852236837) (lf 7852236837)) (node (lf 47834326425623) (lf 860264503768612872) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657395039200723048) (lf 127552744914956) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1237015) (lf 1335320) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 112160655638556) (lf 516155) (lf 516155)) (node (lf 9224371956933029609626) (lf 122608834625572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 990889780730806308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730829) (lf 16107044899) (lf 121508719730829) (lf 121508719730829)) (node (lf 57730333745223) (lf 12885917760) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 1062972120760156228) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 7969840214434912895026) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740205138888510980100) (lf 3260741) (lf 118760812511306) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 117660831416406) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998051014) (lf 7896125307828606435400) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906726091) (lf 9002902895471056437256) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 450585) (lf 1116988373152940056) (lf 450585) (lf 450585)) (node (lf 53332287348821) (lf 945860934235734024) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662547) (lf 91269397528596) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945329673) (lf 123158389325848) (lf 48929945329673) (lf 48929945329673)) (node (lf 680003) (lf 918820091528314908) (lf 680003) (lf 680003)) (node (lf 68725987057741) (lf 12819152934) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 13288128548) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319055) (lf 1080971124630487086) (lf 1319055) (lf 1319055)) (node (lf 119310502109321) (lf 136353133035596) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315726437) (lf 14966931530) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 9003001997752602951730) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p30702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b42ad455f8b5a157a2e2c5ab0b89170e2d585c28b9316ac2e451af870646ba8cac387232941de1219076a20f16bc883512d848a44b2887c369221d46fe02790dca37b185439151bb83ba055a8dcc8e31047249c41151b780820e5a8dac5eb0e4522fe47488be9243220449051b38502029c13851b18c7618cc3b448fb8c3623ea148c7cb0522084a8d7c06d0c7a0f52079c0f701e600b21cbc379072d46b68d684b10996131c79051ada35a12fc25d8f22a35b3cfc2699050894f0e1c25341ef8fb2169c8d4848b118e232449c893311be22ec42881ef09c146ae10e88eb037620b643b882ca33b08a48ce51a9832e1df42458548a31f463c7b98eed09723dda2dec5a30b790ea602483a8a34f147428a850316811afe36086bf0bf524964938924a34b3cac82e84b320a9468e7a69061097a42d2253c70b094d46862d78743078a13e28cfcf1b204e12f480744a78276129a8cec5a30fbe16e489b836ea337012c87f510b809a442a198c36706610eae22483aaa33304c425451978b5e16ac29d51958b5a16bc25151938c7618dc3e55191870e04c4253518fa31e3bc425a8ef4a31f133c25e8f96a31b0e1c253518b8c4e016432791898102461e480880591ba2012876c38307ee18c41e84855a1da21528c2c0e104f90cce1b38332a30706740f350778d1602bc13950598c06193a131c23d012a098a366c6cd0d9217ea81cc23d012a099a2e5c7e70b953ba6774905907c640e2774c3e907ba41da649c52519253276288850b0a1e327276ac18502fa3a82763cec71daa3b2c21b8ee89dab3b1c76a84351d993b5e1f48603072d3b5621d8ec79dae3b542208ec6a3031ee43d7876ea2ff1f443cd489d86fa19e444e917aa0bf10f421c905ea2fb00f48bc517b847a027413351798c120e62440c8dd110145de37686e70f9545d630c8722a2e7220c40fc869103d45c62f485eb0f1145be2f085e30f11214628a85b8890716ac078848290330d943f5823506e91cce3f585c88313089c3ed85a30d6e0d8c070831311be239449c8919105e215449b8819122e45b413e810902161b7436f82610c52015c04a80310ce617fc133885310a2237449187f911e2211c00785dd049a05a439981f90f5a06243b98332a2db1adc1b180e104f515ce3e887770d2a15cc3ce86dd122724c44998912a2d7168c3ed85baa2d30e5434a864ca2cf213441b5165870616c42d783d4a2c31fac8b0485f9256217a8b1cbfb0d2a30a28b0c5ab046a172a8afc0f1023945768ae904d0c1a42ba8aec6070c12413a8adc13b09554566400887aa2af13fc2858b2ca2ab00dc1ca51538706019c07d83d4a2a3411c2228edaa29f02942154cbd893e32f28a6c5af0d6200b40cc8212a29724e442a51498402084408e51478b4616ec0dc914591c20376499882881b3036400980dca283450c8269141207d450e8a18439086e3b828a1d085088a3b4a8a0c43f086e3b22878c5b101f643c289fc0a5085d44f689e904d08863b8289ec441088e3b2289dcedd214e111482451398cfe1aaa89bc87311cf23a447351358096439c01651338efa065c18d513186ce1e1435f87caa25f16b41b387870f9544b6385813b057107ae37d85fb0e721c9a0f4c1e903f607aa895c62b00b60eea894c07f224f20e4400c92d100144960978771809607640a9476d8ee21ec43b65123921220ea886c5e50bc64432890c791088e1a7a88fc7f110f14476338869aa237011408b80d6a23319cc34d511781a6070c0e78212a22b21f4484c9231211444e0ea811501a51fee44087fb222320fc123510f8e8e05d417b510d8a9a12a244ac895125621e2885c4570755442638487870575441e3a3817509ed441610e81f90b7220bc49c88dea20722544958808a2031d643af87ca82bb01341d3415782ba00540ab50ff8146034a87ec5ab0b9543de3ae87650f951a861c290f68d3b1a842e7869ca1f7439c0a950f98ce210ec34f50f78d1602bc21650f587020ff41d450f382a6008c873811901a5439e096812b0425001e31480071087193c8738842a1e31b3c24150ef8b621b3c24343a587020e92865c2452195212e2d884828ffb1ff4425488d91ba2232876c939122143ae4958894910b0e041d547f18fe22212003c007000218a412550e9910a439e49588f8a1bb0e0486e4f538ce619c47a9484d92562132458c887112d1fde3fb88b0a1cb189c1dc48fb88aa0eaa3fac7f511f5221e3fa8886a1c70e041d4489d8836227442950e18d3e22544958904a1bf1f4436f50dd8c3a0eaa86dc12f02b522763fd889c908b2114496884ea1b324ac42150d79246214286ac6290c9d434e098815aa1a32394867c91910311ac60b7817300591ab635885e10d59311e0b8816d00592c76070810a86df0d741b7472b810e022c01647258e56178c3924b0f961e2c74186830116052c765878c4705fe2c72587c30b05fa0c2458750cd8a2e145427f8b44a19704bc38082b8a19307f410181e69fc707fc10281e69cf70f6c1f483e51cf5091e11c82469ec309042f582b104a93d5e7b08f569ed73dac15f82d11eb53dae7ed82c11ec93d5e7ab8f6b05823f8a7b0c2d5057e0b447b050c7949e122c52650c58f6e1ebc0ce83309eaf0b1416c8f56a18701940348212a17b013485e50c18096056a85fc4af09823d0285ec44d0755) (ReplayFast.packedGroup 6 0x2044441521784ce015c00788528287050c90b52778c9e49d63fa887aa4e708bc91a524786ce491a938d1cd0b7149be02483a4a4db04bc935c04702b149a62f085f10e4d499e15086aca47348e423943c3878612120dcc1490371499646488e0a4c708bc2ca9234a4c30dbc0de882b10e5497e0718108a2d31a548b4419b9172237c2de41998332066c395525d8196453292dc199033600b292cc19f03cd495e37f9190a4ab0bb415c5253a19e20c2928c9110db9493e34f924d90222432925c73f0f95492635e8472a48f1e0419887058e0a1f2a922c6bd04f5490e1169182a483193c91fc7f5107148f63c28332a4771ee427b516981c21adc8b45239a3ba042291bc5830fa616ea91ac7e70b9148ce340826e90db1874871479d8faa0dbc3ce891f10d9224e44988e4a46322f4271522f80f6042a405c7f5101547d611491f4a3d347a436e49358d6e24d2916c7f5120d48ae2088472a45301341d249358fba24d2913c823102d489603d8521021a488e86885bca443452c409521f8efa104c2a5521d988e0be290dc0eb08e948663c38560a42f062c0dd52158b3e157a909c0e308ea0f8c36f5211809603528fdc36f23f6042249ad1ff23d61b72416c82d1269473e8e785baa41f186c1d1520d845e16542e4520b833e157a904c4bf2089481e31e83d2a40b081408e5203832215dc900c7770a95209611985c88f4b06a43c3855e8dc3061c41288d08db71b843d286daa3ff086c8fec7dd06dd47ee40d8872a3f31f7c1b751f791ce216a8fac7df06de44dc2dd51f3a19e042a8f8c9170dbd47be05280daa3db1ad41d78474a3d721d448e51e9a3c216f28f3c1910eee47962458548a3c716ec8f0c8e71235477e8aa810aa3bb228440951db8d7a09f28ecc10b23af455436f51d58fee21fa8e9c7770a91474621c8f70a39f1e748e6c91f11c1472e8e091c9a1a2042a8e3c46708c2107c2cc51a991e6237a8d2c7f911bd462e05380af1095461602e805f042545f60078832a2f307e447a516982121b748aac81d1239451e36186eea277038c08551218fa6160c2dc5117922e1b72889c13b0e160aea882c01121e700740ad418986ce0622872c5ff22d1417e02590f285230dac1484ed78096445a49fc5a3220907be39781ee927b0f8c8c5493b843a451a49cd1ad234921463ec8850926f181c8904933a27a44ea498c5a5235124b621f905e925711148be4927806e3b5a44ec09d11390eae1c283aa92470d8c8c247338b561cca48cc37922f123a61bc915491bb0dec87248cf808a444a13dc36304f5099e11e826684cb08f41324877844a2c722ddc5a30b750ed61bd83b487770dec1dd424d84760932125c23b049509f61b1827c88370df420d427986c609e2156c23f05590e561bc839487270de41c9439986f20e6224bc37f092d0ede1bd83b687730dec1dc43bd86f60ef2249c37f0925126e1bf849a892b0dfc24a454b8b4a152a239c5a908e5151e2d28546905f21dc417487590ee21d242ec87710b9209643b8824903b21dc40e41f991d207e2415c8e91055229e47488a690d323a4467481b91d2206a420c869108120464348810900f21a4403400f91ba003a407c8dd101d22ce46e88b2922f246448b48a592322292449c9191125216648c8858916f249c45b4861924e218245ec927117922464938890923f24cc49848c99266232245ac933116923ce49c88f28ff324e43fc48c79272231a45cc9391171228649c88a090cb24e4432490f921e247a46cc90f11b1231648788c490c7243c43148d79246235a44cc92311312036491880c918724b446148ed925623b23f7c92b0fdd22ae49588aa8f5b24fc3d648f792761eb247ac93d0f5923ce49b87ac8bbb23cc2ee48f191e21772477c8ef0bb923b647685dc906b23dc2ee483391ea17720fcc83303f120c641881f8905f20d40fc47f9905e07e2007c7f9001d1fce3f9800e8fdf1fbc0074829843a168c2dd88e1126620a40c781bb12621de43cd88df12722194167831aa38b119c21751c3809e221218dc35f063515262d2854889c3169c27044e38b4e138a238c5a908e111be2d4846e88eb16a423a441986fa106220ec37d0839105e1be841689330dfc24c45b98b4616e22dac5a30b6916de2d185b6a17f132485f51b3848646ca47dc38111f50ea61c083a88b9716ac2e5510b8702442a8ccc38723314706113916aa2f719e48bd514f870a453a8adc70b22b544fe1c2913ea2130914884513386be44ca895c37b225505761c0815ca1eb185c87a429386d60a4a243c5b1090d09b6121826c84e3090c138426f848609ba85ec38521790e9e1c083a68ab316b42ac43a387020e8a218c385086110ae1c2842a88530e1421444818b62120223fc5b108fd12162d8848485eb0da417a42f986d20be217dc36905f5128e1c384a2866b0d9c19a432f86ce0cba196c36706590956120825484e7090c13942b5848a0ad215cc245057112ae1c384aa894b0e1c25243d387060f4a27dc5af09f513e62d784f889ef16bc27b42f386d20bca17bc36905ed0af612282bc856f091415b42bb848a0aea13ac24304e90f561c183d487a30e0c1e843cd87060f321e7c383079d10b61c2842c885f0e1421744a9870e12a2279c5af09e513d62d784f486eb0d941ba45c78b56171a2b0c5ad0ac115762d6855c8ab7)) (q (ReplayFast.packedGroup 6 0x740ac483599de4cec6db88351b62010c12388390fea4be467bc7490e4908fe11f82d91ac922fe6ad82cd1b3508fe11f88bf1c3933b602c817d010122fe99d8835117e33bc6a98db30086091c686825719d933ce686824699df0d9c1b4836b19d70adc15a85eb19cb007412a48bf86ce0da46f093111b3520d61b383691b3e4c446fb42a987b60fa4154423f847e0b046b842a7812a030211fcd4119ca08fc12b8cee847f08fc12b8d06847f0a9c67988bf047e19cc675423f854e33cc11f86f10df220d2679c25719ed30ee3fa864c906b010c99d836906d6095c6798cff07b6091c41f8881072a11042228d031aea337a11fc04306f230ec11f8834854f010c1bc8c3b047e10dc33882a7106b20d46cbc841048d30ee99d836906d61884313825500c233ca154c25719e50a9e1b3836905520a9c61d4ceb84ae33aa672cd4104ae33926a0cd411b1f4cec6f34d419a8235926bac54d014a12a4217801d0bd20952686c03707c620fc44088e9088a10dc6864d419b9a35d41f18d4111d135d601a862707c601641b58365110621ec40387f500fe193407f86d30545350601a8e23088a10dc1238d0d8c4e0f8c02c8837107e20e43f888050fea2374040807f0c9a087c07186d5247122fe1b3836b0def1a2c05782748deb189c02c823f0ce6091c41b883f10721fc447688050fea23741dd86f90dee1bd4040864d0c9e1ad495f87d7117e23d2685cd7f26760d9c1b4836b1a1a177c2fe85e10bc6185c30e861b04aa014c00d801d00c209d415e8d0b1b4a0f5c6a08df71c7636dc6ba8e3d1b2e0dec313823f006a19cc12388370fe223b41dd86f909b6463471a4d4187ae0d9c1b482bd06d609d46d58d9f1aa636c46c78db306f6189c11c80350ce6091c41b87f111da0eec3798d409b570b346b24da59afe34341b583690bbe095400883a49a17342c67282cd19d923be477864e9ac309646bf4d0d9a1a35fa68bc25908193446893824683f316a407581f895332a641828a9a9a1b4cec3e4821106d20dac44283a30022004c00a802f009e012402682550bd217ac310865b1a1a12142164d0d86ce0da415e8d0d1a220df404b8d4319f2379c1eb8d6500b20d9c1b482bd0472345c3f887ef077604940918d4189b646346d54d17906e091c16586051b6134466a08d6105963692686cd0d1a2e0b2c688533b86d20dac99cc63d00da095299bc5e90036095289fc67f227d4cd60c28080a667189c1da53318a9a44fa997c4e5265b018c1e9532b813a19e420e532983560d52993c61d22154c961a18bc4a6470da41b58365186330c41838af6a6431164442531f8dfe1c8298ec3fd2637185c1d1531982761c2c15e43a780920e9a87ac04f21e94c5e1838b1e8d33242434c5309a612030298ac459074d4c4e35b827910b321743d6483186b60dac1b2817b030621641838c3710622b3242cc35b06d20dac1b28c31158a20c6070916d10b220c2919c36706d648ca988c701056d4c3e92680c2a61b0254061530b8ce640e2984c80d10754c1e0ed90c0a60b1bfc394530386ce0d941a85301814609b297fc61b08aa0e8a97ec3e30c4e01641dd52fb8c3a0ea297cc3db0c4e416297bc6ef25eb0dac1b282a2a5e713948c852f18c620f4a977c04725db04c40ac52eb8c3a4ba61ff83a8a5cf100430b83a8a5cb1adc36e52bf8a224afa971c35f0ef223ca8fdc7dd044a47ea970c4a109f51c163848704a5bf02ec10c81bca5bb1f9c41252db8e5e14343ab52d98d6e1b7a96bc2330b9549260759248a5ab11147914473844e038c23985bca5a70f9482c52d183521e1c2ae52838fa64a0a967c7e30ed54b3607680ef00594b1e3f192c6a5971de418d52c9846a1cca963c22f0b8d4b1611990fca5871f7c960525f844e497a960c2270b794afe0b3872f09c144d6308839699871ad436e4c9d8146090c89a4c938a2214746614b4199262d3c593850d1681324e64e8c9319a14ad66138beb0a4a2bb2845d2b5167a144c5944b45968a422a95ed2bb184615ac5b752bb8ad2160c5b34b458a422d12847c17509f5422e8458c950a462c92845c5090a162ca25a2c51f0a0e2d12820cec7125a4104222908ea0b704e409a82129dcb422c772843920b52e3634a8c2e8acf15fc2c0856717194ae6579869515dd4ade2908517191d4ad628f851516454ace0238154a2ff1ddc2b7917ea5630d9c0ce8212a55f16442e443c381f21b0c1e152ad833a0cca92ac57b0a2e46727b0cf6124a94aae1278292a5530c0c5a752a78d9e03ec242492192421c7a952c1d121cd4a8e9448f56a543013c0ac529f81464a7293bd27707294a763408270a3f308a48fc529b8e021c9a94cc20523660cca88bc58b0d2a1f4410e9237222e473a8b4c2190fa202ec8b4525191e6494294bd0d102114a569298108a527011406951a58b46142c0b391a50b794a4602b824ca51f1a241394b8f828e085c0dd4b85970a2e3c2c58cb6970b160c2bf8b84a51b011c048528b82da0bca239c473114b229447252858af6088c9425289825e0ad2943c17509f14a1628b92838b7247368e6879aa39f1f4c8e7527f870e0e142ad5231883e49fa451d23111454a06037810aa3bb4774085527f8f5e1ecc2af82051095445e47287a9222d49f602580d29053160c414527b840a157a477c7f511dd49e60c9831a9023) (ReplayFast.packedGroup 6 0x2d242d68c0c9693187410785ab0f8616b4394870105ee2d2c5a482ff18a92d2e2d6857b16960bfc62b53978076091a9cac5451bf5459631091651be54e4e3809391825e0aea48cd30d10222462990c04d0c364c82649c52319254e3e0ee8358a71b018c8b2538b8ce210ec2a284169aa7177c6a953898b5616b422d8596a70f11648df538588aa4e0e30d91c2a70310e41cc537f802a12929bec5eb05714dee2d685b126f302bc3458430a6ef1c0415d537188924dc29bac01b01a54dce2d585ad169213fc59c53718b5a16c421584290026178444240e981ca03a43f7536f863a0d429b6c5af0b5a456a9b5c31d069d382e0218e0aa6d3110c1cc5367825e05629b2c7010e5149160759244a6c70fe49aa53579a5616ea8b9d17302a134be29488c310f534b63ed91c11a57478436f4d29a3e221c2690cd110109343e6978d211a561d546908d2b1a1e34a46968d2e9a5312bc9b08d28a6a704c42554d2da6ae180c9a98901110234b41cb4d0f9a5e3484687804126ae180c69584c9072e21ec3fa93530eaa34aa690cd211a5d4d862d785ad26bd465637f9194a6bf04c4252515b870e456a9acc1dd0b31348669093571a5a180c1ca887b0fea4d4c68fc749232d345668f91af1a2934b60218d129a4310cc9ae8d2126b234b29aec5ad0b624d6e33f8428a6b316ac2d68596a6af16bc2d883d707d20f6c6708d1f26ab018c1e753538c0616bc2d892f91a3e46bc68a86290c9e0f5c1f483cf00c63382690c435088634829a8c6a90cfe117a3cfc7d30f3d4d3e3c381a9066535fe3048d7ea40f01b4903534d8fc21dba9a5d2750c994d261f286031b3d48160fd9204a68f1f8c412534580b6092a9a1c5f104e544464079110a6831f04377533f8912158c2ac8545087a329a99ec545194d4cee34086aea66f09fc94e48dd8c0a091a2a1c67f08590e8691f8246873f0134024804f0c3a186c1d0839f0c2e23740088013005e150c25f8f930022004c01782d70a85030604b843f0181150e2a18f389ca3150498987e10f95150e72785fd1d3e150c79e85e10bfa177c7778e511e5d4cc62cb819f0b3d4ca62cb859f2647067c2b04e51885e10b412388370fe211a41dc84b70962394479653138a821cec29c4e518b5a0f4c23c8d431e6e3cd42aa84ed042617042cf81d705be3c5a2a1cf3b1dde10fc3388097048e20dc41f883b21d6203c484841d01861a7c2a1856f0356167479b48dd805e004c0089123227e394474f88dd1e754c0e18e82ba91bb17842fe85df1dde3cf4123883b121220dc11c837f0de623747978671087e23b434d864518f923763798247106e22ac3f8842f085a150c23484990926002c26d83d311ba3cb297bc2cd1e11449e04b8671224d394672482d91ca144fe16d913ea4c30b3c7ad43b98c4e0f8c02c83b8a47318a494851678c4e0f8c327513f85ae3e4a893c43f083523761f188dca2473ce485682e31f1d43e6339824722ce40e2870c4450729423e3a3908e9c870f341ea8063081d38f604b8671087e438420d4e3b807600d47214d61809635840ad4e358dfe38ae2a6919898734c0c61c4d078dfe341a10dc21b24c137ee0948dfa9c2f184402182469c171fec1cc4dfb8df2126261ccc391b7d37de0fc88f49a6f18643944c399aca30e469b4de78cfe1aba69bc2dd058e34da485c90f1215378622893309bb70d245e74db7888224626d9c04b21a536c62a284988ffb1ff44414c39987235926d5d0d90495369600a802301ad366e02280911b1f006c06b4d7f8732445434d4d618046036a68ec307061e30fa683c7630e412bd6182830f15e933be2f18d0699bf08fc124825e99bb015c0404c3986ce0da49448d4306ce0da417182b70e0238aa49bc453227d20c633989368ea70fa41ca4319a2461a6a11fcd7f047e33bc6d342a987c620d211fcd651ac2181411c823f1afe4cec10687bf040e1f146cd82a90632013422684570abe34741bd8627048e20dc41d89090ea637ec70b867121f223b43c886f10df238ac705861d0946438c390853309f11d4e154823f0632116471146f58d360d6e6cb890c8633337c6cd8d651ac218146bf836706b60da41b282572292091c41b883f10721fc440287f51a3a0dec3138cdd19f20f8c02c80810dea193c32683bb061e0c1c3a4872f0ea64c8c4188c3906324c4a68ecd8f1afd337e71182a9047e11546cd8d651ac218142198d7f06ce0dac1b282572292342c6c982a30da6091c41f8839101e1fd466f930d2652369266fcd651ac218146bf933b1a3a337c6b84da5a61a385c0db8dbe9b3f1d5432742a99b9a366c6b28d610c0a091c6b28d610c0a08fc2198d7f267620fc44082a90729366e6bf82571aca00d467c4d619ac238726bac7c90f6e4bda6b8c6270c99337e66f83e31a39356e37f918c98c70c0c555423f9afe096411f4c3d987a0c1c6314d57806e0e5c8ac807e9aa717a43574d0b86ce0da41b5826f266e09b211fcd0b047e354c30286031ab5354e6ed86111ae108fe6bf8d0b047d35063fa864a9a1b177c6864d3d86ce0da409782bc9a1b17a43534d078be21aba681c54d094522fe3db87c50ed120d602c8080847f08fc67788351ab6366c45f82cb1bc234f430c8d02906b33bc41a8d5306ce0d9415f83511aad20d616c82c11069340e1b4836b0e5217ac12a8cff8022))) (q (q (ReplayFast.packedGroup 6 0x3a440f8d4681d304fc66b409b8136465407485d7264e362c70d83bb1c1e15146ff43bb9c1e16bc2d684dd095a33021dcc1251b61026e2eb83ad0c82026c40f8d4726c2360c1dc825708150ee63e186410f6a1dbc6c38e150b5e1d5464a84dd1c1d0d6e19b81e081d3385404dc5d901363742072c1d92335026e40f85d719c20f8c32089371c4e18743208d47237e10cc1ad85d719c201641f1919501d216847078d6919b6349c01a910b1b16386c6ff86710a8a237441b883f0fe243ac40283bb083a20d403f84df0136060c94a80e5077133a618e826c99c34bac67e4cd985a6356266bc35b1a4d17662ec864119b2335c40f835b1a8e344c0238d1899b3175c1ed86030c8200dc40f835b126e344c6798d3099af19046708ce705ae0d6a664c7fb072d2fe630c8dca8bb346542ec8bf905ae35aa5fccd4726c236b46b54b498c3245d42f886a88bb3175c2ec8d6907b6180c0748043072e21ec3fa8d1f0c9d176640f84b51a8e012c5a48bf905820b446d785d91b892fe60258d9703b6436c6cc4b49809635bc6cb81db1ab2056c15f812f1aa92ce618e8356966b00041cb481f85ae35a23dec03319d918862d785b1199117660ec90da8baf16c42d78d83235e37aa20ac1d924f903a631086290c4e03a4674938d1b4505460ec815681d303a420a84fd0f6a1f0c320876f030a1d5459e40e98c4e18a410785af0f8616c46c287bd01d2351c68782c11a2a46bc17c90cb1af103a60be86270c5236143de8b4919b22fe41f4803719ae17342eb85d90b5616b42d89195232e33d43a484bd024a0e5c59d8b35167221e4441887b01d2207c40387f502a2020432981910ad601543ed893e99b3188466c8da39a2a0b5c6874d158c4e18a4320835b1a8e345468782c105a2368c8928dbc9b0b0b646874cd98b5e16c41f883cc99af16bc2d88cd9235e335a6b1c87d12121a5a20ac6270c52358c3de9195082a33d42578bf89ac7189c31484b10996358c67a44158c4e18a4320919519ea12cc256835b082a4c9c68a4d63a6c2351a67ac5af0b6236148d78dec99d316bc2d88cf5235e33a268ac5af0b6234526afc04b02b1343e2d785b11abd24de6a3835b1c4216b49b08d0f1ad6344c49b93872712358c6ae8d6f0c0610d425a839310f222ac9ca8b4b1aa936d605182709b5b4d8416082d11b5a44946e14d0f9b6a351c1ad8d0f0096055c0ac81d9025e366616082d11b3136d66a3835b009e4e1c68cc159058204bc68c4d1b896a10d499e4d0f9a1e346a6cac61b009a4c526c6c04d21c5362e2d685b1089a453a3a9c7530725361e1ef83db1bad35f60ec83589a13008c009815486b70d6c6b44753a4ea4162246c7910e3d0ece1f292d324ea0e521adc48d1c4e34241d98d7d1c420d6c22384451c364dc46e8435b807616ac2d68753107e203c98681ab0b360d6a6becd090076388430284331afa06ac6c34d7d8866342401d8e210c0a35f46c3d111261935f66be8d0886b700ec3028e1b06b619cc2d585ad0d3e15dc2c18589198d35f62198095007638843028d7d1b16091a6bec4330ce618146c3869f1afa386a6c3c03b0c0a0d6a6bec5ab0b5a15dc95d8c1c9a130ecc9bd8d948ea700ec6c6448d87664d74225843300763884302848d110635f2246c03b1b0e38821d9c3b31a8e12343a98d091bfe025c21f8d8b1b6a35a26c5c5ab0b5a362c41f4db59c421d4c6848d8d8bfe091a6c5c80f1b1a030a684c03b1ad11d4e3a9803b1ae51d4e7108753110621046e447539b6a34247038e211ba635cc6c5809706fa08e430287ef023e05640278ddf08721d4a6e9c8371b9323746b94db5841e1f0c12b8d7305f2372486582c11b69362e2d785b100b2015c6fa91af1b15372616c8e3e9b7318a43264d9da6b2371a6cbc5ab0b5a4d62246c3b31a8e12346b44d8d835616626c4c68104e535f66be8dd0891b12349c28e210b5616b4302803b0b2e166421981dd1b12220c6be8d9d058e36e26bec39507d20f6c1f28deb19fa35f470a4d898076361e3028d969abf18a43138cc99a9e46bc6af448d9ad22d2c9c2848c96971c0469b448d9c42181401d8247107e22049b687b50f861da46c3848d05b23822246c43919920e542468b4a9b0f0b646f14cc988720f941ca4b4b9bae380c71c8e3109764e02524d25302150ece6a393611c1e0ecc70d8a49096e38ba524c3b31c3637fc2a28a490f6a1f0c2d687691991292670d83b31bfe4d8468f85ab0b5e16b45a58e391c6e12b45244b4b9c421d3471884b7169535f62d785b126c5328e071822718ab488c0854bf98b5e16c431486271afa46bc6e44b498b5e16c46c391af1bdd29262a28cc70a1233023dec5af0b6236348d78df8891f1514664448d8b5616bc1eb853e882b16bc2d886290c4e36248d78df2876702cc5a48c550f7a376422f8439007a388430191951c66025c1be85af0b5a16c45fc8ca5194e328c5248399091a123c20a88790fde23b402983b322c92fe621c91951c6616bc2d68bf909162fda3decc55232a1ef47008dd31c1e12d499f4dd3887a46543de85ab0b5a374c2a2933f196615ec65a4e018166117a6e5c6810d51315e8f086dc98ab46540598e011c0a372c22184b508be16ac2d68ca7195215a46564b4b8a8a16ac2d68cc70b5e330470a850b26e52d266ff8e1b232a2d242a28e0e9693) (ReplayFast.packedGroup 6 0x4e961c38383211e275a94ac7231ead06ee2c481ba9e8f3d1c5789295184d3d1e7a393a5181d4f362988d8aa79714d496253c98cf61aa29e3c241048a0bd29e2c6851b694afe28e92bf09ae22d445d53c38b4e374c3bb88f7919223da9e0c67b0d5524de3658936a77f2dac1a48c2c8b6f15f40a485b7237346e40c353bd8032009c06d53bb86062f0a9dcc59510494ede1a58b5aa76b4ed45f78af10a36304a9dad3b50a4a14745f253b595c2146457353b3870e0e0c4eb908f13694ec61279284a75f13dc279817307a14eb65e8830317614eae1c3838309e54ea612283870e1617ea9d3c66b0edd4e967a3929515cd258e4af89630bf527a64f389e90bf527764ed89dd0bf53d761678f5c9837306c28685011825306e605851918354e8e7c183dd1ef14e862908c0ea5ab383c573814f15a53d1e28e851515d93a867a392d51d414e7e0088254a7331f4c9cc539d867a1de438a879aa73703f410953998afe16d29c6c31d19c115e62bc857b18014e260538270a70346342b0537b99421c6c64848a3a13e411c1ed906a82d703ac0b588a2905b1ddc0c881bb8f3620b40dd48a3875e1cd4451537586160c3456f5373829206fa9b8c31d04dd4db63ec85bca4e302ec5ae526191c622dc26b440b9f9e0fa47e241f3828e0d2c4d5858311c6238441180dd030e07cc205479fa4e21e7a270c16b09c1383e0a38e0ea35746ac2dd4ce199c23e4c9308eeea6d3391476f83e91d914d8e3d987c10ed14d864469212a6bb1f4c2bd85b89147228c23a5359891613829a2d3451f1d4d2e7e383db1f8933b6676904ea68b33cc7b8533d8a4a059c99e47f390021fca99fc55f0ab2068c8c6533d875e1cbc27153158fb616f297bc7db0b694b868d784089dd307dc23a4e7b9dd239ea969c3e907c63db295dce571ee20fa47c752b780860e62912d2251d154abe8738176a55330542bf8bf4a52b145c2918c129a4300d46905287826e084a1dec62b077944a601a8dd107c60164894528582ea0be2775c5310edd36ae6d588369da300740484ecd9dd63b341ed8ed0a4a706ac1ac52378a424b020f6c04303d91a6634c883aa44b41341ee9070a43f089c28f85bd020b434408252138c564d12888c1fd21f9422e1f0906e8ff704dc84541ed8ff6265a0e0c03b22220a9a0dfc1bf03da07028a2c583135645140e048298fa620a28f3c001072947860d0872aa36f077c1ac51a788ae0e92422c0a110893e1e7bd8eb108723e1a0cdc48b033546967c58f7107ce395a8b2c1a90669453e8ac80849cbb395c72e8f709d1f077c0694e7b9d1e39ec7394e7f9cfe3a4c1ed8e76a24b06a40cf8356a21701ac27683d2a1170c7c15d4dd99bb2422a866c7d90446148c2de4f6f80224dd23fecf93058a3d6a074c7fd01d13d864028852908b0724069424b908a092a446c849111a44aa755c3d91efd38160098e049cbb0f747bf4e3f97de0c3c5e84e3b98260c3c5eb4893912616f271cc0331ca538de1d784e29c6704bc15c4e3183be0362717cc150e2e304a713c02301a5385612782f89c1f05345b14bcf901e0302423c80d108d2f1601b807f22b223a236cc8e5122e1b6219ccbc5068e0ce45e74bc5978a0d045ef4e099c123dbc21f8ea89c13111421b8eaa9c0f028c06b4bc798022f1c19e8bd29c0b006c0484e038e3a1c6c6174e01808a035a6ffc06307a137e69a5839480fb00d403e43b38c060eca6fac223234937ce10f92249bdf1a0c8e243c78e7e0f1a246c607091936c60348f609a4f1f4c94241ef8a1207ba414c3411051336e2638db08c5b18b46934cd799b6335a5a7d1a7169d1ed611387b4833714240cd4ded8c321aa26f5c03d27010ee625c83b881d3180c0744de38c524d226efc03d26d107e61b181f89bb3148c95b4dd7832e487a6e9c57123cd21462d18850932f18444cb4a9f82e22a7a6e8c03511b928de0218e3a94631cfc9704a1f845e4aba4d5c21d246d24ae1bc892a924f0de4493473384621cca4cbc0430729264e4cb899314620cec4d54993867a0d244c94997943e28dc1a189969b930d446e2c359033a0cd26e1c0950ce609926dec3e709920e5a6d8c60d07ce0e5a6d7c54d085d0f1e2fc85f70d6200b41e384f89b5b108c07a84809b47011c30e83f521c5362e3a392869b0f18b431787ca82bb185c0ae4d858b2249ca6c1c5bb114a11d26bcc19f0ab935be11785c49ad30b5c16d8e5c893b1dfc24e4d3180d60f3a24ec19f093a164c2ae4d278cf6184c2fd4d1f8c6a0f4268cc06704252a7e12882f8953b2a742898521153d2a7654e851715a1345659f8c9f199a146c5a84b3f967e324428b8b2a967f144c2908b3e9a1f08ac077821299eb33d46878cdb07c6412a687ccd71ce133d667a8cd71cdd33d666d903699e70f6c7bf4ceda0e60f6c8564ce199c20b2c1718ff899c34bdc79e4cdb87d20f748374cd79d120f6c73c407d9a2201f24bdc705057525e64bc897b0bf5334624585711e812d3e8668b4f219a14146684cc18d6a038c43988711036229c48b9213021524de36385fa903f163c20f92310b9207ec0ff855f0f76212a3dac0e1252e47022ecc0e30d6a11d22e3c2350fd6171a2aac0ad0aaa10ba2ebc0a304e5168611580cf22bd137e1168374881708740dd43bb860a4aa20cdc7d90446066c95f40e987b646da04dc09b0c82)) (q (ReplayFast.packedGroup 6 0x12c54154938df2126a541c1db1505064e426809904ce064c3f754918eaa0fac329548f8ce21072a46c8411ba1462e361918b253938860758e20a9170da439e87ca9cb701b472d465d8cba19542fd53a38e761da29bdc7e70d8617240ff8484a5a7005c01280d6a187430c12a42cf859e0b8c1668f049cab395496993a29cb718f41e84e559cb6394c1ed8e54a51f1d0c27c4f59864a4a3a167ceed059e3d62647d37b0e3a1c5c64747038e0e1c0c3e554898e7e1f2c38384faa90f12dc7b94f9789763e5aa42c6fd0df61f2aa41c7770ade1e5a8e6c7d30af61c743bc91cd0b69476e07591daa903184c336547f8e721cdc2fd547d8fba21dc8aa92d8a8f74c4c3b454798d02175a8ecc22501c61f7435a91d8a20703048819126a8cb0a8c07d86cf28c94b063ed92c0810b0efc95340838e7613e2000c0850002020a48cc445123151de3f185350b8551d602694738c2e438aa38c67f086151be1e693eb28db18e43e5546b88c6117ca34c61b21c5138e28684e2a8cf09041495465a1e241dc14954638bbe438aa30c067079d4b6e112836e9253192435b892925b5330611287dd19820dba42ac6b704fa215464a545f8d6e1b7442a827c992b1f5c64a4e218d7a4924710827c922b15bc24590b490b316a41b186bd10b209f2271c6b50fae192436f8915123622f427153b1a7623ce2271c8a709c551761c283810be61794354845ca8b71bfc25154598bd619b2a2bc6b711e551562ca8d6ea8a72f441a38bf0a8a31ad4a1a52298e5e143471b51fb81c647ea4e0c9c1138a00b2907c5df0bd21aa2886c4330716411c1d19229241e0e9476d90a1002a0e7c223843f21264274886907ea89f013c1d2544d8d0e10a2a25c67d0d514fde3eb93f6a80749149248e21914e216a04dc09b1c414f2e3f190fca7633c7c1ed8f2c9b7b00cc6de4db1826636c20f7c56503dd3e8e3088fa29b67076c6d952858e7a4ec290dc6bd2435336e01b8cdaa373182c9cb50e58fc64f2a6b0c747250928c60b78a3099970de48724cc5a8064c52649c22323712d3e0ed8d608a132d3c2848cc5199514266498508a893011454153a195ce4e845f2544795ce303c2858c0aa3df13fc28b8ae8950711448f74a7b94f62a0c2458a70a0df41bc81b83df209541be1f283d920dd511682384431db5347e0318d1ea8873b6c83f8439208d51067c58edb1f964ad484f543f877e362aa1ec939235a13242578f4291f7012447d4ed38c6a11dc6ff487d91ae21f2663c4351da515d62ba8581198d50a6a1e94291df550f625d84d31de150ee02080431ddd50e684b906907c63a0aa1bc23322bd478e0a48f1698af1f6c62b92f69cd71f6c8f186dc8db31f6c36c85ba9ccf399c7355435a86a47f283dc3e907ba41eaa1ad1eb282550ce25984c5216950c626584c309623d028bec05b22f950be2578f989f4718243018fa2a0c71814305861120c550b67c884371f0950ae02d823b013a45f2a14c4bd1f31509e7b98eed097e3df2a12c48b02923cca03ec05700f94d5e3ed93568817102c72f54239cd240741f490029dab3b54722428d851a4f7aa10c17d1de5453e0be8f22990723a401b914e8f8f09143e34acd8e162b3263ec03f1c99316663e8b210a3a320a60dcc1b18b1507e1878b30a8071f6c6954d298fba34a48ff51f18ad6329a772d1511dc924a68f88928a7ef4c543248d2a992b192436f4c898466047262cd3f71912323c2828c9487770eec62c830f161538fe71f8ae0a56b18140e04dd99bb24ad20f6c61103d925b6a01830f12d95076120825ea3d31f6c8f441b9842e06e2a0dc229226f1f7c2de913723f1506622d811c998b33142858b3ca82f107c2404b3ba3d647f2284c509167550560fe820b0239504e3ee86dca8230e0c1c0840698b30eec62c504383464852820c61925353b1e38a85150af64a0a496cec7208224b422384432085503e02d824ca34346842fd540d877e13eaa05c2dd1e795026851874f213d397648f87968f8f1f1c0164105820a16ea566c13b09512b1e72e82d9209e41cc1ee8e8c958b428c16c91a4877b016c1de4aa3808a024254ccaa315320c3c1838ac495472b345518303158d360e3e98d82a80f08bc87e4d119a2202029f7d3ef1d0950161ed8d70a80725b418289668f8f1f243e38133250d47860d291e09127224c1f654018d2a42ea9ffc4e508114ff631a83d4a7f70efc29d4f2988723ca28e7c695239d4fe638082b8a0d703c4240489d862a2272736ce8520d60f8c84f4e679cda0f941f58e669cdb402c1f38e6c9cd740ac80383e91cd5322628e851119114fde5918b250a062ca29face85208e0f7483553f38ad615f464553f19d0a411c1f4909ea7df05f479a53ed9b162d029f5c63507994fa62ef93e8968b3cbc79d84371e3d2d065a28b409a3741fc82390931a3642728a2c21d22894fa62f086d0a7b71f243dd87c70f664f6a9f3c68308594f96050809f04254f8e02680d2a7c3004400980fc9dd304dc18f82b489c71cbc1d78ee909c54f7e3428270a7bb02ac10953dba326095259bc1c301b514262848b36a7b317e425453d78022006c06d4a098ad6064449f496d92da0c1c5044e439c8610129eac5170a262b829e9c2ff175d22961d785bd114a486a9e8c12f260d23de2f585f10da11df62d48dd70efa23da9e7c1fd09ed) (q (ReplayFast.packedGroup 6 0x423c53c55a3a11e28324abc94d211e255aad0d5a115161f6c54755a18fae1f64544559f886e4202acec29513795666acc8a8cab37264484789a0ab3315ac5434f5f9f420b147af49a5934a15dc2c18a80934b26942b489a2ab2f1cec9d555958bca17cc35786eeab27164493f53f78a3e4fdaac8c73b0a624eaaac7c6cf07060e1407d8486ab1b42c482b84bb216d562e3b191bca4ff067c93f55898b0a15b454355878d8611faabfc383070a0384071957ea8bb498ca2e55838a46142cac18a730e7629aaac2c383070e05940b39580ab0713f428593ab14d543be07d90eeab0328448478a6aaaff296487789f8aafb0a641384f878d2a39aa704ce091f0d3b1e19e8ec6aaf73e4c1689020aaf31d843f655778f96155ca985575889e212aab9c2f92ae318e43a3932c91271f6c324851f112555be82390a309a63cd2ab6d04f2ad73cf425e909aaad302b42184fed8c721cec9964d1f8d86347a167c2cf1fd9559e11993caaacb19ec33e87caa7374f949cd4cc98c223322ab0c71d0a2e5582166cf491de60b34786556385b20b4481755618af61e7a386c7af0e19557e80d900308863afaaaec13b220d31163f19406961b2c3417f8c44aab73dd47ca84bd1de5552e0b7954aa0c71f043d9876e884f03d42134f7ba0c63e8c7bd85ff1ef133260218cc8987720e42e98c3aaab33e743a78f9eaaaf1f94a884c4585fa2c6a586cb0d06123112795cf2b09863c92aaac27104da1a24198555383ba056aaa8c6390e760f52aa7c00904c95536a388edeaa971cec27b5549a086166aaa3c0410729551607880ed085912861c183c502de13dc25085faaa87180c3148df8884f109c4255541a226443a9fec6c327f90e7e1d2839f074554fe10e856b0b7554f63f1853125894db6113936c9fdb3fb47be553b8a9a2b32a9cc7850669367e3148d9ea66b015c99a449180b20dfc3f887ef09224bf2a9bc63d221e0952938d271156154d63438553085d54ce057868b04e154c638184a8aa5f17ac2f1866caa5b154ca26552b8c3a1ca2a94c6ff2a4f15342545525a066134c8045523867647faa90c5e10be21ca2a8fc3d7074548ae1b48365161d330e43988a70d6a038c91580e310e621c440d89170212330c059868d08c5492e2d7924aaa3b439c0ac549b808e526a083c10703e20432a8dc36102ca20ba26cc5b909b222d447051dd844a038c8ee85d8aa3314d48b055178bbe17ac39455158fca137a9eec26d014e4f72a89c0e10d6e248c910810aaa231cf43b745bd8a4216f2695c6b70fb634ac960550f8a9e128aa83d5071dc55436566908e92e70ffc937497192e625c4016550b84ae3582a84c433070232c48a051d1a3a23e12a83d04f088a42baa38d04b088a42aa9ecc67f085d4abe32c86610bf54436957821290231ee427d40bf902202fa241c45f28e2119a0d3c1a7045e43f43d8808b09061edc8b093cb0b5644340ba8b0ea21b4eac27b84f900c6443409c93d924b53fb61678fed05963caaa82c4451f21120e0478482aa07428483f843f1db54b5e5c68c2aa21b044c1094483822e120a658c5f30bca1a9a241cd6f0b2a49bc11790fd0f664b5c0d393cb090632c48869355085217a42f085f10cda1c8460d940911462fba886d16101e2121403183d30bbe17ac3188721183638fca04910d182532c66b78595045e45849e5850d97a62ffc1878ae289074b5c6b785950d5a49bc11790fd0f664f2c241914104ba4d549378be10a1a228c2808519196114366528cab0a1a228aa33c24328cd5406333934ca50f0da40b6928729ff1cf417b43198c160c648dc4bcf979e20faa7ec117154553ee873926aa9f308841128aa082d71af40b5469f8ce61a7aa7bd24d261953d611e80950fdd45f611d917ca9e7184c37486a88f3f1f4c3cf44998de6126289cc61b2271092ea7985cf0b9a092c13254f3848e36ac41b85d3109a099291fc6051ba248fc8b34dab9b56091a498c56f1261232639d84f29177232445d54f18c620f320d3c5911add068e0d381a2a9570114a5554efa9de1bba43ec87d0b1953be3f08720a9db139429d54d38a8214ec1df94d2a9d708cc2e254e987e25372a69d4d30909539e37e86ff1af1538e0d49219094e538aa72c8852281538e3c38330a98f1014a63840ca9c3186430a86eea9bf179c2fc8720a9bb18741d154c5870a1864a6241a3834600b2a6dc20508f21582a6cc22b22bd4f3e9e5873b279d535e3338540a9ab11fc24087c129a7082c27d527b88fe12043dd927aa43306a490c47838efe1e0c2fd54d18d86212aa67c0f10909533602790e2a997005c01481548c5f18bc39f85fa800716a42d28002a99323642c654c780922212a62c67f0bf5530e01e94a3112a0e52997c6e50f95333e1fc932e997f16a42d285a70b46333c1df8cbea9831b0ca5fc7e10ddd52f639d8766a977029488d50f3822e43cc55154b9908246e2a5bc3f9251952d605294b38096035aa58c0a501ad000e44487f1113221e420c8003072952be2979160a94716a42d294a2a95b076c93e54ab814a00b2a54c01d2319529e04f80a5109552962d485a50ce2105a999c5a90b4e4ccaa51c097083147568ea949ea94306cc2c6549f8b4a169c0928494a93b106487588d2a93704c401651a187020e6c8d054998fce170aa4bc7e7228d525602c83b69507) (ReplayFast.packedGroup 6 0xd7c24385930e5a07bc7928a6f1422168c83a41ef8ac6164c0f7872d1bee27b4ae988bb0e6226d245dc5631176168c3e7877906be121c54488f491771384ace8383070a0e1c45d94d513fe286c4fb48bbab6213863bc82291d8d07be39689ed1bee121c8ce81ef14f229cc5408a1709c222ec49841ef8e5a07bc8ceca6b1bee27b43e7877906be121c7928a6f142241d65388a59151223d435e89f9060a5672396cdf713da1f3c3bc835f090e0e0c1c3908f14d61cb47928a6f14e2296454488f50d7a27e4ace833d23392a2647385b494e3121cac795af2b3227e44aa8a7125821adc8d4472d87060e1c8478a6b1bee27b43e787790bee1794390835f070a1c549148a7914e62a04498848b10d2422483a88f508d61cb45309599151148a61c18387211e07be4eb8df703de27628e9c56324fe5622874d0e913d945e62438383070a0e1c49f8a6f103e535423f8a6b0d6645e2874c9d5068637dc87481ab0bee1794390831300560e0400c83870e2a05548cf83550bca009c2f9838100320e1414f86a9053a034c2305111a222162c2c38a74a223295c2c48a4aa1d327340d58a548fe71fcc0404f259bee0e0c1c38f24933b0e0c1c286b30d6a11fc4ce4a7d9d9229f476c49f58fae0e0c1c389f511ea1cbc39890bfab462932270c48b09c13c9639787312b0127fe35a86bd13fd14761c183870e5e1cc428e4f21870a0e1c2b093310ab1397687491669bef17dc2f285f30bda27a2545c15502922a2c549cf1f151f12ec79e4a8b870e3cca542c1551e7929f625d8ee288e3237c45088e3117a48a41d781f708e127c61af836313e1263e07180e1133a563c4c749298fae24a24a1c217043e250a4c1c385070e23cc9718777130529de11391c8914b1af44524a7387060e1c39787312b4929ae2d385a514ed1b6607180e10db125a61c2838712d1295621985e50be60e041c286af2779290e1c18387141e423c52d495787060e1c4ab49a9890e08742dc88eb0b4626c41b180e1127e546c0b393b2832b06548e949799352263c4d189a712de0d8c3bb945692df0e0c1c3872f0e62566a28fc6bd1bed147653b908f1429140672e88e0890f13f428f848709fa17dc2f285f30bda2954280897914f225bc963851c92df14044d085f30bda17942fb8979090e00ac1c08019070e29ac0aa8149217e3c942568f20905b1f7c3ea8a8c890f573428084868a3f0e0c1c384f503fa4eac3d8838121fa147c202825d080d147e28f84fd2b2e290c4b74487905a121c4de84fd22c1121e53984872bae29aa243ca7f090e20b652a8a78890f26841a487d514e617cc2f685e50bee25e411084870ac613f40158027070200641c38a6b02aa05248d6851b105a28fc53b90e50b1e0352539c5f30bda17942fb89790a3b29f428e8a6a94ab16cc2fb85e50be617b4aea8a6b0a2e25e2522c35d06c656744fe4a3d81be55fa500c3af2435260e54092191459259e3ee86de8e5b1ad435b86d994c2563c4fe44878a02121a281c3852a11140628186d912de14044bb46d98a0a143c51e45038a0629cc27e95c68a07140c2888976890f13f4aec95972222121c36c95cb14a91b6636c872d2b9e25fa396c51d2b051b6654595d11305121e1c184fd27561f041c2838709ea082c24382030f7215844b383610e5a565c2b181ab2b92147c2cd86d91486576cad0830715162a145498a8f1402168c3bb88f511ce54fa521ca430a462912aedc38307020e1420286e908c11b661c08383070a25fc4ba896f043a101423086410d1a1b6437489808db31ad436c5583ab0629ba888d5d90866444427e8383070e13d4101838527561ee42b08596a22313f488895d88a3f13f4acb851f0a421494545451f89fa565c4bf851f1305575e2fb85e50be617b4aeb8978abb329ac27e85f70bca17cc2f689790a3a146c53e95c7147d405e21c9016a04f409c257900eabaf13f428b8c4514f15756aea8a6f0a1625daaeac4ff0a0a25faae9c5f70bca17cc2f689dc94ab26a42ca8a5494e7260c2828a72ab8f0e041c195c6ab9b573427e959707060e1c27a93ab130607f43d895d121fa2a2aae8c5172b055736ae685232b9f14544bb55cdab9225fc28e8a6eab9713f49d587b12b9600ac01080270032256c2ca8970ab971474525920d133d572627e9111a7561ec41c18387222213d250dc6b714c5259e27e8383070e565c84789671436147450855c78cd61012ae2c73d0ed5570e230859c841308243e555c18e7a0bd2a80d59d13f1126e2d385a509351a9eacc86a69c1718447054a4787020e14523905ca82317dc2f28729005600640ac95b913a942363e98a088deb00d430586f49dcf19c421b869a938b0e041c193f51389299639e9500938b50444e24a479dce10e484649f58d6e1ad44fa958f148d280635b86b514ca563c50055bfa23e0e5aadec6090d36445447455bb8f721ebc3b5540f8c56503aadcc381070e46b482e8f499e9212f485955b788c245044e655b5a27629a2ad9c9d101d626c24f7c36106c627baad8c29f137956be1c1838520d550f627e943cab5b089c08455ab8fc2199c3b45297844e4a5c2dd55a98d5e4502a2ec59528b949962c1821d0fa613fc6e992650b714ef69de9140ab330e0c1c29586934b2694acc89acab4f14e498984fa92fb089c735496992fa48644b455a5942e))))) (q (q (q (ReplayFast.packedGroup 6 0x179439080db1bee121c1c08385070e11b40f7904f2136428c25a84bd21522a4c23887cf092e289c5309219071e297c2cc88e103b6247c230868d2905125e1c18385070e535429d447187060e141c38a3314d24864a6a8a87091629fa0f7c399024e036c6fb8383070a0e1c38a871903de28cc5348a8d2432563cad7959908fe2a1c501895915221acc2b287b5044e38f4735446d824e17dc2f2872101aa036c6fb8385070e288c52b8a5124321c542bd859721510e666fb850106ef049c06a80db1bee00ac00c8385070e0ddc38a8a3314ae29fc4c2921928ba2a1c0aa942513590dde09385f70bca1c8406a802b070200641c3904f213612f425a8a93215205542708595218d049e06a80db1bee0e141c38a4b1e4a28a453a92190f9e29b42d287770e5a049c52c8a7106ee29ba093ca75070e0e1406d8a29243229b42d280d51496049c1bbc51f0d4d049e1c28381073240fc1cc84871bee29d41c3838501b628a490c8a6d14de15a41c788df118e48043bb8547024e16943e78f250e5a23cc35d86b9128203541bb846d0e261c44476883310f222cc1c98471092d11b62fb85e50e42066a1ccca6f090e37dc53a8387070a036c514921914da15a41c785a50f9e237c3bb8f250e5a23cc35e89f90d761ae42fb85e50e420e0c235846d0eae41cc6fb87cf01aa25041bb87130e2223b443c8393073237ac01b921f052e25523abc381070640da396c35d06c65402353d45d133d147e1c3838501b628a490c8a6d032215dc3bb8df70f9e3c9406a8a4b12ee561410b86a714b2147c4fc830f2b39147e1b1851e8d4f085cac28383070a563c24089f901be0d8c8bc44e181aa036c1c2838709c114061c18385070e136ca6a8a43060e25d2270c5932432288a1c7c7d90b69035606a89d50bee17941c281ef0e42421a0f7c381070a0e1c81f84bb20f9066e1c2908681ab275406d8df70bee00ac2f2838100320e141c3819b01aa4864ac9872114661c54827909b097a2a1206ac19b071e56644ea84331bee17dc2f2872103de1c5427080270032140496e927301a914061c083870b3a076cab644e18702140427041ef950e104c534419b9bee036c1c383850336486451687d9090e275421985f70bca0e043908f2114661dcc38a81ef209d147621985e5004e17cc1c08019070a1abc06b892c8a07122c84d419b871e036cacc819b12ea104c4b4419b9bee0e3cacc851d13aa140c35384130336290a353c48707060e1c50a908f13ed1476540841314c1140e1838df6871f036c6fb8385070e0e3c51792190a0629ec1c18387211e286418389808a0737dc4ea838f0a3a17dc2f287210a05147638a8a908a070e1c84d45018872413a270c381070e29f21c7c9d5086637dc2fb85e50e4232c41c787150d2a42ba1c7c5f70bca1c841c789d50866036c013801907060e141c38a3324321674543850303b61384534906b01ad13861c283870826421c79784bf20f90e3e4ea84331bee17dc2f28721196213841c789ec89c310cc888858523a626b21c8c383070e28ac8478a04871f1c54a0040db81b6275213ac7af09bd07be2bf84370a024e6206dcdf713da07bc06d8a55062600ac2fb82bd0b0a1c542f287210042009c2f98377070217b41c18385070e1384ace827504aa147484890b520c241e47ff8fd51f821be4094838f072218ac33c942a8a3b10cc2f285f307020e14ad4802b07020e1c0ef93070682467a270c36d12d9036e0f789ed0b0a37dc38a85f70bca1c84015838100320e1c27080db24fe05548d140db8a3a13841c18387211e07bc4f685851bee1c5421987cf0ef243a42fb85e50e420d7c243802700321a9cac989a10b4e1cb4479875701b6291a3abc6b308660e042df899d134e413c1c589990cd25652353c383070e423c0f789ed1bee1c5421985f70bca1c842cf853b090e291c0ed95b88a3b13841c18387211e37dc874848712de564c4fb44e185ce07bc4f68df70e2a17dc2f2872107021384397851d209e0e1484384330bca17cc209843714861a9c85744e183de27b42c28df70e2a10cc2fb85e50e4217cc1c0838509c2424483084370d5e42ea270c383070e423c4f68df70e2a07bc21985f70bca1c8424383810b3a165c270850303be076cadc919f0b7e0cf426f89bc89c3566427089d88e5b1c543e78779125e4e743cd89bd066e2062270c5850e2a1f3c1af84e114b6375c3be86bd118e27ec497939d2b3913862c2877907020e141c3848b1262415484488c7086e24bc3cb41ef9bee27b43e787790bee1794390835f090e0e0c1c381ef09c2564c3968a4b149e1c542d2856f1176423c526872f122a122c49890b31196231c43485bf124a24bc4fa88f50eae1e5c52986b30c821a3437748bb8e5a37dc0158021004e006445d472d83de5174270c1ef1bee43a44cd84e1137a0c3c4ad44e1a1d237dc4ad84e1060e2642270d0e9133e0db4ace89ed1bee1c543e7877907060e1c84789a11032169c19b92c90ac6163c14f879b12f224ba0f7c1ef21d226320f7d5d303de27344ea927f1bee27b42fb85e50e420c4c01580270be60e041c283870e2a15ec27091a30e5a567415e82751ffe3f5418a903303b2117a0f7cdf703de25c450dc48713ef14eca08497180560084013801907060e1c84788bb941a0c1c4b841ef8ac637dc4f687cf0ef2) (ReplayFast.packedGroup 6 0x2dec2bb8c9888d718a4302864e870b01041c243918e7218fa1c3c041024a0e168b9839686bb46b449c943d1e910d6e9fa835d06b60f6473c438380321e043c2865c870318ac8be435d9ce20d6e1f083e7206d0c6e26384b120a50c5e26184c1095a4152093cebf203606cc78b410d848a090c3c3833481ab48140f0402b8c1a0e5a013c48b1e6500862458f40803300642fb85e50be617b44b14019821a006415089e48033043406a831b21ca00ac0108027003227040868297021a56bc4e8810d063656bc09380d5053a26f4ac885a904420d744dc89b12b66275c0b391ed1152217443a882f062e491218dc10d06360a744de830313690c6e1ad8487063627141c18387211e14e21adc0d50cd6125c18dc10d022e0a842f285f30d520e041c295b6821b11b40868127063626f418189b504ae03541bb820b01aa1cf4118882d044201bc2fb85e50be617b41c1838509020e444ee89d506b627b21c8c487129e28b42358a26863711b412e810d07020e0c202810d08da03542998535053e03543f2825d00de17dc2f285f3070a0e1c35487290ed21ee41c884df26460c6c2cb851d13990e464a18390892f0e0c1c0840888db04341c1838101aa19ac20441ef8d6e07ba235c0e318a90e4624385f70bca17cc2f689d713ba27544c681670b6d0d6e19e92548637009c1c08019070a11747478460821b049c236959d0606125cace822106ba563c1c18387021a255c1ad83911486423c18d435ba74a284a086c4e12b3a563c086894f144e0a641d791dd145d0436270959d04420d74ac7810d141e253418dc0e308d6042a086d58f0042006404880d5049e0a641bb95c1040607f4152810d0706254c1d78e78821b059cace82212b1e121c1ad88a11172043486788710636140c1b791fd0f4638dc5314503867a29a48f68a908637038c2818a62821b0d6c432959d0442563c243810b021a038c531831b030e208c4378503a3fa0cf4534431b8166038c0fa959d0442563c09f831b131e052452c431b83c20cdc18d87792b690d6eace82212b1e121c410881310d6061c085810d027e038c0598a632a4647f41ad898e89c35674110835d2b1e121c0108019012227141c183871442282c4a88a3b211e16a40718a3f09c2147a236c4870042006404889c5024e0e0c1c389f108da423c24b8503144225444f98a3f09c2087c07085a70a3f059c524450388da035428182592b8217dc093802b0575140e1c18381004200640488cf48a0321dc910892289c3065c0c78a411332564c29c4497804e008400c802b129601ec4e044718fca1f841514317862e47f2236c2ff136911ae11080d5090e204c86788e52586285cac88a130b4e059c3fc8197031e2854ac98990871f434443b42318fc614d49d341ef849209f2093c309070e0e1490c80d52b3a26f43f2819b024e07bc40c8375134a08c44cf846b071e252c0fa881901c21b6450187d3135111ae06a87e506ea07f42fb85e50e7a0ddc12c83998e521da21c7d59d137a03543f2819b024e07bc40c899f0bee17942f985ed13de28440b289dd070e0e1490c8487071e2a1c504829f0fb62a421c7c487211a27621bbc73d05f107be4de80d50fca066c093899f070e0e1490c8383137a03543f2819b024e07bc8478a6b066e0a744ec89ed042e06442bb8b8f104e56143968955147a1fe21b6c7d30b7107be17f8a1083370d3426f4127805600640aa80d5137a1f941c38385243217dc2f283830e52049c847873d0ed205340cd89ad1346268438e848b1e85066e015801902aa17dc2f2872901aa009c2f98381070a0e1c0cd8a8714fe0a743338cd101a61aa4ae1419b87020e1c38e8a931e85049e17f85f700560ae42f287290032055450e89910e3a052478982c11df5036e26b88b510ad035606d80d5135a049c2fb85e50e4200ac1c080191516261206ac38f01b62a3406a945d14ad036e09380db09c20db42c4837703360e64270836d024e1624a2e89a2833711b40938df70e2a1f3c0f785a90bee179439080d507060e1c3bb9483033611c4714892f08d623cc3978731217e37dc2fb85e50e42049c38a856f215237dc2fb85e50e42049c38a84e100560e0400c8387092d138623681271bee1c543e7838f03de16a42fb85e50e42036c1c18385070e28b45228a7324322a04a419073125e260c235908688db0e141c0836d0ac61a34093856f08ba0e621bbc385070e4864ac9899486db049c6fb871506da11b41bb87770732049c2fb85e50e4200ac1c08019070e13821bbc5f70bca1c840938df70e2a11b4714819b03de11c423587cf0b520354015838100320e0c1c3879b125e23cc3988377211e2834270d0a9092f413c84d8595097a05545474471870641ca236c1271bee1c543e7838f03de16a406d8385070e28b45228a7324322a043bb879b125e260c35e89fd2b3a0c3c4bf436d9bee0e3c236836d142e0c1c4bf436d866e0db440c89bc86db11b41b6896d1bed11b62368383070e423c1bb446d87060e1c84781271bee1c541c785f70bca1c8406d8385145a29e490c850315010e3e2d9838f07060e1c8478a1a871f036c4dc84871bee049c4f6857b071e239c3ec81ef0b520e141c39219136a0d8439883052b3a26f423688f50eee2762236c29f13fd0e6606a80db070a0e1c5119219149d07be1cc81270bee)) (q (ReplayFast.packedGroup 6 0x26c68749e58136361a4f0c09b22ed277604d8e508e0b026c38249db81364a924ecc09b256124b604d892c93af026c82d49d58136491a4e8c09b23090a4604d8290939f026c76b49cd8136464a4e2c09b2201270604d9130937b026c87349af8136417a3e5c09b0f95084e04d821293332c6427f8b168acf159c4cc49ad8fc614c4a5e49a78e024c0a48cc8390fea35c23e1cc5d0a162c420aec45702b91b66335853881d303a4a0746218cd614222d6c035226a45642d645b1888a07b22d7c4af07ce33222d6c03519b916ae40486d8841f04bcaa9409b934e386c04d89cd041e270215fc04721b5083e04d89cd05b20b446e389a71b2e386a04dc5ab013626b43e1820f057e0be42d5825901350afe2d5809b0c2a46542d785b1057e16b48d7825b0c42352c6a48d331a7e338c16084dd030a0f8448c8d388c4316ac04d82bf0b5a096c30a91950b5e0b5c1618d6d1ad618846738d55135e13741f08919a53619ac59245ad9a6a0b5c6a745ab8f86083c12482f9138a26f44d38e1b139a46542d585ad0b32351c0d581df05ae0b0c6898d6b1aaa00e438087291a6e0adc30e8d73063a35746a884bd123127364e68d7705b634ca4e6c2d705b235324e2c7c3041e092417c89a71c3616ac2d682bf138a0b641688d9c938b0afc4d38e1b138335dc16a8d971ab10afe4d38e1b2196365c6cc8d55057e35624dec9bd05ae0b4469d49bd99b234ca4dcc63107a926de17f8c42936b327c4d88b2a93671374895400da91e003424c49b18a16148464b49af82fe33f202ac0550fe526b63b191969353004c0118158934f269c4d6856f135216ac61449ad935216ac2d68c1c9353269c2d68564934f16b46068c150b5615a460749a5982a15a460645658af6159461149a391ca433cad6499f853e0d424cdc99b133e32ca4d0d157165e145c652499f997215bc654499b933615ec2b28cb4933b266465c8cb30aee2e0a4cdccad0ad2329a4ccc9990afa47c24cccb810aca2dfa4cac0111b1d264e375932e93231a8c35285fa931f075487f49659cba4bf2279c4f302de13d2398c4511c611b2639886c912c91cc618682ff06121cc24c6c7d10d2a4b924c1c809261925ae4c185f9048a179c2fa82410bde25acae089e892d7257c17f89b292cb25ac17e8964930b1cec3b54983861a257a4c0c19b05451cb60c8872c92ff1f6c36f497981c2256a4bbc16502ce194a4bac66904bd25c63f5920c92df1854394496d8c261aa24b4d44723de2bb42828c1692cf01ac68c496381f200b24adc227239513ce2798d8b0e7e0ae24acc0a1166d255e2bf8f8692ab087c03d8953a3be3252446c04f25d9194e446940e8ca3194c2e6865092a318d4a36494f84b20a4a00cc0192935253600c92ae92970064a55478380321e0a317c0190c5d068e00c81a2928f006492e49438032496a4a0c01928fd24e600c921c8f8f00643e34937803247820ccc019033124c600c89368c5b0064316492f80324b32496c01919391b3600c86cc8d7f006435f4925803245320f5c01903d5242e00c8c468d630064358472b80321caa016c019005917ee00c85fa817f00f41cb8443017d20c6418890b09191cce2c78732922b157424148cb807a3aba104c207041122ee29d840c8b6f145c2db45f38faa17ca18dc4c3063522e635b8966916b03c4aba45bd844616f2459c06d2a6d229621c94c28e0f1c1ca874857845253e2419c531279d20b622591388f57116c71847a381463d62213c6c7084d03ce00c8277002e03ca3cdc21d2355041611381048b6f085c2db41f3843a07ca3cbc507114915d62c385748efb132ca19475781e2212a398ca350d92281a396c577171d1c6611785950e271f8c2e446bd8d7a26ec12282410e260bf4ae089b28e2717e412285e725291c46315842c8db310e401e930c8d93091412095c08d7b1b2435e89b28d930bfc4af46bd848a090417a82f30f6207f41ba46bb845a496235cc58f25911aae35d89b683531f6c35a91d724bd0436320825e802f26bc00b8297128d005e00b89af052a26ea00bc017135e1aac08682270fbe06a48fa91f9226e13f435c89ce821b043435dc33d13d504364d78017021a1aae14c89e0821b1f7c11381a90d5647d48fc913709fa1ae4512810d14ba15a453346b990e2245c43988a71036158c35a91fb19825144661913b0bb21b7c223806f075a19042068a388d570cdc35589b6802f005c4ed46a78a2a4d722f6cf5b05863bba00bc9af052e1ae43538243048226bc3d98293040a07fc2f68029002e1aec2ca815903c91aee35d8025002e034a35dc6b9048a1a9c3d78243048226bc3d98293040a0cd43f187eb0bda1aec4c994df13d6279c4e9871520411aee2ca8fe28d73091435387af048609044d787b30526081419a87eb06a11a9e4d785ed241a0a5435383590d570914121832d065e08143dd94668d4f532c4c9835513a626248f1895e8cbb0ffc12f462b8b1e10c22f6c9af13920a642f645f784160a4a2f6c297035217b22f9c33d25b517b62fa85e70d564b4c012842d002e53922f2c69513d506a607d86cf28cd04360d4810c8b731b2414943af875e228445c84750f5638da1c7c38f2585147e00c92050196496a28ec331065a140e3448db484eb067413a833289c31d6c3b087ca892f076c0529210890f174c6b1446d993e) (ReplayFast.packedGroup 6 0x1aba7bcc579181d3db62bc8bfa9a6b34d456f4209833e08227a4c4fd1b16305e7a08f49182e2bb26edd3a127aa2bb428d8bea86770cec6ed4c179e92143c60b4bd99ac22f627aecaf3067a2b7269acaf306922b4a104c2070412067469a4f4d97e20d245ae4821875e20821a2c347068a2dba7a4cf410a0e14845744f4397f6506c5e94f4195c22fac2858be69e632b3419a4f2997a2506c5f54f25a5a2129c69c49cd847e273266ec95119b93c862a985969e27112c6f345798af24aa277dc56f18393b5e3d787bb0ddd3b1e1f18e569d5f068c2ad47bf840e1efa755c2030162242a74ec023015a29f228fc6bd0a3e079217dc0c501960bea197c4a706b9068619981a114960cba17dc369121600b4109813705f521660d18a3881d703ac42c4b778b062dda747c0cf19a348146684d0fa40a45248af8d0e9cbb067c8b74a7d93a229f2728d18b253a38f600d83d4855b04a41564e3780823a523a1c5fb078b1d0c1e24e1ba3a23ab26fcc61b074d28f61b3821288db11b451e93f316f937de3d893409baf1da4975876e9b8f26f48604dc58bbe46d26ced071209a0f6c8554c7f9efe3e2c1f08e569653358429e4b058a1631fa539ceab1ee10e061bd83808137026c539821293e729fc9d189f2860b32046428b750b0632048fa8c5a822b04545948b05060a2c42626c67d0d5d30f61578350822b30f4181830f1899043e08a810e9b3324b46cbd13f05b23cf2553c21f154d363e4fb84149b0f19fc4254d778e820bda6b9c1dd08bd35b602794689ad7413c9048f1e9463119c2c7937889430c7415b85f10bad0f1e1e384a1146132963098b80821f043c4de872a8f030cd43c08ca49ac71854391c9f50e4535761ae8ae69ab331747a64d55a41e52024acc04b12b135460be8f3a9a9f1f043d9876a8f0b1e043c2894c9a9b55748874c778c624a3a4e0c9c118ed352e8508e8b07ce4132191c32313fd35264a087669a8f18645c04d3fa3621da439e8254928f03144a343258d120c9269dc133149534e63c391649a6b28343c4417783aa05da699c7e5142534660d0821302660cd2689c9f522e9179e2fa85e70d51308e00d8c229a1f026c1ea4325864a09ba67ec7032319339e211884a99cb55048834ce38fca286a66ec09b07a5336601180fc99a74df41e84cd18456078a661c9cd13e1330667282b899734cfc2514cb58f720c8417b4ca9934232a2659c4fd27d913ce89684f2936f26dc58c4c798cfa31de3c085fa948b492c3a185fa859b0b345228f5d1f3d31c66388f6d07be3de2638c3e507b23e0a637d47b0a8126664cc8ae718de142c6384a89951231e21e2c3c50c7d26664cc85170a0a31d2621c2232ac12e0e6218b8318ed32c662f807b163132b61118a9a994b1e142fd4c9da15e1d3c8554c9993ae463264bcf291e61324e74d8ea5086e3a7262ec4c90996131483047458e9e41cc1f18e8c8e831d143a085fa8abf068c2af4c5589d646ba0bbcda501ae05dc4fb46878d0e1f2a624cc930b79311e7678ec907b63b7a619cf9d1eea0f6c7c04c23804605da5e7c9db03a2071453e43238646084a3e1c7c318bd2e0e1838b18970328343544b7f814e03f25bccb79206a1d448154b798e9e1d548174aff98660c0c57f4b37807a29c2595cb2b20160f7c8004b2b87b20f948094b25a00640741ed901095274d2c7e74a9192821da2547ca0d0d5d2a3620494ed081d2a2e051851d04d92a2698b8c48950f00dc5384a85849208fc38282ef141a17ea540c249047e084c48589f094ff1ee43d78768939f44bc2cb45d58baa1932034c0a300d249f2496d13f1ddd01a605189cf039e01a44964a7d82ee084a53dc6190d5d29e63138a70949f293c8104a75809a116406b4a7389da0f3a538c6031bf129be4fb80d694cb199c3f0918114ca273412a4a6da69a1db430c894094d704bc0164a69823204441094a678c3a4c12523c783148d05ae56d8ad915c22b940b58ae894c71ac427d4a618346157252fc7830ab1297616b82db1f3d296e099817694b30b6c7c947bf8f7e157a52bc6b109e92956340937094a700ec5e791b894a31cec9d74a4f85c63c5a526d0a31e6a0b8c7c54a4b8e0a0ae2524c50f19a5291e34384308f2b3e447c687951ec923c63c1855e87070d9c1c187ca8c0f1bcc1dc45dda2261e948ad400d8c0e19c41be85450de623c42ee88990fee0032522c2cd05c60b2c7fe4a4385ae0b047844a419f1a06cc7564a3f85963fd251ec5830ad22de20d2c1a5034200b251dc76b0e6e0ae251cc0ad085d228e83788a2946b24bc08e4a339b8a0cba517c611256d03ce0798292945b09fca994a2b80d201941094a298c024352513c11b042528966b084a69447070c109416f89ee05bc0ac4a218d86212c8789388943b02ac1094a1b8e7a1da250cc22d033a0d340f04a1797da2f8434a8bf0942b186469b95210df61bf44c986a894271cec299876e942328440c281811c912846a108e5892cf5164390409b8136259a4a8c09b12a1264e04d899289c3026c2704a0f81364e6a506c09b2ac9282e04d95769413026ca984a0781364432502c09b2a39280e04d90f693ff026c9ee49fd813653ea4fdc09b250d27e604d948892f7026c4bd49f781364f92381c09b0e0527d604d948493e7026ca3749f18136430a4f7c09b291527b604d90fa93d3))) (q (q (ReplayFast.packedGroup 6 0x2e0e02b8629170547c66ad8560943b029c50e49d593aa47c2713c0151c4d3bae097897a9c7b49c45f045f78e763baa125c5f706ed027604e824a884f109c71e4b33814a44aa17cc25f0dd2199c17c4689a13212f479d45198a36146459942f98d120be414f8669161e358460d853d1e551a2617c84330542036414f86890fce19a4639940685f30a7c28686890cae197c334829f0fce25ac3738b0f1ac214f45878d6121fa07f417c87411c7e48a41ad4c738a7a314e6b08b0e8607314c1818c729417139c5054b0ba8362c2a92dc1cd0b3d05de1e083c90a71035e06c80d7003605da92cc84b212203e41e9524d95e64eec5ef524b80f6089c8e4d1c90b79491e569830316ad318e6318a9697672b8c4bacbd306062eca344c97504bd0cae195868898c7318c55751a5a75a2b8283ed003202a10dc80f49758cce25d2723c22706d935fe6b0853895131f4c5444d31888a34c26a5cadb06022bc2698c03d1afd2c5e3398d7e885f02a4217497584be25d458b896b0da61ba4698829f0cbe195c5878d610a7e3cac71f835b234a352c1e98011003641f433783190dea391a698c6e712ea0a8414f865f0cae49046b08d310a7e0d6c71f5241853e2c3a698cd6112d634c41e994a70022035c914907ca22b44541ca4eab84163aaa8fbc0a90425462614c95329c7749148fb90cc996f4ab49a7944c98ef31a4a0f8cb698eb358429d4a719c762b9a243c395090e29c2550c21915412a56113821d15292c5e63b825e8f871f0c63a85210a0e2c5a584c2fd161131de33386691bb12e0e8c4864c8c5f31dc2fd862f1705128e38184a2a04740bc80384bb204548f60368938a4530f4ca7880670842212a34cc699048d1a263448788a443076c06c521f9cb634c290ec45b01b139be1f58e6ea42319cc18c520983b20362900c74105f134c66b083cd1a6218e417c51fb8d9e03ec14951f1a47a17ea8f7c74105e947b630a87590ebe2e028f1c6850d122712512ca25263147860ee8d08a3bf4304684812d025629a493e51d7809e51ca8e9c39d019a01424d7c111135d31c663890630fca27d439451d196ea34da8e6c0a323970a0c9ef51b592621d5a8d6c75f235946c639d934ca35b27d44b745698ad247d28d5c6b723d146a6ab18f6705aa3e7a8d3c7e909bd44de81582ba9fff0ae4896954a960b3ffc5825091926211fa7ffc3d71ffd3566968913698bb356462e4c859fde3f9c1ed8ff696eb17c48484349990a316c1a48b74a30b46141e951a387ca3e3a518ca3108c1194e26e865285973f6c1658f16a33f3e2425e8eeea33b1f4c65142df85be502a527ca4f1ec944ae377914727cd40dea149426998f40dc663912a971314ec202416582ca313a2bac5751711465e7c2843f1f2146567c484bb1f2532a69fe86ee934326846544f759efa3dd42588f72a00b131c25890049343268465785051661464e10481e097af30545eb834916c533363ed87d1199946168b88950998f110c663517d878210842fd4d0b8406342a8bcd0f1235d07360eb81cd042545de24094cf0d8e15520d1c1a30ac145ce35e81d9299523263b68a67119107260ea81c9042545be1b4902b25154596a86853a91ef0aec47b897aa2b710cc0f6502b826640aa8acc4f109d210128abc9911e3b1b0431f4c718f8a1edc3b74c3398e230ca704c7e30e49325e3f195109927382416b8c93192e10fc2228f1ca2a318149208246a29b36bc2f89526947b4fe43808137026628f415b51398d0610ba89bcd7906a544d67b895051d5944068808f8a8d0f163c9a346838d061a1a898d08708723b8a895cec9087a40fa890d04f03da3e4a1d0c46b0c0a0e82888cecf0872419a87bd04b21ee420a886d355265a1b2c3ab4b05960a3202880c1ed208d435686a9532a187010c8614b7d8b022df23cec7a90f393d367a68bd0a1f7406c76e81b11e6d43de21c8edea1d346341ae50e7aa6a1f2a7ffcb051ffe2cc286ad2a70d41431e2be857b16f938de01e8e36a18700ec01f8e9aa17f2bbc60c850518211d9e3dc87af0ecd18ae3158466970f12d48594ad797122e1c2858ad6a123178c354508da98a117a844c93109091cbe39793c2a0fb1d0449c4d0b83fa0782034cd0b00d10e0e3f08382870f12f41c345db888a176a69dc20d1a75253e305869e8e231b3c4a7468b8d161c427c3c7091f0d41e602691a6a0eb0874890506f808644d24c8c96b1321125e2288496a0bf153422485e1085e008c2f184a8a0b70234044896b0059273612489cc8bb719ccade44918bb612420c9c23d032509d61a6827486830d048e64f2ba2a242826acc4c11ab1317682d8c5d1e55416e82b905d09a23c8a315c62b08c135662638d588e2302bc3884a7394e63e2a82ac18f171d414e17b93c7121535de6bb824105e540de8408edd0872412281ad1910ac124e69e3893897071c0c27b43bb87762e0a4dbc9b716170c2417e8b0aa05704dc10950138182493488e500b8fc21da2800d445213931d658c850f18e93ffe2878cae94bf1c0c52f4ffd8d6213da7eac08b0e561ac44eb84fa8a27144c5734b2f9d0e41241f490a4960b2c142838521165d2c165828b2093cf257c4f3830f13753f069ba8af106122f727cece8702fa3cda522ca450f953d767ae8ade868b0d149db8bde9f0f0c8415b4f83818a032c0164f818c26) (ReplayFast.packedGroup 6 0x2da2921c61d299948fe35e9306993717c49c84c6198c2506c64d4c65993e506c6324b7396f6506c5b940ab81560ca49a191369f4f293c27d4f4f87ba3cb26a3ce7125e20d6a694d207052647ec9f54bf78f721ebc6a34bf38bd6178c33693048c03481c12f44e38c02138a38fc6050c0217fc7d344e38e9a1c7a165cbf717fe2f845fe84e317e5071e95e81c685930b2c7ad82c91ec932b635b8d2890af215c6564f0190ae3c0410f8aca827b082c09e89629543085c5504f0190ae32b458c4ea39e9e11147514e979e02111474b44f39b1613ca83dd1610d5a3bc6a2a835899ab3ab477182e31d3d32b61138cac94974ac452545798af216146144cbb81b2012c83d4b85838a054a07ec09f01f917b652185ec8b032e142c08cba939b273412a43b38c521d541d94b91895e3bc2082c0e302091e0e98c8253275116065c28b910b02335231fc7cb0c7e1e0a5bfc15925da4d72145c28b16fd40ce4a0900a937326e42034fa18fc614d43b74a6d8dd229b216ad03305aa0b447d05229a0523aac7ab83670e0943be335876ca16f096412b840ea06b41b47438f8d247e4292006c43b001940a695182de996f43bc85b4c5d8d4232da388c34d248517de3f185f68d0b03ec388428f8d0a0a3a535c24514d5312662e956e986f1e0c81a42fb84560bea1e3c5e3078d27ce45f89f28a3f08ac28f4a858a423122540c2411501003625b800c893b091454241c7985230742bb8b68810b1ab4042839d2201021635680852052034488040858d5a071c61b808508be19fc8148365045a3f8c0f489bd135253cc82d840e810b0214880804b05bd021615181c7186e1ab491491a90a12440416f8f57010a4cbc009815709061274719528f8a462b4a8b2d28f0bc64642880d16505bd30de61b81c70d5a11548b0843307ae44029a5c2df21b63d5a880cf47220130de91482a3186e40a60ab82de986f1ab422790f108aa071c9078b75186e184c721932f1d570b7c7198f56986f483c4b58dcb186e46a263cceab240130de61b850905be40a49514c3798f24ab257fcaff186d1ac6101820b0d614cc63a0934a838f071c914c6ad16ea0b7c0ab822f0b2a48a40259165a2ca0562914d2291ead4a7e9509165825e3d5a87dce1504164aaa69ed1cb0f95071e16f81c702ad1fb633f896c838f1ab416f8f5716ea38cc69e81c7272204bc87d87ed0a7649ac3a38ca5266143ee14a8275253e490a0e3c12f02ae14ec0ac81c703a6164c9978175042645949f04127824e43ea9aec12b09f51c260958d76856b04bc719870905694d2e75582f6a68f02ec55b5341898e50ba99fc181030a393a54ac22315294cc612f91f7849e0a8a147c28f271128e651c91f727b14cbe1278d60a5c3095c12c92e0a0673da416c9032949f1ec452751658a760efc8b25323aaf60b5416c8f64a62f50243a887552159198e331861b081d4c1e63c8332a60b095412f5303a73e097a971c2591ac140a6814910ea5bb102499c825ea04f11fc24087b3204d454e8a991af0525084610887c910953e1e1f1906c94bf0f04365847e8f7f17ac3df8a5e9dd3212c24086cb07a5330e7c38ee919854b4e498884aa59b1fec0f150b788fe120403293daa16342c401c803f1d5942c6777803b1d3d049e0db81269e8b3d1485b84bf21614a3e9af819f251d425e7418f8920d248fc84b52c38af6136295bce5b21e215b20b7c73f02dd295e0988a56a13b427485184b7212540660e881c513a13c562688f149da3005476847538c061d4a490c921200612ec80c52b186ce0ad2957cd0921a63ff2673c02d12c6339a31ac635265927f64fe81e09cc70f6c73152a99e3e3ce41f48e4ea04f07fc2e440a7814e3c2603380fc836f06d40db8e9e85970b2c16e82c71e11268e4d185b4a00b40148134cd9a20a27b466c815aa54b110c0f649219242403a6a4c7e31a91439e2df90e6a2f345e42044f239de633247915295806e01047244575a05e44122b6d207220e4ce22b3c5670ada15d2947d19126be17ac478528789ca129a93fc4e5235d3c562668f149e373c6c267900e908f211c986527d840a07fc0f052718152150a738d3f124e20f941f58e70a4e3412c1f38e8885930b2477751099e3e332477750b58d6e23d24b1c0f512c541860328484a08b42b482783e91d193d8e01e8f62a02f0b7c9c88f569f3f121407a93d89a8706c46a14f959f2a12ec7cf4921a02e3b12015c02b0c1a2482817c1d3038e084a814d1a3220d1ac605886b09f33420c1f48e809f2f412c84b84bb21593df61bc837f208936ae3148daa971740a45c547098e124ab25c3c4e5094526764ce8f99170d0c6e381919085c30b8418d4b87a90e3df24cecfa11f2e3dda18bd1091af10b8618b899d099a0b824cec317170e41722bac5670aea2672814d0290982130c8075029a05e13348034f19a20e142218dd58d0636418425790b4971740a481984c72011161ea928f188adb26742b68587171549760cf855aa347468c566522983d2460c9c851a3a69e444a7ccc4cd096a3e6288ad1a31ee1414601e8eac949f1ee43e087c5148928e633f8a3885c312dc82842df949e0b7c7c982e11ddd0d262a18cc6860b0d241824bc998122f5419e8bc8a0f7073c5374d4ba22a1a6a5e0cd4b05fe0c345e0503d97fe0c345714e7f9cfe41ec81e83e320c9)) (q (ReplayFast.packedGroup 6 0x4edc552931511ca245c86788df229623ac04c8b6f0fa6262c4c38b550d6e05a4695409981c600845b4814116d64edc55290cd061e2d6c2dd88e5219e237c8a5852304460b9c14a8b5501321adc8b6892301c234ac03b9239108e04220cbc02127762da20a0c3092755009e47281f723e500869de92912492065c5ae807b004e2d94287929110320cdc0a08b5501c2087c010870f02ce042c409881510360ebc48f891b16c22dbc4c68b5f103e2d8c8bf8b66832f4a44a8c89a28043268c0cb8aa505422dac3f1814116aa00844c4829d16b60884923873d13de1da43208b6f0f0a2d6419e88b8832f065c29a90ee85371da437787370e7226420cbcb6302822d540138b6516ba01ec070821f0a0a059c08588171046383c0c3414b81c21adc4aa4141852a4a42013c02716da05045ae873b046105060138b6d028254f4552414182822dac0138b6d0a621cec3f1802100f64f2c8b085c3106607fc1008b5b0ac612243e5814b0ee6153c5b08b67109610442a388cd219e21dc5aa932f248d052e8ee83ad279a491a0a0c02716da262401082a1154a14c439d87e3279645842e1883304022d6c2b184890f961dcc2a78b6702822d640cb854911a22dbc43a85f282830e0c8c040278cf2009ca578b5c804f009c1878b5b24921adc8fc402792ee009c071c30716ad026658e8b54804f02641878b5b004e03848fc4027861e2d6c10f807b12aa042c5b588130536452c40540218d6616ac5ae802116da009c5b582a10d861b145528b6116aa2b4c03d821f2276205c40988bd22960c1c99e892316ae2d9404cc2491ac1009e5698027154a00845b686b30b562d7464a891b103601ec10f8955227603849d9402780422db43ec8ad28043360c569847316d2009c2988b6502ce13f42d58b5d154a01ec10f802116c2020e071913b075e204a010cad3154a087c2d58b5d00f611cc5b480270a622d940b385a716c6008427e864101062dac35989890d9e1b1c5aa836301c2042c40b88131036208c448914b0ff2246c0c383ef07da09f413d80990db625340a0814b071a19cc3788380804f00843208ad301062dac2398b690b562d740138aa500f6146c3678b5528fa11d228dcaa516d62d848ec8475a2c22d6a013c47316d21ecc96240218f661f043b7802715a611cc5b485ab16ba13f42988b6516c6059c9b18b6f1c1e055c0108f370b0a2d7c343881f154a2d8403d821f01c620840c3402196c62d945b3856f28b60082013c08308e62da423a853126c62d8c5b28ad316d62dbc707815723a23cec34a8b5f0b1e2d9ca2d802688eb2b4c2d58b5d1c1e055c5b1851b1e69020e2398b690b562d7435982a10d861b145528b6116aa038c569807b043e44ec40988a1140211d45b283ad0a62020c0fe93ca88e716cc2398ad28b572b4c18685aa8cf30c3c5ad45ab96da19ac5b687c115a63e84239416982d24b92239cb6908e616ac5b6447396d211cc9d68b6a88e7148c9db8aa52582239433c90cf08e6497a6c1d3b715a516ae2d58b6293470c345b64977954a1f6618791e88cf32b4c10f8b610d9e2d5407086c316d61acc1878523219a2d6c69588df11ca190c8a590cf22da248cad6810b0b76025401880570186202486c8307049911ce94782270cf244ec01880e30fb21acc9b6847311be025c8a588a108ea2b4c1878b5b0b76030c40490d9060e1acca0782951017248c5aa4679a19e23948668ad28b571d2428b85ab16ba4edc552880b00f62dac3618b61233a2dba2d5c3d70a2e088c2d985a30d66262c9df8b6b05421b0c3628aa516c22d545b792a301c60d8c3e98e471b06268c651847311be0164018914b124649149d789770cf21c3c3fc8e0f032616ac26c53bf8a2e1d2440593bda76e2a929ddc51716c54ede14e929186122d6a8f4c29d16b5202e11187db0d66262c4c392c123d2237c47288eb2296228486789170dbe17fc0b48b550d9e2d8465184730bb2497c03b843f012e459c40580c282d317fc11185a306c60384491916d2b5a042c02b86290ce600c404a807b0c9e23e486c87ef03264a440b4882ea7672d543678b60a75f1f04ad553ad861e4eae14f8b5a8b7716ec924c29f16d516ee14e8b6f154a15fc3e982270b76239448b898d23f30a545aa49b99372103a8f5c1db135d3d669e382f50e0217ea69ecf591a79412633982669c6f0a848dd845f08ce19fc6f64b3ba18638da45ccb3b117131a645c91eb23f12cc663483091661298e39d8a62976b2ed49248b92a07f413481f843b20914ea6220959e92cf18544b353a7a5e218024ebc9d72a514e9623f8485041628e2688c0351a214e860ee8d6ea0c34ce483082549cfb0f9c73e413d840a04f273ec3d91cf94e7eaaa832d067101fe03f918722cd4e76571852117f51c363d8870c9957033c8ef4b2d98221924609452599561494596539b8d6e50d22cdc59b0ace406a9ccd20f1b9648fa06ac22b01a94df61e8852f07a94de62658b3c8adf15bc2c48b66a6bf4efc5ed53418a764ffc2a04c9989d23262195c70506561f2a992d32517bd3e56314824c898712b4261909a9eeb4d047ca8f749ef31ca43b645798af23de29a0d3411ee94d764a883d2a68750b47b85319879e0f340089462a60f163c79253058ce6553a951d2a30afa15ec5b752bd87fa51d2958c24100da00b2951cc290b12) (q (ReplayFast.packedGroup 6 0x9bc1b3820d07fa38443e283f309f208021b3c36906ce08fc1248d75022e097a1b4c367264209ba1b3c36700de452497a836700de19a466f436786ce33e2100c2010c410d9e137840107fe08043db87c51bae2ce2100c7b704de080487e83fd07fe337a1b2c4491c1d0c56301927684df0d94137836706a109be137923315a609bc3e487b704020da43e28b5501660c5491588bf0e02432c8c98dbf1a86008218ac23f06ce0da46df8d931b4e0ba418a8bac84df2d546df8e2306ce0dac37b866f0ce609bc6c946f79b9a00f469186f7121a210446e8d648def37346918603088a0d9c1b2869b0da62f1c97a80ff01660d9c1b58d6508c2070437b8d929a472b4c70e4b5596aa348a569cb5504ba2b4a773c6ff25e52b4e8a48ad296ab2d5461c49e593ca1dba763c4e51ab52df621f911c8efb0fa4aa1416582ce0592268cb7d0efa134425c90b280ff0f8c02c807e87933d3c727403387923bbc0198e56982f376439d8c169d2703140e1890b14d139de35b827c9c8f115c7184e0fa0be221400980152299371e054896308592d8e5b19083086e412c6e393272246076c70e91de8a5b16cc0c0852c9b8f420c21d90a49b1f552c88382b89b170a8495c4b6396c63b7a087cb55021d0f1e2f883c6840f0814103491f96aa247a6c4c6091dcd15c63019404832f15c40cb4d1986ce346265dcb551975360e047910c86db15ec1b6409984ba026259dc38916752a8678088578b66215a10ec21d15410a2e032828a8d970a843654d7d8096034c511c1cf16aa288a243c5ff090d24c6498925899fb532c9574a0b941633f26a5c6091a951a26222868893ab1af44ea41a186ce06824a3c22b128d0f1e2fc83c69a832d546c74d2996aa477a654c20522ed329620f87568683145c1a04ca1a43e362a1b6c2230a2e0db264cc04f21a52fe63eb87d119412fce7c78ec71efd18e6a3c90770c7236225c8cd0905bd1b2e3658bf9053a2e160ab8b0586b20b7a52fcbf30571224e52789410a7d1b2e14b86cb00264a72365c22b17f21a04365937124664e245028ce08d972fe48804639802651aa2f7c67b0da113d627b84f50c720f421e5c61b1e250f2601a803f1c9d0e661f58e808213089c911810882ef05dc2f485df0d520784365847f0c6217bc2f585e90bbe1ca4819421184223e3c3018f7084231814308904a82ef1b2c23f83cb0eae297c5518a5f0bbe1b2c3ab847f04220e9c8a0863103c20f2431c85eb1da20e6458286cb08fe0f24318884b0bd605dc8c6918129b64ca468d43998fc60e620f0d0f117221b2c42580f508fe0f241e5875714be17a42ef889303c22a8c108c5df075211820f0c5e90bbe1aa42ef8a5f07521b2c23f821114be1d5c1e5863913261bac55186cb08fe18f4878821114be1d5c1e583c9109608140ff820b01ea2e4414f85df0bd217ac2f786392402224c22f8b8518361c8464c8593230a07840ee83210599078694681e09933166489783552051224e03783ad074e446c357914111260a7c5a08ab3071f2f4c5cd838f17f5224e5598bff17c22fec5fe8227112532563f38ca897231b2c3ab884b21e207fc5c285cb22c20a8a5c2c6cb08fe0f2452f853c96fb1df47a24b6f87d6367c8c3933496db10fc8094b6b80c60a845514b69830a34425b3c04529612d961608ff896c710fc841458b96c6162c2bf8b7a96c72df464f4b618c2634343364127824e00825afd10f093a35820dbc337036e07a40104b5da40e47eca308d2882e305c41794b5b8fc234fa5acc84d2a9d15be3d887b90f8215ba5abc57b0afe382a5aac3651afa0d9c19c8dbe967308343e28e110a1237641fa84f8963b076c90e4ad384ba026497a4aab9da20562552c04b21e515962b28efb1851210e421923885571dec15592788647184c90783230cd91b8e3e487b30f821b8c6524a2789e6129a110c2212ab5287611082d705823c142578f0a8ebb06743ae432da23a025c98742b5833a0ad41964a01a19628ea147c47f051e120213fc27f04bd1d7651e833486471d943ae8ca4840f080c1038322934704b45c242a780760a9a4c5c03b261246e24c4cb3905bd261e01d83a092ef308c50e49558fca5712370c167042e15c40cb81490dc1247e0ed91de9233116c466ca7b19de19ec8ba88918c3231342704877914637fc7384847a40e4a9c83048339f3e4d6a122c12f048a28d40e890da84d3008c009826901e5208630e8d8c901b22cc903480b836200823ecc04900c60fd404847ab8c364ba23a8d57105e91b6e3028dd107c62462362c60507c60164688469f952e0bfc55546998f5619e622d92668ccb115435646018226289a2f9d1b9063220e42e98d408187025486b880d12124c2c06183430d3d16ee2ff864d245a44622d5c5ab1d2639dc1f28e908b5716ac1f383e9217116ae83283eb20b915be3e584e124d207aa084c1092b5a3c022a4c0571a21151e30586988a47146c6d282ba8a374b340f44475854611ce142825e87df326410943ed8fc2199414d43afa68e2fd21c6d32d0c010e0e3aa87511f490e068c682e0844308842648b9084433dcc2598eec832f06448f241698d8a4f220a0c1db1b8d038e14a8b9e8133096417c402195a600845b4822316de1f4c0a08b6b276e2a940cb9315013223ac14a887516b60d1496d409980422da4111814116d6) (ReplayFast.packedGroup 6 0x180c445902f1c32133c0d9887d1bbd222e0ad86031c5a1864692931f0c5a37f445283d707ca0f6c1f48e131bd233ec3b0806309ca1c1c711462d889e19fc6d780232a5110f6692815b1c5a12f4a4f88af0fee226446b887f1256389421e9029087237f433f8a7a887b16942d18433294637f422794a11c31056e6928e2d02b60f5c6e792430c3a18b44618d451c3e4bec8718cfb1116359c00a83e31c2637a47638e0d087a386497f84491932389221ec4b9036610cc2d285a3087a16346fe88db089621048dc8e24918738b46e7861d2a3e056a445ccfb07d6387a316ce2d1b9e18740ad83d71a4a18b41d18e2d248610cc2248d451c3206cc445852b9c5a16942d385a30e921d8c70984c50302163429588c311a9222e716861d0b4a168c445858d097237ea445ce2d0c3a234c455888b1bf74c7c706462d82b60f5c6e78d251bf638b49218d451bfa389497f86e90c5a386470984c5087937ee6928c999bfa3e946b34a67a792227e2708b48911712e4a4f46f989c245d21d5c591033e08bc0f1415b82b6351416b8d6682b73494716815b1b9e46fc9218da308660fcc1f88cfb1c3e384c1d58e191ace055c0d586f9291a236a1d5ce2d237e10cc027861d270a0eac7128dfd294a227c2a7c8411ba2359a0adcde91c5a169c6e791bf0866299c70f9333111622243fb88d91132153ca518e251bfa17fc2248e1902b606ac37c8e130e4a4bac3a4896519f5056e02785a50b4e326486d815b1c1a36a408f949294cf38b48df8433009e169487a92e71c2633ec81d888b11121fdc46c8899294637f42248e190df206ac64c90db1c1a36a42568dfa8df338b42d285a30b1a12b45338e0c89370ef481d905c82531be4094849aa10b0f943018396a0ef2264a52503b8b52169ca4a502d80be017451143bd8b52169c1de443d812e16a42d2843d293a40ea803d02d200d41962a883ee8a9f10cc22594a31bf9139e381831b2332139c2a787caa0bb35ec12d8cf0a0ab387c12e8cfaa09716a42d3889721d6221c43c8b35076d40ee2d285a3087a528281ac181118a14aa6f5c87f0366532244ac439294622546f5502f9a4a38642218dcea05b447c999502b9faa33ea4c2c5310fc62612814ca2f1acd40661ed93329c5b359c16c8e2ca02700f4803c60921c13f562d485a700b20f741db4fb9886e52927d2c5a9224e52e444f4fa181e2251ca6c4f9f80f62f1c91381869d273a4c7dc4f738fc64ee2786c9d91b7d39f60ce834d03c939ee67a8e7526fe0e9273accf5073e50e251cc9331472331a50ecbf5181a30542b98c108443088450e8a3f858228fc7864e6f9cf639bc1f28e7c9cdf39bc1f083df1ce939be737903a9e9f077440c4f45811e474a583c30905fa2c1a19fc33f20a93cfe14382a29e2709641bb44d1a0ee118a25bc4b709a250c479e44b789a23d1479e84b71e7d3c460a38f169e1705dc99695869d273ad42228fbc8403080474949e5840227922b7c2010add27b610089ec92ef08044bb4e9d84023a72191c20106453c0610091ea828308040a04efb84024062300c2010c0124661008918919b08044664cab840232aa69ec2011a7926be10089ae9dd708049d24cc38402330a711c20126b9275e10089d681570804055432b84020caa06bc20101ad18fe100863e9473080451c49fd840227f218dc201063515d610085749c3b08048734b8784022e1a708c20124b5383e100902e99b3080466c4a0b8402282a6e6c2011dd518be100862e894708042514d638402358a537c20114dd36fe10091369b5708048d64da78402478a6c9c201227135d6100902a839b08040e64b8184022e024a3c201128d2fde1008bf691ef080447b41c984020722341c2010d0535961008fd4948b0804522472384021c8a53ec20114f933761008cdc8137080404d4d138402344a5e7c201179d29961008a64945708045154a8f84022a3a534c20114d128561008a1492a308044a849938402264a270c20109c1283e1008a0e941b08045064a0984022822503c201140d28161008a049407080450149ff840227fa4fcc20113f125ee100897a93ef08044fb470384021c0a4fac20113e927c610089f093d308044f449e1840227824eec20113b91c16100870493b708044ed49d184022742492c2011249271610089c4937b08044de47cb84021f2a109c2010425350e1f5908a87df08041f74d239a4609fca908db49a470804121872523c61d7c4a689f5050636d2266c4cf09993476578864915dd33e616082d71e223c141ed8f0699bf0b0416b8f1098732fbc1868ae0965b2cb45f24bc7843e48ba19dc02106764c925d6d33f27dd2d5685490350e9e42924e0c7b913812246100934d1122402a59ec6051b552ce60ab8f1695a719ac50942a5854a34e24b3c7251e79243600a82af20a50e1608f8384917f45f49694843898e132479e438583560e123e4c20123d91f1699c9107235d1ede9d49085086a429a147d2a72a660a3a37bc44d296113362668f3c8a234bf4154851122cd18b63b189668c430c245e843fd9c1217221d7c04f0096119a1c1c62d26c50dae1d7802086d3401c81685b11ecd0d9e1b190b486070e0caac426f8c52210a11fc23f1a3a2b9a11fc3031679080611f82490402097c13787c504021edc6eb922a841b02d43f74201987208048eb826e8403)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e37e899280cf07241aa40298dca1ba43f082a100ce00a414d87051b4a1da439e82b880cf0a643f082a11a7e0a6c4ca40298dd229fc37486e50fc20a844c987370e72264439d89ef04be011406b8f56800b18544fa85fa800700a4001800502524af46e7400580ce384c1c48003023e0fdc71686150c621d8c04c866c8007000c6f4810f00ce384c6b38e1f02e6373c1f481350272383425a80048273019c7098e2d1dce04e209ace1f021e019c70981731b9e359c71681351c1a139477384a70bd904d609a8d45058214aa0b9c0291c5a01340adc3f110d9043e67d80671c26000c6f48d6707f2018c087813985ae3512087c029251a45cc55280c5021d04d625e91d5124d04a670980679ace04d467d8067025213241f3817f02b504d6033825d1c3e06040338129099201042d385a307ca34bc8424129800637a46e78067005238b42d385a3264e18740268e19098a04a41eb83f519f605fc29488c1110a4c8485e90eb08663894a528dfc80cf35140338029039e055a033c067023e00a402584fd1c5a04d48698dcf264e187492190bd0b8a32fc8b991051d5d04d608f80290096070c0ed92ed1b9e00a4716861d248642f41fe855b197d047e0018de880cf000c0148e2d023e1bfc6a2804b2322019c09a817313ee04e42788dbb03b2434a0b9c02912d604c40258cff005904e60148e2d0dfe464402580030b520294051936713ee13c46d98da11be236446f28435113904d611790d280cf00a40258067026a073c8694067805225ac098804b0006027c01680671bd104d60148e2d0dfe464409a8139040602846be4139805238b437f91910006168c10984f11b6637c42608c0e826b04c402590d322e6070c0e78f83125e05cc109411f823e061409a411f823e415209ac11f026a359c02181391c19056e2d385a31a5e41ba09cc5a70b4612bc29485a50b4e230446288ab10fe124c2e88396823f359c1f285a70b463834257906f10fe23143aa8526800b180c01b8397291a220a001c0031c3e001408f862720321fc447c9348823f04e47094005823e373a001c3db000610cc09c811f0052373c7098e250c120f64002815b1bfa114470c84c1072621e43f883bd04b63602001c4330272047c01485a90b4a169c22d84531b9e384c70c8dfd07b2130400185cf0b9a105c45883b4800716a42d285a70006412c1db800908310f6e1ed8e2507c31ba435643db84ba00161ed8139023e00147168dcf1c26383467d860902b61bfc7ea8dfd0fe221e44748dbd088235147158e1887b704e408f83db1baa0f8467843db82720f741ec8d0082b716a42d38609086e3ee400190eb076e21e48f34139823e00140148e2d1b9e383409c85e10c3218547128e1f1ace0f6c80c88890fe2226443c8fb9132e37f42208de11c3104e608f8dcf080233ec0ad840119f604e43f888f91c5a0014706811f1b9e097470f862720b21d2498f44019c5a001470684011a0e387a200c11f1b9e3f542a7888e82b70f6c21c4139823e373c1de901902b5047e08f81299c5a18746c68028823f00a40268e2d0c3a0f5c09484011c3e047c999412980520134716861d19f640ec08fd32121ba42f44448e25086641dc6fe4005823e384c0148005009a38b4975886d087a33ec1eb8897110e40ea002c0051b9d047e08f84ad0966351409c81290a55047e0028dcf023e22bc44c843d9c5a00a49938e190c3a16a499090bd087a389209cc8af113222b44438005005238b42d48139270e4c9c30e8e251c3242f421ed38b1bf904e61de8d7b02724ccc24d8ddc82730f841ef8cf104b6377208fc5a50b4e527c24a811f0052357c6a240058b5216942d3843d095e0f6427c84950926001409c44f98b52169c45687f7110e21fc1da83b70b9a2cd221ec43d096a12f42c684f9025116366a2852b805236a49e88e18887b14ac43c87f1087914ae71685a50b4e13e4a4f84950926001408f85d10de20e5c1ed83dd1c2614acac58d048a5749ac6a244f9915a221c21ed019205610e612e8e1e82b7360412d8e1e8273002c2e895bf076d04d61f39054805300a409a81391b820b446b34139a376351209ac15b071238b42d285a7205e04d471284390272359c7068a2f10f222ac24986f11a6d10e609a8e251c32056c71684b51c1a04e637f8d36826b38640ad80291a8a38b409c84c1096a384c70686ff25e637a409a958b1c3d04e60ad83891c3240bc0148d451a4a16942d1892b10fe23642c681ab02ad00a6692815b007a16942d184391c4a11140148e19099e37ac6db402982b610e471286091c5a10f470686ff1a4a16a42d280291c3e04d46f481391c2613241f288951bfa54a4681854d197a0efc6454139887238940148e1f026a37a4716843d1c1a34940ad84450c121bfc1c485a70b463b1c27281391a061c1c6fe8461114a32bc1eb85bf0b82337209acd2502b600f41ed9006805338b421e8e0d02b6185401484c91a0e384a014ce2d0c2a10f47068d2502b610e471284450c121bfc2d485a5112a37f4a948d030a9a00a409a8cbd194e108452785fb2b1618c427c44399c5a10f470686ff02b634942d385a310fa387c295862d22ea37f43a487630872528c709889b099240d2295c87d1c3e38b430c843d1c1a34940ad8389205e38640d9852b263d21f621e8e0d02b60e2469285a50b46) (ReplayFast.packedGroup 6 0x3de16c8b648163101c85b80b107c2172c046822f0dca1f9c0b4896b01ee1a943518a6d0e464d2a07bc0b107c2172c11a8089011a03dc2038405045e07fc3f38169269633bc6a9896b0c32531454794d12aa2314c1ea440787c202c447d949887c302c41f081691032095c044808d054603dc2e284050cb61ab4907844f21e20f542fb84068cb70f844b585c328ee35bc3d980850dce1ab49078b75211917161f080b102d223eca3b8407969202120b4c169016223ec07b816922c2101c35685cb045e0d5400c81ff29a21b943f38d53080a390c2ce921909de44ba203d1611de105a6a4c907a816303dc2068663081e02c4a4c84550b9607fc3f38a8f05320f2ca6886fd0b4d02c68b083e1054605a41f0882d22c20a8c878896b0cb6101c33285c30b8a35bc99087b10f5e07ec0ff86ad1b96483c1aa88f101620e748a98335159a3ff232dc3e1105a458415190f101ee372c9078b490bee454a203c3e1105a43c44b580f7010a1f8c6a489ad0ece2544340915287c303dc047840f29d6115493340f78dd20f848b0945501ee023c96294eb21ca08cc3d8845508b6163c20394150cb6343c5a484f7159a1c9e1ac8f5681ef0f84a2a91610dd2184c6e586a9289619fc39384550b1e0a8c2dc90f101ee19ac12e820503fe082c4dc8b4921fa02143d883551e6213da393c6e90c261aa46e591610b8a1c0e0ff85b9854609642dc46fda35e13bc3e244a389461c0c3a145658aca2694607466d813219b237bc4c3212a12c485446f581320a8a378c04d0ded019e3c080668ddb1e1450146e79c4e43fc07945519cf633d473a83a50746417c2a880150bc64e02366ce9f1e3e111479d46bfa9ee4462334c3d71991100642e84008baf1b943758d12894308b473e426d863a175c05184a10be209b415d87fb1b7e00540b68a69131d199e0ab8f3c8cbf1c7479e46578eb21a0c002462f807a00dc0218e408c5b365c6b48e488c4305340a78ad48ba335841298b5e8b9f089410f8ade8b9b476c57245bf8fbe2a22292c52515be0bf617e8ada8a4b142c1848524897f424c85184bf1e69072e0b393588197072c06580c5121629a20b8c25102e116a657f8af51861169e04c825e8107059c10f807b0105168e3c291808b0f129c6b0912c852317ac37e829104a915d6380952a80bf017402f85748a4b0bfc6204519984a506c5ed415d803648f2068c0d10192057207ec9ef139a097a032c06501f913d63108ae082bb2434016409982ba19a48eb80988937381412d928d00ba35f21ded0471f1655bc705415d8936197c33483bd0cce25ac0ae8dd9183614643f390fd0b8607f40ff858f01321b9c87184490c5e004400a884b0be212a427a451998b21464292415d8b0e0264334815d0dda1b9c14f82590936197c32b83bd0dd2199c4b585a30cde17ec38285a5a3de2c3a2d1c6d321423e2c18c8eda8b0f1bb4373825d053e026414c849b0cbe195c33483bd0dd2199c4b586d30746363487184630b0e004c52389e1161e1d048508e851f1619bc37a449b8866126a1dec3bd013116362208f8c8b1300d463e43bd877a1b9c376829f21ea199c2c4920d1ac62c122c4c66929ad161e32f86e90cae25ac23184212a6617ec002870505be155e4b58351138237222a7ce05008a2a8c42288cf13a114ae3db903e8a53012c1288175221e27dc5354527986e4d4a27fc0a3252513163808727098a3de227cd05703da3e6a262c66b237912ce7c882d71e7509b6140826c895b13f478c44ab89fa50fc6ec449b877a026224ad0d1258104260708108892704444a3443d92d61afa1b3c999136e0c2458384ff1611005e13b80170d99000e00183668873000c92844298006546a20cc0030ff1105e001882e8803000c3d643fd800623d21f7c00311e50f6e6ed8ad312d10ef6334931a876f29ac82943b58dd22d8212dc05f2519078e5f0939d1e85067e686861329023134501417386b20d140b98f151e3505ce1ac83450b0d04e627e876d1bb1006612d82a1079619fc7c08019080a018c1da949914f6354c4b5829f011a04e421483d502e6067c2ab84ef1325067e91d8a6082e71db40ba915905c208fa09cc3cb0cfe3e042028a7b0eda2d9c1df85092002143200cc3b50542096c5b386e512d60fe44198139033e05cc1e18425090a07fc0f1801925a2267a0b9c67f05423e04372842d04b62d9c1fc883302720ed493880230036004c0b98a7b12d61bac1de81fd07b6282c1db43db8046006c0098a0b102229821dec19f140a078a1dbca6114fe14ea0b9d0d50fce4dec0b941398542096c1fc90d5076a19fc372896b053e04e40ff8237090a1f9c0b9c173085104e6044867f011a21641aa83f921aa33bc09c8d3925a204ec6e383ee876b0ed414f8358876b077433f8a7b1b310e4e8b0835884b70f2c33f8f8114f6102417c806d053e3f0414c8b5a82ff49cc1ac4173a59236142e1852f1e4a0d5209cceeb26b504d682d932c825302ec010411f823e327c5bd85891919047e8638b77192100a637480290c320a844b5811f269a460453690630e6e1ce439d867f0d4603646d28129095604d49908139294e24c488d840e8273311472188771e82346a09ac11f269a1cec39b82a112d629b43518da50052460433f80d9025212ac62293288253067c8f8411f8052186439480290eb6)) (q (ReplayFast.packedGroup 6 0x72e2db81f712b5065e0cb87a70395235616087290e023fd2469c7251ff1109e2f4842691a319ac8eb46f78dee4272003c629000e0c5231cc02314ad0a6e9b1829a89a318e426845bfa2ca49722d4ca6d23a1165e6d68481077710942cb436986d23b02084c5a907762a642df8108867b2e545d5833d172d12de1708d6d096d1efe5fe8ab317c22e6c0a58bfe8e5b1d3c7c9450f8e32055a282c34b0e59072e28281ca8107143c041477d8c16446239fc0370ef91ce639c89e48bf317e43df43c78e7e0f1a44ac013112900e659d803882d30fd40b4415d802205722c4c0430b11081e0fd82068157081405548cf866e4e7a0dbc563036d156e892855a815302a474e46e18a0a1b822bcc4330af11efe2f187be815707ec05548cb94960bbc2e246fb86e6066c4bd82bb0dca178c9e4410f8df6043a37ccb7517ee1be2461c9f52989079e996920705f107960f381e5294e52ca162c0f7058a3aca460ccf9186522c634a85850f3b1e74a1a48af8afe473a291d3910a4522b629a80b090bb31dca0d8c6b1626319c71d8c34871f0e3c42e48a5852a095244ed1bf110b18749b285ec8c77186c6268993053e0a6431d861b189a4cec442801104aa0bbc6e4489b8d5a1bac372861b053e0a649c188850022004c024929d0b4e1abc6778d530cfa095424e89ef0e42372416f489987c23cb2093c1e9024d225e05193e2912b008c05180f28c1f183c30590ae911f0b5c1688f1681cb011427f80e5205a070a408c603102107be07081ee831306248e041ef9a564b0432081ef11bd1b7e07082250fba4b6c45c886b0c8207be8a581ef04bd043635b88131036452c48d8e770dbe0924086488987ae351a397c6b70e5d221e335840e909727d469b470d8fc6286a162c2c51d4d19561848bde846b1fac11a862fa376172230fd3e119b115562aa804300763b222aec7390caa3c722aad0511ee113e66bc910514c1108603683d087db18bc51b8e5300623aa2198c3311d9600ec7bb43318086232a05cc88906620fe41ff8403005e42c40ac84f908fe04bc0968023254e14d42aa8a7f01724a7419a842107da0a7c00c83391d7e00ec7b144218d5a107c22783918aca1eb205cc5552162222419883ff07f2100c017815909f204bc09880b90c3e11fc4b5842115221c341c840b991120cc404783ff005e42c40ac8555025604bca7f83d70d3e157489a80b900863b222aecbf522421c746004555a162222419883f907fe100c4b584f908fe14d43b084e12a4227d4a8b85fb1a6e53842aa8553083e24cc7b688868aab023c0ab83f9254e26043c444f9a16200bc4b581590262007429a87bb0d861b1c9b18ded02ae13e423d81a3228211844cd9329110d13e63dd812b026204b401184811c1e15746f7447192c600b42aa884a866322248778889011219ac047896b07ae42c4017952102ae4bb49b38159188a250caa5825720c6460450a94bf066246ec4ed855d01f611c43b781eb0c3a119c49989a1133613e2198d51506625192444d0b1005e2224078888b82ae08ac5024889a16200bc55548879f1a00ec76e429b8fc20a6a1c8c5fb04ae0e4243bc34506b2073a436c61d0e0210f201cd0c31d5200e477648538c4e0c52422c7e10e4920a601485408f2f1d6c3b08b808aab02b4109442f8aaa364c2178c2304250f461e8853307a9093639e893883e72c8417f8c4a80f3006c00888cf022e21144e840758f2e1f4c17f8075053a1a7c91b88e5219e2f1c14a80e1172501d63cb829d0f2e01d4010830d10da2b043f2819b155a0d0455b40758fa616f447080dd11be452c3cb830d10da0a5417f82230a420d2c0a3872d228a160c0f988290f36050c03c807503ea063443b8ac1128a25245548abb155a1f9439e800f225e212442986b304fa09ec12685d3207121de14e879690db1e5c3e9852100f648dc6f981f311be2394059802110ca433c5e381f503ee0384542813f05860b4c50c92cb052a2e523cbc7d30a421e5c03d82ff246e37cc65181f311ca02cc7e0830917aa00848678baf178e1cf40fb80e1150a2e5c09f86cf1c2a093c87d8d0b26de57023cbc7d3044614841eb8fc105fe0c245d78aaf10da1cf498a88df229621dc5e98297172e1e5c5ea887d0b4200841ac8345028e2ce243ec0f1153e022c12b950b1272108c7744797a3b61e5c1248bd890ef1a548d58297172d21b65ed82a1155d21765fe82a11565199e96a866690b3515444247998ef2244c3cc48339c0638ba2f9c60b0be5073e7b282d9204215d47b541c38d7a466c05181c3039e29ac0168a8b050226f2417c18126f11f26a2a8f468cef38244fa952a887319dc21c46318c6219b231bc7c91691007e008801f003a4f5c51a45ef8c6e17ba408c3e51b3e49d484247f9804609a415d47f78c2619b23dbc40922f24ce23d6c0f71ebd1e1607b899c8ecf07140e882128e87010c94a403f808200fc71c47378bd2178433646fda2aa2f1a373caef152e2b646958aec841b2d1c2838b50828b00e40a2820c8ccb3b5c361949713b9196e7438f872149105e02690dd082d172e176825e8b8b1f2c190897a882f013420b8d99039e357c502812b022232ea20bc1571b31101e20b88d083b7076c16f43e187c63ce2171d4e907e20e7c1d185df074a00441e984e5289e3ccc7c482e3213505a61d385df2659) (ReplayFast.packedGroup 6 0x13fa1eec3dd1cc639921eec3dd07d23fc210dc0990c6d067e30993c1033d02ee0c880bb25be086c41387a1118e152a215c8730dbe206c940405f80be4a321a4c5e10be219fc848424388660d2211cc0ad188d02e69a280a919ea0f5c16882d7164a0f3c9d840ad87ae33d4054849b276202a467a83d705a6153c59240a9914633d41eb81170226046c2ce80a9015a118405c8243015e14e49898d64817303fc67a81170b2e02b6056859d19ea02e4054811709f6228c9a2823912664504a9693e709c20b64676423999ea045c0549345015a13ec07f8239085d0f1e14e8f428473228c16c82d119da2c943ad87611a7902b62ce8cf5022e03fc0119345015a450421782d905a20b046768b25134e3212056c3d719ea4d1411c8117054202e405485550b3a3dec12b829d052e024c6ce80ff114613f420880ad0d421804549842f0106091c339913d2a9a3a4c32286d50dae20dc426826504ce0d8c29c8d6109d226dc7be92f711da237c3bd88a107de0bac5da40a999ea02e408d82a1052e0a7412b86870cfa17dc3f18825078e10aca9680a913de57049f4936526c510ae1e3802319ea0a7433e87e30bee4d1412b8117023616748a0842b12ee1cf4ae08769134e0b4459243c799ea0a7433e868704ae045c045859d049a0f1c8a08bb2885733d408b85e4878f33d405c829d0cfa095c045824d0fc620942fb86870236044ca96842d0d1610ac2fa83c70b220d6419d8b248d0f33d408b859d017228c421985e581fe10ba2ceccf5022e03fc36592670b2f10cc217d34504222a4c0e08c4681730a84a67906b0f661b1c05c8687104a13ec6f693628173533c3d987c120d633d408d8113022e228c1eb808b010e0a749a2828f0172505c211887d08ce1f1c5879363085e48344f68cf8885f1eec2cc89b70a7224943ae89eb13a626ec4af86ab24a902e667a8117053a02e4499842595c60bd61848bd28173533c1eb88a319ea044c08d906b04ae022c14e8c7326c60a8404186b309fa158c4eb80b905ea165c29c89b714c6315c2f289c885eb0f5c4518cf5023641aca6787c104ae1b1c043829d18e617dc65486010f664a9c05c842f0152296c2c888cf06b22c9205cccf51ef64d1408b828f07ae228c089811b20d6533c3e0825701160a7463980b9048e20fc4078837109a4d8c07f824d13f60bd40ac8093084a4ddc2ce8313035602f4766904905ae3a62343c44f24cd19f667a88a307ae095c63944fb87ae15044514481a00a408a22fc7bf15c50f3e768928d1df64aca1e6c7e527450f1e49b8d1914f90cfe30d8173075108fe143933882e705cc14e8fc082e722b49338173011e0a7419f9363047e0f1c30d825f25c2168445a8ca5038e0d6416a43c7811e0cfc0b98a7f053a499c36583c7081211541ce910106b237249b38e8e878f0a842f38b750d5219fc8da808f067e05cc11f91af04bd0cfe15091d0855f0e741e391a0847f14cc3b6417382e608fc14e8350847f05cc150808f0c26512c33587ed16ea179c35686cb053a0d64519822b019e08fc22a839d048a146a11fc08f019e08ac22f81dd1e8a28d4157818682e71b8c150808f0c26512c335896d047e1ab4365833f27324ab40fd8205240a506414e89af264205cc538433f8dc60a844b6823f16ea405a11fc67d0be227148ba41bf8dee08fa0cbc3cd079e17aca544187853a2c3a0a1c12f2541020e577808306122f6a041c14315de30440a481ab0106055c14e8abf01b2120474f4143985a00840a18c2b032e2f6c11687e509f630645778167182242fc38e814d05fe0dd40cd8bbf066e2f3414a873d053a1de45d38abf1a4e038410f8c2504623e7c5f64143861a2bba041caef061a30b461586e100421a1c27d8c1915de020c612850b20ea160c47080dd067e2f3427d8c1915de142c83a88e101ba237c8a588e31046160c3f2822302ce278c4ef81470a0a0d2c03a8b8f030e06fc60f814317da0bfc0fa818d00621e1c5df89ef053a0a5433586b326c62afc5d3827b0e1e07dc339879e8dc31a1c3f286e103362f32370c68715de020c6128c2d00ea2fb4370877905fe2efc3358ce318221c3c69346e18d0e0cdca8a468797b6065e1848aee8107020c5f68c2d0d0e30ac38c951928ee00849af8bdb0b1e065c60f4687985a2bbc27d8c190d0e2f6c3f592c9241a158c2c78c110042307c0a4848b0e2a4afa343c30f15dd020e0418aef0e3230ac187897117b5020e6168aef09f6306401086e117b64d7c1878c2b032e307c40f86870105065e3ea8aef042e0dbc439886910de22f427d8c19032e3042370c733183e1b84608473395de13ec60c8733103e020e55f808318091b8657784fb18321ddc370807b0ff9146645f908889f72bbc46c84fb0a3230945f68075185914663358c1109f6309428b8a130fca30b45ed83470a3113ee27d8d6104b217dc46cc30d18551ff614e8abe89f70bfc5df448182522ff223fc4330d5a24ca1c8c0f70ff904f6028813c87070e0c33f92a711b225b435684091b5a107c2278089011a366453582a325920e421c1c8d908fe1b1c1c1896d0d5a4d8c202848123763662240c47f0f82120410581ff24f6409c22f8d410a7613ec5668ce091b3186c41693c908fd0e0e4b58b750706021246bd2d717fd1e9e6088c150d2a2fd22dbc9410edd07de491921704f5))) (q (q (ReplayFast.packedGroup 6 0x2234247874d09863e247c8837f09621bcc0068a2911de23fc338890f1f0a12342718f8d0d2211245fa400d891e22342618f8909620ba47c882650e9a0864314823b07be0fac7bf8e5700c622347c486f3009e05447568391041e29ac7c6800d10623e140578f5489870b64247c21909fa132c98b8391091e083c854448f8432132c44684c309fa1db460942e9843213f426593850eda4c5c1e5888d0dee156c17490a9210e123c84d42e985b23e247c6848f1f09099610c84cb04ca3e3a107c04f041d099616c90ac8433490c02784cb26ce223410c83d71ea23d6c7c482e90ca609947bf44d18bfe3e4210cc88d24860f5c02793670996086412f8da30a2618146cf88f90fe20b047f989b31fdd09961fa825e8433013c9b382c11f5d06ee0b284f1099613cc92190ad02a2490ca6685fd1f26513c2198d6d215e178419b813f1dc606ec7e98219063a0e4210cc4d123c209ca0ddd1b91076242441f880f106e213401d8673038202549858265261a253c3be80ff0ef209dc10c818f0da61b5c15181bb01c62cb2289c2c11fed13ce27984cb0cb913ce0278f8b26ce0b047fa44f182ca050c38783908997132c00291bb21ea23442cb84f10a1245846b7835889e313cc1c844cba1ea0014255d0a305b23e2a1f7c7e923961bba0b2cf7109563dc416c82c102ca0fbc827416582ca3f147b882d10582400c18e8fe682cb3dc40b284ca86374d8c9d1831a82cb059450a904c89970b6482744ad852a0d52240c173010905967b8848102ca3dc430584ad1d92155487c44ad82a212b2200c40104f91196150808282cb0c4c7b88465209e12b49c98164895b3dc4255c2d71e3d1206168900288cb0b647b843efa7263f9a175d1630d2a506c5ef40038fb61e2c3c887930b6a506c46f88e717aa2ebc5cb914b00060bac8ed43db9b162b8a1c0c57b0e3a49841b6436f97ee186453343578e6e53ca1a9c61b25d20d3a0cbc3f1032d0d3e72b82d91d190b3e12f829726710b360a6865e85171a045368dca850754842d4426f84de4a7c16f426f84d60a74137881902ae08b41418f57235212b4513870b094e468c2c384ab09e20a2c7864283850644b47ab428389020b447ba426f813a1db2135d56f0c6e413c2658f1e84530b3c42182cc843739a4727880b1c89027604e800505bd0276a8a815680cf3b3c838843f20cd009601280a30142027c0334005800a1c9203ec30d184d001604c8083000a09741338bad1b561acc002865904b219ac10d87590ebe099c30a924302ae26a4a9087291eb21bfc04e807d2a2a46ec0a894e71bde11941ed8d1a80fb190403e409d84ce311203ed1a50c8a26da002c641000a027414e8297010601f469a8adf18d22b6203ec2670cd6001404e829d0c82097414b808301fe096410d8229163e2c44289807c845308a41358b010d6e2cfc662426b845209ac9ab86b715b109ae114822b0ac615fc57185a1019e09bc19b91831eb902764b586590cd6086c3ac875f013a1a0c32b894d0e023dac2f69243237605440ab89a929ce37ba04ec00515de096412e866b0eb21d7c133864104d625bc04e87011ed617b44d48d3c84d70014577826b04b20974335821b04ce2a7403ece851f7642847c5869300f902762d98ddb1a563a147dd8f8b1f9641fc02b8035013909ae00285b30cd6099c30a8d1511aa3e2a002c26b15da196413386152ace458462293cb12d607ec002835326ca1e02002c75f000909be3ea836f10e2245c45c90df0d6a2be2135caed04d603fc40c826704de369c38193ca84df1af44a687011ed509ae1339567152d00164b586f5069e0a0c1358004807f00fc77642678ec61c92118cd511d15063672b8f7f0f7a3bba0b2c2c11fcd057e1c082e102623122085c26f1245038e55b821715ce08c410e808302ae0d5c60780e315ae4b0446f914b25aa0bfc5b8829502be2e7a071c21704622b9c10e8ab706ae303c0ab92d50106038c3ed8ae70e920d8c35b80e10216216c48d892322da057c36e897f02ca19cc2ff862907de142c6fa8f9f031a063c133864f0fea213a1f7c2ff189d042e07088e710364b040c2810a82bf0fbc07086b712460924ae0815f26c90fbe4aa86d919c5057e1bb815f15ce198467195570c3a13f47cf910886af08c455b821715ce0874041835705fe314432d8d61052a32341248b9f00f6544a1abcae7182a01d432d8be484632adc10b823106ae020ca8a834d0fb60f5c573821f0fca1d2414a865b173e0d8c35b80e107b646ac69592c10bfe30545e58c0b11be23943bc914b07de433c491873504de042a1abc217181d08c610b8c0f0106085c6668ae7043e0a545cf8be501c201ec8e44217982a085c3f2920d156e020c5fa951915ce2f9414a8b9f01c21bf44c64217982a0084573881905fe0d5c55b8295173e2edc041916917ea038435b82170e7a08c45f2807b0216204c40a914b01ba45b4491850504c209246068d61260d009e11385bd004e2a120a0c0f1046605044f68047286d196e3358d328c8b088c2908cc4841b26d410689b11491065e27281968c6f210cab746319dde3a7c79c92b51e0517d6058853501091796852865b1ae241b22dbc0631c4516761a58f10843b087454a8aa68b2f185c1f986308a970c841a844ff9066199a27dc7e50b6d05ae0a4816a89d31e0c512442f822e) (ReplayFast.packedGroup 6 0xa84331840f0d5e0f2c21394d114ea49f49c28fe2857b05fc0308d53037e0af20f3c1bf02fe01846a981e7057b46bc1ea80630b4d079e0bf80611aa61b94058812d0dd21bac0f38663081e0a7c99d8c4d0796534410289d5242a0cec2cd41e782fe018467782a101b206fc058812d0dd205a415e9181189a186419881e6857b05fc03081bf02d233bc058812d12d60af42f0861914da0cac198c59f02be0a7c5eb432b80c20a8406c80b10dd2079e5bc85810b3e079a15ec17f00c206fc0b486eb1aa60a8406c86e501620f5c09686e90da64cec357867f084e534410281ff0416095c4ea83750676416c82195490ace28e47d983312012550c81841e797160dac76141bf825a05fc0308cef0dd246c48ba932282ff04b44b586e50dd605fc15e81e70d4629b40df41e782fe481c37481e71bf2097a0f3c17f1aa6079a192d00117e90af62ef861b03cd05fe096817f1ac20af42f186191d550af637286eb025a1ba48d881bf8e464c8a0bfc299025a396c2b6880d2316468a096c6e9037e0a7c0968d6123622c3a096c1bf02fe01846a98019025a02341fa80b100c60a844b583d529a20a7c0ff820b12c629bc0f48bb306ce510a0f4cc3d251506fe12b812c82ff04b412b817f1ac21ba48d8924082ff1ba4375812d00c6388c9aa932d23023c2c6a9841f22e20c843a89240825b0a640bf86e904be481c096856c82ff1ba420785a700c218ea096c4ef0dd6396c361829f05321f2c2a5880c821f28bc4cb83e51db63a7c29e84bd09ca3b62042d20d06b1018635186a512d61ba424886eb0dca344c030829f010a0be4046810f0e0a26441e2812d02fe1d049008939040607f41058b91019227f20bfc6a50d461ba437286eb12d61244689810f0e0a04e67198d98825b0d641a89263064225445c4410f8d461a944b586e909220a7c2d280858d461a944b586e909221bac3728d1300c20a7c14c825708124b74265863d1ca212742ab8f5680c31ba408786a312d629b41ff88ad00c2116422a8085024d043e087806102fe0ffc0f48455025a04e20bfc06108b211541e586a312d602c40df87a5039e0b7c14f833b241643242df877f2341018637484b1053601841ff81e9053e11540bf4061873a11541e586a30d4a25ac0588a6d037e1e9403084ad011213a475741bf8dd20e7422c845507961a8c35286e50dd6043c14f81e907fe25ac12b84a3037e1d0463c832b23dd07a6030829f03d1018622a83cb0f4a0a7c0308355067604e2030c45507961e9403083f10dca1bac2fc86e90d4a497445d85d1093e0af425641e989c6043c14c86eb0dca01841f8839d08b211541e580990d461a944b588bb148a07a419286b11f4e27e4566919919c107a60f490c91f4e27e48cc44e388aa071c1ac83452035018604c83cb073a1a944b584590d46018412f44cb85324ce437286eb0ba1130e9be923503fe5342258c61b26ca12b2030c6eb0dca0184206863d053217ec12a8705221e394499844ad8962338425691d0896312b48e88f5707120032256c6e50dd6212c1c84491942a40ca215c42b25b5123e2248365073e425a246d5331f9d058e150920f0d5a22d46ff4161871202ea007c16102c6003a218cd97206d10b6219806f07d610b4171806706ca39d2216c4332a060d941cf909288270e2405c912103da3e3c7bf874f10a50fce83484bb20e50e6e4f4910487270e248ae86090c06001485543818022268a1bdc51707010c165ef830915e50ba615080831b161a5432a42cf806e0e5a001c2a10006020a157d24d0d2a25d2148cf4d060a285c5b98c6518c2162c88b879d18bd099683284a88477177c9814219992e1cf400292ce841f0d3415a41bb87ee14bc64a41a39e9e4b22013c07b004d065650a9322825b05cc2fa92c924e60d12042c3f10c36470c50a81730d7a013c09680850d4614ec5278b7e825b0f2c9c28a7f111a15640964131801a04c40b241399eca0b6408790208263050c7b5412d8aca2d52087c61b0e42043c5a440e3853a038a095cead058e3af202cc6710c4e0dec2ff88ed00b20dec87587ef09220654a4740bb801a02ec0b240e5822e039205dd243264500360b2800d015e050c1c88241009e18749b2856f0e4a1d840ab92a1134626a467f81d10256414c1488728815f059400680af017618749b28ff5015e0b047c540bb82ca003405784aa80c30184036840c815f02bc3a48725015e13f412c9316815f02bc09683d7248613f405d412d815e0f5c096924309fa090402783a50272306c0d193a1026218e467e92b70f6211242e141a389fa05549d08138825b185c319866c817709643b640af815e095c0dd80bb09fa14249d083928177090427e804f017653348e18d1707e60efc0d190db02aa434c684812b025a1f14157827f2a7212b20d1d1c309fa1f2205dc2410e4a13f402786170176103431c83a5027251540aa40bb8c2e090427e8337009e01b47a393a121b6434c6848cfd221e1ec43dc82cf17de170c2b191610bc2013c1cd83bf085a068c6108bff00422b045ee8c07082602ea0ddc4fd048206ec9218005081a460444691bf009e055c8dd9521254213e44d481d908c6276c23c8430837713f4468876c815f13f4120804f015e4d9c1c840af85061c92006c165037608640068fbf05b23d42006c26504320ba438f86290476)) (q (ReplayFast.packedGroup 6 0x9dc07a8ead0c220e242aa806102123b3c07e8edf25f224f447c8e4521b2095c9098eb482133ab4084805b04ee0a5c0968e4501ea3ab4308806107123b7c9b4825f04fe01b431e8eb707a243c40df8ee10ce637446888b59106d06fe756867f0d52186409e405b80b63ab40848297025a0a5412f824f161d04b67568063296e0b5c74f405b84ee03d41c4829500b603f405c8e3e82573b7c7678ead00c21b1472240fd82123ab202dcead02123b3c07a83890aaa3ab476f840904ae3ad402d8b3c80c30c3407e8edb03a6099c76f8ead01ea0e242aa860300c2091c41c87f5021e03f476d806103a603d41338edf1c1610cc30182571d6a18a432586d30d5a1e9c770410f81ea099c76f8ead10721fd497c8ecf00c60fe441f888104ae3ad4235838b021e0456023928d0226222a087c3f904ce3b7c07a8e9f021e133c25e87611dba3b6466784e50e0e2542030c0fd1db63914756817d1d3e045476f812b237603d430883891dba0b64771812d1db2018425a893308ce2fd2096cee724ae3b3c26d896482573ab41688ebe822b3ab476d810984ce04f207ec1851c8a060474f80fd1dc603d41c48555008e001412b8edf1d6a204425792ed1db103f607a8389098e0614722855504ae3ad4408825d1dbd03d607a8ec901fa003475f8575025503f674f80f985ae3ab207acec9058a050c66a40d3800a3b7a042c0190d59018630c806126ca3af2030c2c11d5900a611280e10855006637486eb0052006407e86c3090a082c953896b06920184352808520c217ac69b812c810b35dc129849c80c3006407e86c30dd600a44b583490d5e1864096402981fa00643618485041625ac1a4958700521a94225920101720a7c0308115142a0a6a014c01901fa1b0c24280f901ea25ac1a4958700521abc1e5861905f2011c53583908053006407e95870d8625ac3758d9911861574689401981fa25ac00c86e901a618640848a6d0d46531c084802900321ba44b580d30c3203f40df8749236229b4351867f010a0e9c2aa816517c62f845f3911121ee386c1d891508213175c069c0190dd203f4069840500321ba43b681bf262e2fba069c0190dd21db498b81bf113601845f74019810a1eac0b28099037e03f415086d30032034c2aa810900be1b943758061119a139c0e981db232a3e5c1f982d914f244c42a191e12645076e1b581dd2645042604286eb0dca095c0848d9883a73ab409ec2d91dc5042604c80fd119a27d48ba875b22ad034e00c82a112322c746cc4019810a13f415080d324e60a7c00c80b300520a6412b8c75021100660698085054206fc939829f027a074c3d584fd00de076c66380192abe317419c41db95c60c245988c671592467463641d38f5613f40378e050486320463d8acf18b61f7c651413da4e602143d5809901fa0a844b586a50d46018437586e504ae04f470288930c7e120a09ec0611051034e04282a1027a036402280d300c2381209ec29f027a021414f81d30f56379c663842483a702143d5855502ca026407e82a112d610cc35286a300c2381437586e504ae120c31f89411a26104a0dfc08501fa06fc04c87ab017106fe37480fd1146186c1eb83a9010b021407e8099024e0b5c5f941359a8639e41ef8e88824f0f5c66b80bb1132393a042c1d309fa04d40df8061053e1bac1c480bb08b211540938337010a3ca20e9c135037e01841c480bb02fd06fe44d813482ff2eb4570413585f21bac3728a15025b36641c89323025e232a07ec12d01fa186c1f892e9026903f604c8a1501fa04b40bf82f907f21bac14f921f13e62c3a0bfca1501fa04b431e806d18aa396c8d783d126fa01842768cef05321b94375829f13264ce4459817f05be0a8465d93911352273c121850c826b03f472d921f05f251a4008801519a612b207ec0fd04ae04b407e809907f21b0c3758135037e074c096806307f20f4c2f58d3683a729fc29e41bf8dd635840df812d0d8603f409a80990542018ca5b87b903a6212c3b441d39a26292c67041bf825a03f415083f91da104d61fc87cb09d616da07ec09904be04b407e920709d60264361829f09961a944488fc081fb1bac14f80fd026a0184626813d8c322e1209ac2a1025a1b0c03083f105f20fdc14f8299267203f43dc8891189a18646778209026a53440ff820b0f720bdc09e817f996a0d4209ec1e505be4884943813d0a1a2484538413d8a1a0b4470d413580c203f4626861900324c8a07ec12d07e20be414c93390d86462c14f806119de1f2c17780fd0c3204d400c8f56826b534410283351b92405a07ec12d07e20be414c93390d861f2c17783f723160184357867f29a2081419a83bf078603f414f896b0e4604d429d872719de287c5c3813d0d32076a09ec13d03ba405a09ac12d00c21abc33f83bf07820f0c261853a825b079c096817f0542018437282bd065605a46a9896b0dd604d493e94d111864c8a09ac32b03ce04b40bf82a100c21b9415e8169078633bc6a981bf016225ac19882570bc21864536813482d3529c7004135808e05a48d382f3026a057c2848324826b11e40e989bd077604d2179d4d1161e082c07a8a6b05e50cc60f3817f057a0f0c4b5832b008e250c0308cef1aa606fc058812d0d5e313433f842729a2149c88d93291fc50cae0bf82bd03ce06fc030812d0dd2) (q (ReplayFast.packedGroup 6 0x892020c079054201040b28e47264e4c8a020c13d04721b4c020815b0866043a0adc389008a08e415e801905421b4c5b38e0726863d4c6a5413d8c8200640c68165027a056c21993430fd22cca0c6c07908ae105a0adc6411cae1b4c11c813f00660064069817d17063d4403c8ed705420e2409e8433268603647188a2d1eca4ab47ae413d8da608e400c80d32a8e21ec3fa82db0ca233dc7c9407984720064069815b02ca01e47c4813d1cae0b4c0be8f65070e0a7c929413d8da608e40ad816500820af42c6810f84ae04f203cc2391f1a056c0b284cf00820064069839710f61fd44418807027e01e4361801901a61b4c087801901a61b4c72b82f92922063493f8f8a80f308e43208f8d02b60594267804100320af42c686ef297e1f9c3f482f70f2a38fc5fa845d151a25ac03c894b058604ec7ad42f784720af4369848682b7190489f80190c3a056c37f843d29dd056e3208f8d057a0a843788f85087619c489f861d009a08e400c80d30da63e2425c82f70d2e1e5419288f91ae236e43288f7f1ea21d240ad929b1f16526414c88b30a110c962a2801921d622ac995841d272a3d540498f5b07de4dba17bc905120e22ac3fa85d5077108e615e80190c82034c76b82a10da60f5c11c82f71cae4aec1f483eb0de202ec7c58f851dde0b8c83c88210ce210cc7c68f930f221a5c48288ab0c0e3e242728d8d0bc632e217bc23907ae2daa11cc3d70166190411c8bf319e63dfc05d83df1dde3e2c9758a5885e70e2415e801905424d0c24b858c857b006415e8f90858b02ec6cc42bd80320af409884b2857b006436982bd21420f943aa82c50ca10af617981bf07120a8415e82f900c60fe455142bd80320af41f482571d150af61798019057a0b6485742f3803241c41c48f91037e02cc320823901a61b4c6b882c59206210470b42bd80323e440df86411dae25ac03681d303760af479d804b1dce247c85384f90ac90af600c82a985ae3e4214dcaf10eaa3e2a121c389026108963a78c2e841305f409f843300c200c400c80d30da62e0c10489011206201442082a911ba3d447bf8d990bda074c171861d0989082636986510e9204fc102c7251b3107fe30e929a83cf404480e86db1cd106fe04c82d90c220e2402f80190da6018417c81bf0b6242ac857939703cb20e40edc7f519ee19420e9c019053e396ca608e3e837f00641eb90450172396c422914680bf026402f413daa863d42069c60509a1017e069805f07ae00646fb81650542012409e8a9f012104f600c8df700be059492080f58fc2375a02fc01901a60a64369806101ea017c7c790ab063204b63388673091a420a02fc0d301ea00641eb83890172347c37787e7297e018c030803d05421b4c1f2805f1f223e2ca5b8eef025a2c5c7aa86d31a6219bc1508e052af904b625e853709ca3e2202fce171076242406980f51c160f9400c83d7071202e468f86ef0fd21f9ca5f8fa300de0a64369838f08ce1184a99805f223215047e5405f80320a84850805f0a6e3cec27284bd213103d600c83d707120a8403095051266017c16b86cc81a70064369806101a603d41c48fa32a0a51c470b88390fea36e412b8e9281eb059400c8df701ea0ffc975829f201638fa07ac0191bee4d3414f8fc081a70a6403080f500321b4c0698f8f21560c6433895332105034e09686050076237441d883912121fd46dc864d0ba61a6c069412d9f2217fc084812b920e1fd4087cdb901f104267c8911d2a663e1207ac0190da60184084803b1f1e03d47aa410982123d547e88fcf0c0a237461d8318821303d47c79211215503d607a8f910b7603f631480f984ae3d4207ac605272e20ec41c89090fea44646dc80d384ae3ef2030c0611dc6034c75680f51c2e20e43fa80f91c8a016c369861101fa36e409640fd80b61b4c75680f51c2e20e43fa85711d9e00643208ed701f239140308ee307ae0f9468f8edb09c21c9207cc0611dc601bc02d801901fa3b6c14c80f880c30b64756405b83a604ac030805b021201bc041813d01ea0e242338461082210cc087856315b22a5c3da810715da204c2ca858f118e0084575920315e5043e041810901ea3ab430883890aaa0184047825d15c23b7c1f286491db6091c0878e0a827b020c770813d0d2a0184579413d80c22b8a095c109000a3b7c07a83890aaa37b433d86ad04ae10cc37c8eb507663b6a084c05b021203e6756806101ea0e2413393691c8a18442aa8247106e2134688800903da10cc07c8e9f119a3b848a182c11d7a4e4c18990492a663ada084c005025603d47228edb07ce016c756861100c20e2420780fd0a923ad45a5880c80b703d41c485551d5a018402d8edb037e3b3c1ec813d1d3e13248378883100e042441a8e44827b3ab409e81bf03b604ae002812a83b709dc02d81bf1d9e095c76d8eb501ea0f64756921326c2212426d84dd11023b648379257098e3b8a0dfc05b1db603d47568611071215540848e4505ae3a7c0df84c7098212bc7718edd1db238d487880051dbe103c5b78e5b1d6906fe07a8edb1d5a39141f382d71d3e01842d682d905823ad47718ebd049e432a084cead05ae3a7c0238108825b095c75a41099d5a0b5c74f82c126ce3af207ec0f507ce3ab41c48cc903da16bc26384c9228624cc76c8ee31c6a3a7a02dc05b0e92) (ReplayFast.packedGroup 6 0xa640068025037e04c4006802500c206fc00c80d3272e20e43fa816500be1b4c05384330082393c36d8f2d05c6524479a4041804a018415e80a7088e10cc369801901a600340df9397107624245be88390fea20dc42681650076017c056854700824c2c6e1835f0ef2019c7408e8706ca3a0c1bf812529ea039c1cf83d71b72193432886230c4a1f3c2004067801a029c36986db01a20fac1eb802500c20af40538447086600340df80190c82034c9cb88390fea059402f86d301ca0b8ca6e80670bca1d1424740e58866537452640d1801a00940df81650c820822020c433001a00940df81650c82010402f86d31cbe1b6c7e382e31f960fac10440ad804a018415e8447001a06fc00c864101a601049cb88390fea059402f86d30ba619cc3268e5f1f9a0f5c36d842c814f00340128061037e00640698041272e20e43fa883b1212059402f82bd0da60c642f991190d3a03942e987491cbe193436d83eb1f8e3f2c17184491f9a1e443928fd2804b01e40128165001a385c150864101a2029c36982bd107624246c48041015a11040f281650c823e6459783e90e620b7473440ad9c2e20ec48481ed0efa102a053c0d1004a0594020800d057a0a843698e171076242405687b301d605a42198e0b0efa029c2678fcc81d702b43f387cd016601bc01281650da6003470b88390fea0af441d89091b120a8407a80eb174a2eac5548b57020903ae00682bd0032034c15086d301d503d65ce8ab5180630240708b57252d02b6320806f004a0594369800d1c2e20e43fa829f0032034c15086ef228e1acc07a8b9d17aa2ad42808db907ae347c05640f58c82006437786b3004a0594369800d1c2e20e43fa8571057a20ec4848d8900de02cc06982a108de22a440e8107155203aea018e210efa36e421983d71b35034601281650082003415e864105421b4c70b883b1212034407581ed0efa0f5c205849b1e0503ae0b28019054210cc220852b296a3cda068c02502ca1b4c15e800d1c2e20ec4848d8910721fd441f8881008601e402080190c82034c6fb8ed70542029c21980d91b4a38c491092ad1e2e3c0c7978673014a2d9ca94854722564aa47278f330f1e1e343d987e70fc21fa46dc8ccb0b5e0cf43128f3501d6534c5e440a782ca003470b883b12120af400c864101a60a8436981ed01ca1df4205845116cd009615080190c823b5c02686f100f24c9c07a861d001a1b4c053829f01a21f9ca4c9273246a1bbc41083f127c607f4360886d004a0d140f340f592d6157c9058f6e81a3029c1c48079264e0a84378804d001a0af400c80d30da604c401982471076242406840e5a23a1df47e440d1a1ba1594219911d2101029e03c8641003237dc07a872480f34c8c0a88d9880d3456c0b2406587120b12020c641008200649808db5239a52fc032806924d24e3416f406981ca097a032c6410082006405193011bee36d48e694bf0bc254cc00682a112d6029c081889701a20a3c032806900f20032068c06d01a24ce2081c00d00320a8422e94ad00f1029e6da85e11c0e012c03ccd992536290a020c00d057a006432080d30da6018402f81bf02ca4e5c41d883912121fd45be80410c9a04c42e9869b2a663cbc1048e80808354cc0204073826a39b2020c00d037e0f5c05d86d30032190406982bd00c24e5c41d890916fa059402f8ed71e5e3a0403986db20ce010416e901480e70e6483f4041840e006415086d305c610cc23183190cde2884039400d8032190476b82a100820a6402f8e5700f2043c0b2810907ae2fcc1f58f8b05c604ac231800d040e1994039d319032e029c2768561013607342e08598801b0af4320812b1f0a19c40208061012e0df402f8e5702120fac7c5801917e6043c0b282e3086601e40068eef066e00c414c80d30da63d5488e8b6d065a08f44828073020606b40a2884d21d653d45cf917b083a106c090812303f2219c899412b8c82010402f810917e6043c0b28e5707d63e2c171843300f20034777806100620a6415e801901a61b4c224953314821afc7aa41098c8201e4087800d1dde0594020805f1cae082414c82bd0032034c369812b0c9a16ec47e8f5512120422095c641021e010402f8e570da60184018801901a601e40068eef02fa2e0c7a881650532189c7bf81d300da0fc4532829a821f01e419b86410082017c72b829900c20af400c80d30da60e24a8283e911d21cfc2ed887910f63d447aa90eb0fea35c43268651145a0a7c7bf85d30e921d542308f8503a601b47c58097083606ec234885c80f30104030805f1cae00c415e80190da6043ca828078821f19047b2804100c2043c77781b10032017c72b8031057a034c369816502562fcc1f58f8b05c610cc35f832d1eaa46247c2412b82ca19047b2804100c2043c77781b10032017c72b8031057a034c369820902fa1afc1968b831eaa3e145168f50821f0064020810f048644d2087c1310082018402f8e5700620af4369807987d2352c2e98b3680830af400c80d30da608e40208eef00f203947aa813105e604ac88c407980823bbc00c82a100f210540069209014a0e2448f845c80f301047778079021e10cc17991bf02c9043e11c80411dde01e472b82bd0032034c369810f0d3604c42e98a86821f1b4c0ed890680f319047b282bd003237dc7c9900b0f26))))) (q (q (q (ReplayFast.packedGroup 6 0x16c0478adf0552000c02f80d519a20f6c19b85630b2a47d4576405f8542016c23280030042202c06091ff15da21aca1b914b0b9900ce150805900b600cc001825f04920a74121846501fe10444168e2115be2b94a6c915f286e008410a8aed00be03046c586308183202c0d991f480bf1adc79d8935036a39aa02cc29715b20164226841680b3046402680b30006097c124829d283a119435b805f10e621ac438882b2296245c8ed827d03e207d456f8ae528261d5c83580590f661eec0368021018206f42b185c90abe2bb42b58aea80bf119435b829d0006507412f82430196452c488805e8197119435b824923b609f40f8846500062b7c57291fd0eae41ac19b823f00da030401080cb0a3d03060d58d3480bf0a742328adf282601640108d3523fd016606783da8067000c12f8249052e090c23282610d9628b406886b704f2216c43488a7006601340888119014636d42f48a810406017c2f64033800600cc150805b017a0164047c0ff1dde3cec5298f2e80b30aa4150805b05ae3e3c7c2919701a62b8c2318563012e03fc4ae9103011e030490d8059101102f600180bc81a30a5c56c40bb800608c2056c9bd2541023e060843f0ce2493a03cc00500f1022e0018233023a03bc8af9415283a1024207937d0bbe17a431e9200803f0a841eb808b011e02b4119952f25c602ec08880d100064bc40b8806b1e1a007a068c08b07ae023c971800301a102ee15083d7000608cc1da873722be04741659545228102b61eb808b011e000c00292e30a7e2d04562408f811e022c1eb82a10e7a2a7c00192e31112067c9788165244a0e2c3d3408f811e000c1eb808b015a044439e8a9f278e096417d95c125c64bc40028ae3004202ec389891f17ea129c0a483c91ad502ee00183d701161cf454f92e30a722222056c119011f022c00194151e25022e00183d70152487c045873d02ba4f1c04792071f42055c00192bb01270b5c954408f8006097a045c7250006021e82282d92575000e047825d00de0a84049808b010e00ec089811b000602b49b1876d06a602a490785e7221637fc0758470815b000c047808b28d2000c30c806f0076045c05d825d054202a49a88003011e0a849e481628007023c05d811700060194037803b04ba040c0548ed301263fb423382972a66046c0898433053a02b415080ff1bb65104abc84e10a721a0c4fa85530f12166427689d88207023c97d800280cb4bec2304003811e045c14b80bb000654cc0328460800709740478093015a1db412b8d7f0206097404980ad0eda13f414b829d020a26dc9268f9100063e4a081c25d01264d8c081811b022602ec043808b01d6339a082c117017610cc150805b01fe183c0e082d91fa5040e14e86c881d726f46ba8ce0817702ec047825d00de00ec93780a8817703ac05d932281d7045c150825d0126023c35680eb053a02b407f829704ae016c08181051da654cc0878ae317f62ecc2908377288205d4056808f0a71043e0b289332a9a111408483e52141041608b82a104ba024c04786ad01d6095c14e8d83228235845d940bb85421ab408b80bb011e097404980eb015a24cc08981050a7213b470841099e421382082c25d2a9a095c7498629226a24cc04987491e5646ec858915107ca0592075c2e3074e18743b640bb866e023c056829d03c502b6081825d012617dc3f1808f015a02a47f6932d2a2e1da2056c093053a023c9378f7310ed024e037803b053a024c05681650a1a0e2c53840ad811e045c056809304ba01bc15080bb034e1654233920f0bce06640758601221602a205dc06f0076023c08980ad0466024c12e80a900c602ec1e98105008e27b2082c725015a097404980a902ca04142728025053a29c2082d16104d629c205dc0ad0176207c0498117054217a40f0920f084647140a08dc51b3102ee12e8093015202b4219808f022e044c11982a11bfe17a49078dc508ce1184315858f2ad2342404d93b5077902b6049808f04ba01bc15080ff0226045c0568187010e0a5ca8580eb168214fc77480a92a660f4ca20920f1e5502b60c3808f01260974037921f017200ea049c1130176023c2a0833f030e02ec14e80ad022e023c12e82a101fe119402d811b04ae45bc6b08b41213e3e2c8508649171a279c4c580930e5502ee14e825718a602ec047853c81770a740d388768077040c01d40ad811e02b201dc0eb07120a8401d8173014e02ec02d8e4f25fe3a1c66880f58366008201dc0eb053a0a5c01d8417195602f672b82d71c9d00ee075834f1cae0a8402d8e8b01fe00ec8dc8837107e213440780c11d0254cc72f8673054e40e404a8433062602f48df81ab06aa086a075c16501d6040c07a817308ca0a747e0888721ca13f408281ed1cad0416745833708660baa075c0eb0207023c07ac29d09e903ae72b80e785a239a2072c1651eca0b5c78b8f6b05de04bc072817309e9039635e901f153e16c40308f831a51034629e835a815b0a7471f40a782e6365204cc24d24d1019e02581c280bf0ca44ff404189922042012d56b0976134c799400d81320a6400c800d21560094020812d001a3e3c00c90ab0da60c6416882d700c240740a88f388083006400690ab16c6006400690ab0542111c2208edf0de20592012c00d214a3e3c14f82d105ae40749c78f38801b) (ReplayFast.packedGroup 6 0x35543fd803b0d1a0dc41b982951986094c17682ef0426283406f80a70c3639c40418bf928be2e6201dc03b04ba070c0e6876d09fd07360ca803b03860d640c6810f003209745ba8b492aae07320e1c01916ea34dc0ca810f007609743b683910df63f0201dc1c3007606346cc41cd857217b201dc1c300322dd46cc81c304ae04f401d8eaa8387150400c86190f2d070653b92c0837f097c00c8124837b295414a936e835b00641b74183830606b46f641bb927607d494b41b780321aa49e48d86836b1cb47c7406780ce0b5c1698f6880cf223c77a403f8e86162401f40018002019a0d9c96b051506c64b58282835b25ac1a441a780023c220d2c001296d067e0008216833325ac27d4197800208720c6c001079d061e4b58638830700041c141738002117a0b8c0010c3d05a64b585a282c70004373415d92d61bb20adc0010b71055600086f4828b000424d41418002153a09ec00104b504d60008f3e825b25ac28c412b92d60692092c00123ed048e0008474823b00043ec411b80021a7a08cc0010a45045e0008aa08227000442b40d78002035a088c96b14c1043e0008ed0820b25ac4b14103800238f207fc0011c4d03d60008c6281e300047b740ef92d61d02076c0011c0d03ae0008a0e81cb25ac4a540d9800238c206ac0011c09034e4b581ea81a325ac48540cf80020362066c0010545032e00082368123000404840c780022ada062c001158503060008abc817f000454b40bd80022aba05dc001158102a60008aac814f25ac2fd408f80022aa2045c00115a101fe0008ab080f3000455d406d80022ae2034c0011535017e0008aca80b7000455940538aa21c1c73a404b869a43140cd402b8056261201dcd6106ee14fa001d2ef039e000c80e804b07ae2cac1f2825b058255cc01d404b80b6011c0e782c100a6010c9368fdd00963eaa029c6190032181435e8fb11fae367c865939311f20b9c86c8f9500a606949cc405b839e40348128fb50086012e25788108077432c7eb403387ba3fac7f283e31cc100b60068082805700142fb401f800a097a005cb0715ce0bfc61f400990420592000c003003e0a7401983ed00020594186802d02fa00245d68eef1b32223c30880050152097c1ac87250c7a53642104009800200b40c2830d0006007c14b829d00660fb407f803b1f16012c108825f25763e3c034807f04a63dfc004815729b210843924009807603fc019804b04220004186802d0006007c1f68f8f00fe3dfc95d81851f160a8402d816507224c8c7c99287237646547c48f8d1aae0b3c3798009001621e401580bf115615dc24c404b800200b40c2803b1f16000c00f9205282a0e6c150805b0066059407f800504b24c8c7c98f512376183402b8f8d08862f1456390ed29b2055a01dc003003e0a5c150805b0066059407f861105b200ec0028391264646ec12290a90026110c0e08ce91fa500ee16c82a1003e016c0198165000600ec822932323764a94854403b8006097c1688001005a0614184801f052e0a74019803b0096017c8dd806900da05cc0458933078d01b614e8bd080d3000c96e91a480bf00cc00f8003052e0b4412f803b05820a747ed80e52195012e01980688077000ca118e37018100b6001801f052e00cc72b803b05ae0b641688e4f1d1a39a40028e370182097a00fc003005a007c72b82d71e02393a00fc02d0cf20a74000891f01760ba40168001003e114414e82f4803f00040be802d123e3bbc14e801f019e0d64447401f800205f4016891f0cf202ec0198b451dde0a74019816500be007c0f6402d800600b403c825e805b04640888297053a00040198165000603fc12082590422023c01d817d006e01b42048e3f0e92029c054804b137a00b40298a2b178a10cc4ac40a981fe3ce403f8f2c814f0464019829704b2023c14e800300da102471f8713000200ec0c2818305420314063829080db090408c8111052e4ce4036804b137a08040aa406d80da05cc0008033052e0964047803b02fa05940018f9d1dde02ec22081ec80db01b414b933900660964047824102320a7400080031c7e481c38984930a52047c7ce408f823204441eb80a90182203406380cd014d017e00082af08c900060198165054203fc02f8211017a00ec000808f006e20042198d8b10721ab41238f90817b000c02f825f053a507414b803304220a8407f83d701524aec060863d00da0f4c72d880d086602f47d0805b1a6a0704a11936b08150306054801f267102f608c811102ca10cc06380cd011e0f5c054863d101a4ac409b8a80811f03fc641803a80bf19042328297053a023c69a805e811f000c03c9205053a09640028033054208aca6c811d01da3664991839106a20774190858708fe2454571405f80422b646568ade806700cc02cc005009b090c6cc40338486000c0198bad009a0b8c02f800301fe393c79c8eef22523cb2026c24300060a5c12f8033175a016407f843300be393c79c8eef22523cb499c83f1101a487c078808f009a046406380a79aea4ac2047c2a101fe016c3188a2d011d017e0be80bc80b3000c15080ff02e61b2c053889b25fe016c2198e8f1f3a03d43184033852e2b6402c800304be092414e82430066017c34684650d6e000c56f87dd2826517c48d80df03e2239c644939b15da06dc8b5405f8542)) (q (ReplayFast.packedGroup 6 0x1340b2813f2876190405c8f7f0c4e02647c882110c9e0c5448093430b1a22041cb919f2a42378204cc0990629018e09f804d02ca50ec32084c9222a421443f887b118a1fd4072806325f23dfa072c52d0031018e0c0806303423e3402681650992190488a821101ca4d0c07e40e5a8920e1407241a1809a05942648641222a13f40d08f91088203f20d0c07329f9064e0c9892c833f018ca7e4195a6862a0c2c640fd81fa1d4a0c9cd2903b24c8a026c243110a01320c6c2770199030e0618e768317099c670418783da0592006c00d033d060e00688d682e700340b94163801a058a09ac00d026905fe0068a1c82f7003468e4125801a0492091c00d024505c600688f682df003450b415f801a2c320adc00d25ad055600693e882a700343684139801a2d3209bc00d168504ce0068b1a821b00345a94083801a020c5fd8b9b00b6271c0078ae2804b05949a0802481a710dc8434095911a418ca9087290cee26a4069819902de414c1b340878502372203bc005263a10c2019c2c1006501c60868bc6801f1adc0708363044e4c540e091ab1a56021c46f88eb00e201dc8a5916d124619cc04a800f032604cc4c1400f8852106491c800f109104ce07081328187015c0614133831e062c0fb40c38ce6025401880810fe61ffc401884d11da030c1559048819b00340664129825210cc0678060825b05ec49f40e3853e038a02fccb100bd047e0a6837a802b00540c340fb80c60692079c8ad0031014e1eb805281df00648e340b19312338204bc12f1401022e0778f5880e702c400cc01901164f24a258073002e006444f408b8c3201ca043c4952b5901ce6cc803b002e01cc00c86ad03060fc41fc83bf07ee021c8e8825f012e1edc22780190076005c039818307f20fdc043825f07e2474404b8b751c6626a499b8a7f25e6022a04bcce30249021e00b803b003201cc9fd81828077005c00c836f010a025c01d850f1b3100ee00c8017064600ec12f80730032005c1918097241e03cc07d80870c3606da043c019012e005c1918073241e03cc9539207079a00ec27e808728a63ca2079c03b26c600640668ce3079a211c12f40cb86e6171204bc019002e0c8c04b8d9907224c8c0a1818d010d025e00c920f00e6005c04b80cb019a4a9c07d910b1b321d9c99140cb810a25c42a08016812f025c14a8b84812f025c00c80cd2592323c08f90a8812f00640418bf9010a10cc00b832300e611a422a845b089e05940308bef191e00f43468e29215a421c323874b012e0e5443c90eb083619d421c40a786e207440654073814e01cc5a58d990bc638cc097861324d601cc0ca8b4b1b3204bc00c825f024a0bbc12783730bde1712053c073032a2d2c00c86a9279202145ba867f0ff604b41b983711b32373471980f3014e084c14a8170825b01cc0ca8b4b00321aa433f808506b23664079c14303b235ca045c0191eae1e140718dc880e728541c8402384ba0d6a00ec255070227c200bca15002e0e4200dd5570e49005e00c801700362dd415c401b80322dd400b82b7003a022c1428d75052a04dc0978019003608bc1ac93990c320b7a00dc017056e007404582851aea0a54143825900464cdc0978133010a03cc087912d019601cc90384f71b1e1ec43dc91750342072400d407380e605fa00ec0170116007400c812c81e7007400c80f3025b483c12a40f384ae096414a8285039a198c89682b3025a03cc6c78b0e81e746bc20640ab8d0a055204cc4330109022e045801528d2005c896812f0116043c12f800501e5022e04581b121dd022e820812f1b31005e04580170156026400a8023025e093410240f3975a3572055c01904b20bbc12b95570cc641045c08373090102660458019002e026430c866312aa120404686fb02a6366204cc099002e006415d80a706ee41046e5827509fd029e00c8dcb241e080c178923f06e62e0204cc01916e9005e04580a70032033409286190e02007c00b808d0ff202646f640a7803204946b080cd010a43bc240835916ea06f40f480a70c360e749e480f2814f029c0ee90e914e1029e0af8a708117021404580a7192e4104a2a9161014e325c055813922c2029c64b815b19423534672910724620ac4254415b894e12dc5384139a2c2029c64b85c3280e02ae2c7845502ae2b341ae8a70814f08641ab408b814e02ac045826d264502ae00d80a780761864002929b2aae06fa045c08b014e0014380955722e9029e01d808b010a114c22d845912aa02ac12f8e7104a204e49d392b719ca1c2c13a87a5014e11b416a4139996612aa055c08b12aa0d5a045c03b010a114c22d8459016600640668125265e47ec12f801f16ba1774320835b05c2020c0458c870352323200dc01900361db430982590d5206cc055837712aa082c0ad40ab80322dd409c401b807600640e186810156074c340801904e2006c0118a5e8157070c05581db03c24dac99141e1852a295499141db8d0246cc01d81db045a53cc2e5821283b71a0401d8019019a074e4b6827e838700ec00c81d3038604946aa825e8387074c0e18019241e2dd43fb81db04ea4e420edc01916ea00ec11680850a36286422a8ce5065e39c45f241d3807600645878295241e2dd43fb8cc104bd073600c8b75056d070e00c8b752646029e01d80191aaa097c1ac82490032) (ReplayFast.packedGroup 6 0x132056c1d1015902963ad8fed1181028e0008a1881431f6c9254099801a1c92048c5df0bd218cc0cc8dc480cf0004675405d83aa28f2026c07715c5012e6cc804582a234a4a8a8d5f025e1c947ab400180020d3407f80f100961f94860804d02d20114033833500ba4fe451d4067885e348c05840458fca080c095831f052a53fc02289cd003e3382026c001069a03fc860804b0fca03c404c804d04060c9c18f829529fe27340c5825e809b000404c834d009603fc8608067001a0244050866b04b235fc000834d01fe012c860806701320244050818b009a44b421880e281431f946718a7f26c6292c19a409980120502048c001009a0d3407f90c1009602443dd878706421f9400680e3141216640e392d5231e0b0478740918002099c1b88295003e0924387834d009603fc8608067009a13f4006801901e2033c19a84e11b6203ac10980df08fa11ec071840908ba02e4ad386210ac600b45cc848901b639da033c7a3085e028c058801f051a1382025c001040a0d3407f87708003019c14a819d03361ebc1998db50f6254540258a9f24d2000416f404b80ce06740cd87af06660a546da85f1009638cc0338295033a066c3d783331b6a545493482de80cf34a414a881901fe0b7c00280910fca0dd40fd851d27f2555c03393c50a061382033d34f0b32019a048c72505bd019e0e38066810b1c9427f4077805a02fc094806980d202fc5768af300ee2bc40068adf0b9e2b9c1a388b080ef10cc0348aed010a2bcc34a807710322bcc56f8347203d01de579871726ea0cdc57986950fa20a541a68ad915ba1e644c6406980d202fc1138af312ae1ea4457829515e60d1c56f4069817e089c56c86b712ae2bca012c71b0e9201a40128077094e0b0c4694077804a01a428a85b30e9214ec09f8725097d009603b8021004a02645669113017e024447188b709121d243928069027e14542d9871b014a12842b1859301421352052c7490e3614540348725004a02fc04888e301322b3445b8489019213542bd80a4819316cc09f84cd0142164c85440a180322b8c85490af0a9a034a04cc301221e2b6a012c7490e4a01a409f85b3004a0c0456d40918a2a089c96086a70219009684791070a8200241f883f7004901a628a871b01220264089885111c6237c45b88a109ae0c0424480a101920c2c03440c98b661d241858b0302661d1c0ba908f220e0eb42a085d9281a2c52052c30b163d02863a485150b6614ec38d87252145026604c80be813f441c3a38175211e1504707940d034d02661808adb01221c6c28a822710a2238c45b84d709121d243928f3d1352055c2d990a92146150429d874702ea423c707940d052a069a048c57b15e501de38d87490356053c0ab896680cb460400295ba80c733fc08a405d92aa0014aab40418442356c114400da59200ac14a91612a3213f400680410b1e165402e84550892115c0298063004201941338d9880cb019412f920717e601dc671861d05820b5c9b28f0707c2392a03bd207196e05ac093406580ca366202ed2c9008216542c7800d2a320a54015805d00c72fc40108be7173201fc5f48ae102ce0d8c070821f0322101c6e9405daa3200ac02e80050172545c1c6405d80a63662020c819046a4584020800d005601dc253818a80834584a8c829500a6010444e8973074a0e8c671823a80a708d440c4041aa324584964802b0082017405c816f00a5017606a8fed0c6a4cb49aa8e1d02ed014e964881901b20214a8c80b900a6040c75882d71d49014ea8c804101aa043c3f582572592206406c808522c20034015819b0b221294218875b26ee364cae0914103e5010604292c92a3200ac12f920700a605bc259403d850e054a019c0331ca900de571817317fe0a541878bd2805f00246cb83030eda00bc777882f1f2500be5268009801200bc21983ff07ae061a004c02f08660fe41ff840307ae00dc0b280091efe15541088627062a06d402080f8806f100c7c7402f810a0ffc0b2802f00c200f41fc840307ae0e4c12b803715c60e5443d87f500ba16c47c78f7f1ea2010439692f880bb42ac838830d25f100de12b83ff02ca018401e840307ae111401b8cf7193900deaa6913507423a4a017c3ff02ca02141eb80cf2976002401781df0a5607b2017c02f008a03b488d809f04ae033414987bb07fe002405094bb02ca02141eb833303da0ce483e402f805e0ffc04294bb0a562d3c06c8b4505a641f2017c3ff02ca0de427e802f052a020a017c81901b24b22004c009006e0fe47bf819304ce3e3c026821102ca0f5c01782571ea2010421980851f2203947778cf7013101061338f8f0c4e0c541ca887921b20c04a0740379f1600dc12e8eef1f1e1d540314037801201cc7c883d7032600dc8df825d02ca101407280fa806f064c002843300120f5c098838901f61012004c14504ae3d440c980051f1e0024777943b00823e2c0cf80990e923bbc12b8f5100120e240c980051f1e01147bf80370122043c02e80a5099e467c2a08f8d0dfe170413240a581d20c1c59140098012064a01bc0b904ce29ca017c0371cae02240c9943b005e0e24002840502a203f40528d091f0a247c0648f8d035a10d43ca8c0081fb29ac7b540fb828a03ec7c583fb1f1e1d5407e84c1095e3e346d98f8881cb0e240ca40998326))) (q (q (ReplayFast.packedGroup 6 0x2de48578fb7201e056c0034003808200e444782d104ba095c0e782c105b2002403983d706d2018c001926d00c1018e0e7800900e60f5c76290af0b62403a030c0810b623ae2023c25d00121db48318089008e0afc53587012a2a1fe406640398082002401c8389015e00e4020806300720164020802f0c3a00246388041001200e402c90630e92095c024806f05ae0b441eb807721623bfc1d08f388073018401c926d0e4a03da030cd970e4a00e6020866b001200e49778151008e418c032874904ae46ec0448111010e1f94aab8295012e009401382ff05820b4402083d7005a01845dd8bc30d6e15cc0f640878112011c066835906a209a482d8a6b010e276a01cc0410cd600243b6906300de0b5c16082d107ae095c046803900ee000432d95572622035c8ad8f0480ef02cc0668359236e2254963824d022e03d40af8107219e21c48fe80d280730104004866b0e920b5c03983d70071018e02c802f03fe17b2030cfeb1d76261c7d6403980723dec12388390fea01840f680771d41018674d8f27130e3bf2020c041028a223c0a0804180c6023c02087251b2d0106447825d021e365c03087e5001a027caab876f27f21cec60b80a505ae0104791409f80c2003412b8d97021e14e46b093f90bd9018612e82571b2e00e401d8f7b048e20dc86c884d021e03341a8806126de17b2030c31304ee47ec2f6806127f2098c173921f1f52503c7e3408fa5f6365a040c2d105823f5a03bcea31bc63a5a02bc8952235015614a802680a70a540124031819a009e01383d7004a02fc03b802d00622bb4579895d12c22bc402b86b712fa023c3da4031804a009c32d8053066e1d2401680bf07ae2ba45768af312ba2584034803100420d3456e877900aa015e2bd8ae680ab1f6c35b897d12f247049ab869311be239c8a580db021500c63ed80e106c6160c4d5803112f2015494b40538fca00b401280bf01c2009c1eb836306ea137c10a802115da2bcc4ae89610fb6160c0c4916b006225e494b805300ab237c0c780b7016a01543cd40318d6e03844be89790f6a4704347803111be452c73b827b00ae40e47b08080811f038435b91c11a5a25e446f85ff0c86452c43280c322d9009e03b802515c61fac00691610d7248342978ae706c600b45798aeb15e2008457487d70e5d009656c8025014e0332012c0cd17562b6405e8025069a0c4c19b8ba5032e023c5cf83d70fa615ec0a6836d0a2e1c7408f8c4311c6238494184d905fe218406e8775004e4dcc0104027a02616c443c82e510be0ab2012cba51756009401380cd0e7a1f94a8a809d0ede00ac56c859d0041023e03a8b98804f037c04f813f019a2e945d580252a2a0084013865b173e03245d092651745009e3e98b9915b2009c047409f974a2eac0668b9f004a5454010802d011e1f4c56c8b9306c2145c0a480e91e2e06bc04f40e98afa05240dd40df819a02f656c8bab172a029c5d28341173d029e006830d1751027e96088e101ba15f40dc81cb020204b2012cba9061a00945cf409ba35200ac16f4069844e088c05f402380460f5c002866104ba53346cb8c7e80bf19ac0028d4f2b76096412e864125c60ddcae0821913de01a410587cd00be026c9558f4926de46a202fc05f0a42297418480270179017e18487c300be396416c8e908137026c09c81370266027c086409b817e026c5a88b1915fa0d1c014409b817e026c5808af715f6027e1a385072835026e08b92d91a5624743e1820d10ea0d1c8fe406b8cd6001427a895517620bfc57040698cd6096412e92e306ee01ac9d3405395ba0d0c57940379616034a015c02b006e03340728009013613f418280e9009b26dc0698347283500de0ab80370e4a01341a69322809b00dc029853b003201340ab88330e4a00b414a80a7086601a406f8bc102ae26a48879113013d037e85d830d0305029e4d48295006e014c29d801902ae2f0481e910f22264d9c04f83ae809b055c0d1804502ae158c3888295006e006429d85790aca1aec1b98bc1207a443c231841f025e05c201bc157008a33fc4d4802b0a6a54548dd80370e7a0edc14a804f01d900de0ab9515237600ac29a80090136055c3f2819b251233fc0268a7f06361eb46bc85648057026c01b8cff02ae0454015800d0fca066c29c8c6f2726443c026d517114a007a015c03702ae33fc08a809b019a00ac00f875b0ec209fc091824f026a1f2c4fa8729009a14c41178bcf140e0ad472e404d806e00ac3ad8cff022a007c09a87610f961dcc066824f0e1e058404d84fd022e13d4182800b136e4aec2bd82d1250500ae066803702ae33fc08a81610136029c078802b250a13d4182800b136e1c7403a8e7f009a13b406f40f1a6c6055c67f85390fc61c345e79228814f033467f8115013611ca01bcfc10a821c9401d80452592055c2ca944f006e20cca83409b8136029c02980cc814f0a547e080052646026c0ab822f0eca18ba04dc00521ea097427e80f1019a03e47e09323066e029c794835906a207140ae82890d9e026c56340f98cd63f02078c005264643d402291bb052a03b600c84fd08ce24cc041c9cb0105037e5118e0f01bd03ae1608ffa81d3049412f40e5852a14d47e040df8032119a06dc3610e6a0ff202ac101083205e4090805481a74f4c56f40c9a69e54cca7140b1a8aa) (ReplayFast.packedGroup 6 0xc012875b0e1e13f402980e106e60cdc01687d1001601bc06a81c115da2f1c0148d3d102e20541a6886101ba00842828147183a0a94017402995da00a417f8bbc801703840168071001500a612b810f26ee5702012c003005613f4029837318de190412e8037001e01ec3164023800600b400680c5185e2bcc0a58bf0800b000c002866b0fca305c3b5401b81c2006c0e0401f805a2fac576814b184d006e03781ee802f087c03d802d0d6e005c06093f70175005e01686b701c207044a98c26802305f4011400f803600b2005c0110059000e00180f91f82000c00584f500be0102005c005001d000e7e0800b0eda418c0018041031a0494ae08377003e1c0401a808d01a1000e00590630eda063427a8041024a57041bb8025003e4dbc09e816d01aa000a005cfc109fa00ec00b800b0012026c00f81250081005e00b85f70052545ca90838d007e0106069830905f900fe092808b0c3a02e427a40298fc600ac27e809b19c24d8c386835914961c1469d822f021e048c786401789fa0c1402681251afd003e0158d98800f255c00740038eda0b2400393f905a60934014801700920f94001403b81e600ea012c24b0049009e13b8026806309dc018403981ca009200ec277003900de13b8162806b1fe4012403384ee2732001c0031dd900be00182e48053000c779402380063bba00cc0031c91005e0018ef6802b000c7b3400b866e005c0378009019a095c04680190eda0194831835906a2021c03b8269049a008c00589b70bda1c047ff80d30a4a2c2a005d455016200540054023802e095c0468019019a00241a8906304d209343b68359023a187442c88c906ce004a00cc017011a095c587801903d2056200cc0170e4a00ba00bc337019a097c13f824f002e13f40728036802f000c1a8812306b20cdc58781690eda01443ae90cb225a075c1178a111ab22bb456f8af30ad22baa00ac003029a0c245e98ef91d2a1114776401380063e2a003cf650007001c00980430026008c0158017052a001c00183710082001400f80990122007402380ea8027005c14a80070006190412f801310320b2401a8019005600a40228047254225a499c80148027000c320825f002e0a541b8803f006600e4009804101220074aab840f1871011eaab8f46807f0dc400380390026010430e809125420074a9087088027013c01f83eb030a004a01cc0070056290a00bc007002e00e4021cf57000a011a01cc017004600ac0038003019a01040028057003d008e0038ce1000a337a00bc043000e000c320860500720b240158017008a00d46e88023005220dc13b827f109a0b441608b691fc24c147e140358006039a014c045058200d4001864104be374441b87f1107e201430288390fea144441e88630066009400382d10eaa0614a488fe11fb2348436b802926720b9c18840398006190412f8007007200ac0668057824a09fc5878051a3023722019c00700060f5c4068032809f0b04003800305ae392a023c2d12039010e0218007059200ac0228f570c3a013c02c80950e49011600382d105823f7a021c00300b200e409180ad06b101060038390807f001c51f4039800e290a011c0070006399c1f483eb058e3fa2003c0230e0254ac0034023800e050c6cc40078046001c002800304b2026c01c80431c2e20fc168803e8047008c14a80070006097c127888f0056432c3b68b0e8047008c0038003019a137ca8a822d0f5e223c0158041003e4e4c865926905da4a644ec40419032026c01c826f0cd2376201fc881100a39a466d83e7266a3eda011c157004500e616882d9201d008e003888e803701fc0f78bea8027009c5704011817e07bc5764007800e004400d825902a24d9c009803900460dcc14a803f2512083c0ab403f800e4d9c00985870056005c0978d6102ae46ec1a683170b8e25ec28484671bde3b940414039863a326c139402380223f0200dc0070056000c20780110e4a001c008802b1872000c16c85aa8023001c015812f003600143358d4f007244b4525837300220d640ee82e117c90046003812f0056006c0028d4f0072292c1b99289063a44b432c866b002202ac5284011800e006c0159367002219ac9788022807300144aa805f00d5006e003802b0006097c3b690cb2aae0492003c0391b32000c002800704be010414a801b00cd001e003837306e2000c0288d99000a00e438087fb003e0a54661955705da0bbc94d8213008a04ec207803e808b032c0828154807f000c2b68e6f1871001e6cc8003007200142078d99169600e419b872500060014738803f15c2000c76a92a5000d00fe001803f000a3dec123883f110239c40228c97234901160018045000e41bc0f6814d0d99011658891f5164d00e66cc82670e020594022803903da010421983710002036408c80ce808b01141eb81651b322d2c001801f03da1c9429985350866099c204914112664b8423b8108808b36640b28b4b007207b4664802d17e21a542c282d719263a947a5953b0d110106001801f06b2048c092805c8073366413380030125001e0038e7303023932003c185229d000e0208039111e0b440e782d9001201cc12b825d1ef640740018045019a09dc0038725008200e44478003008a033412e825705a2073c00483d720c6011c02b915b0101001e03983d721de)) (q (ReplayFast.packedGroup 4 0x312004c0030cd6555c08d4001800a03140018005000202ec0298007061a009a000c005018a000c3f2802b09fa00b402986b7000a03043ed8007004e0024335865b044601b407189570e3a0b340a68341023e016c961875b2a2e5484054848b07120004051807904be03bc01e912e800f0014060807f00ea02fa002c003000a003c00340058006001c0298027000a19ac008955705fe2f0a008c00300a6001401684fd003630a2003c00300a60384002802d18522fc40508af2800b000c0028007001f014c0098026800f000c00380058006001404e87e50022284ca8a802100a6009c070859d0056441403295570066003c12f40118006001404e951500420d2c3f28011002a305c3b740118006014c0029515004200b427e802b003616745764005800600440298027000a004e7a3800300a600b400d807c8023000c0028007805a3764029801f000e34ac00b817a800f00b435b80068017015400140058006001433583731426002c03295570e72000c1b88053004e0384007825f003a2eb2007c02d00de0bfc5de8bb90a160702005c003000a038c004802b00a6009c0a68011003100160018373005a1f4401280050ede305c00940058006014c12e80050016003a012c003005a014c35b84fd004a001e5f589bf13862b840348006804b) (q (ReplayFast.packedGroup 2 0xb400280390d6e1c9441980850016012c79e920d075605340bf40058006014c000802300060384000800d005a00145788ae10e2e215449482491782358457440058006038401686b70002003461c8bc1178e204c8a5892304922ca2000c003000a014c00080bb061a00c40034001800200140048007800e) (ReplayFast.packedGroup 1 0x600048b08003000200340158005018a02fc063872505990016001802b0002206419b87eb001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30702 : (runProg 6 (evenMask 217) (s30702,get4 s30702 0) p30702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h28 h40 h76 h82 h84 h86 h88 h92 h104 h106 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7688,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4364,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1860,(R (R (R Z5389 u22 22) u86 86) u126 126),Z1860,Z1860⟩,⟨(R u49 Z2543 49),Z6608,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3639,(R (R Z7799 u40 40) u104 104),(R Z165 u20 20)⟩,⟨(R u88 Z1158 88),Z4696,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2025 u104 104),Z5757,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2733 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z4965 u76 76) u126 126),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2244,Z6011,Z2244,Z2244⟩,⟨(R u113 Z2947 113),Z7066,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u28 Z581 28),(R Z4112 u76 76),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2363,(R (R Z6267 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3163 127),(R Z7260 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,(R (R Z7717 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4476,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1900,(R (R Z5410 u22 22) u86 86),Z1900,Z1900⟩,⟨Z2594,(R (R Z6644 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R (R Z7825 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4747 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2125,(R Z5788 u126 126),Z2125,Z2125⟩,⟨(R Z2779 u22 22),Z6896,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1480,(R Z5012 u76 76),Z1480,Z1480⟩,⟨Z2260,Z6072,Z2260,Z2260⟩,⟨(R (R Z3012 u106 106) u126 126),Z7131,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z656 79),Z4168,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1757,(R (R Z5321 u22 22) u86 86),Z1757,Z1757⟩,⟨Z2401,Z6415,Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z7289 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7744,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4572,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1941,Z5602,Z1941,Z1941⟩,⟨Z2647,(R Z6714 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R Z270 u22 22),Z3725,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R (R Z4797 u22 22) u86 86),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2147,(R Z5838 u106 106),Z2147,Z2147⟩,⟨(R u127 Z2837 127),Z6987,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z463,(R Z3946 u106 106),Z463,Z463⟩,⟨(R u26 Z1507 26),(R Z5043 u76 76),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6138,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3057 127),Z7159,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z697,(R (R Z4274 u22 22) u86 86),Z697,Z697⟩,⟨Z1797,(R (R Z5350 u22 22) u86 86),Z1797,Z1797⟩,⟨Z2493,(R (R Z6507 u40 40) u104 104),Z2493,Z2493⟩,⟨(R u127 Z3257 127),Z7394,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z7765,(R u65 Z117 65)⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z5714,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u84 Z2688 84),Z6808,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1307 26),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2212,Z5956,Z2212,Z2212⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7020 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5080 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2347,(R Z6202 u82 82),Z2347,Z2347⟩,⟨Z3109,(R Z7226 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z718,(R (R Z4302 u22 22) u86 86),Z718,Z718⟩,⟨Z1827,(R (R Z5373 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u113 Z2526 113),Z6566,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7586,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7693,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),Z4428,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1867 u104 104),(R (R (R Z5396 u22 22) u86 86) u126 126),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2547 49),Z6628,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3645,Z7807,(R u84 Z177 84)⟩,⟨(R u88 Z1165 88),Z4712,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2083,(R Z5768 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2744 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3813,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u28 (R u26 Z1406 26) 28),(R Z4985 u76 76),(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,⟨Z2248,Z6024,Z2248,Z2248⟩,⟨(R u113 Z2956 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,(R (R Z4126 u22 22) u86 86),Z618,Z618⟩,⟨Z1712,(R Z5174 u106 106),Z1712,Z1712⟩,⟨Z2367,Z6280,Z2367,Z2367⟩,⟨(R Z3175 u126 126),(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7723,(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R Z4488 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,(R (R (R Z5414 u22 22) u86 86) u126 126),Z1918,Z1918⟩,⟨(R u49 Z2598 49),(R (R Z6649 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R (R Z7829 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u26 Z1242 26),(R (R Z4784 u22 22) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2134 u106 106),(R Z5798 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6907 u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z3862,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R Z5019 u76 76),Z1490,Z1490⟩,⟨Z2264,Z6080,Z2264,Z2264⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),Z7135,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4184,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u106 106),(R (R Z5325 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6423 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R (R Z7750 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z917,(R Z4593 u106 106),Z917,Z917⟩,⟨Z1955,(R Z5607 u126 126),Z1955,Z1955⟩,⟨Z2664,(R Z6731 u82 82),Z2664,Z2664⟩⟩,⟨⟨Z282,Z3735,Z282,Z282⟩,⟨(R u26 Z1294 26),Z4850,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2151,(R Z5845 u106 106),Z2151,Z2151⟩,⟨(R u127 Z2847 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z472,(R (R Z3987 u22 22) u86 86),Z472,Z472⟩,⟨Z1516,(R Z5047 u76 76),Z1516,Z1516⟩,⟨Z2318,Z6148,Z2318,Z2318⟩,⟨Z3071,Z7166,Z3071,Z3071⟩⟩,⟨⟨Z705,(R (R Z4278 u22 22) u86 86),Z705,Z705⟩,⟨Z1808,(R (R Z5355 u22 22) u86 86),Z1808,Z1808⟩,⟨(R Z2504 u104 104),Z6536,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z7776 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1063,(R Z4648 u126 126),Z1063,Z1063⟩,⟨Z1977,Z5721,Z1977,Z1977⟩,⟨(R u84 Z2692 84),(R (R Z6832 u40 40) u104 104),(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u15 Z318 15),Z3763,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 Z1343 28),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2219,Z5968,Z2219,Z2219⟩,⟨(R u88 Z2898 88),Z7032,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4076 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5084 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2351,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2351,Z2351⟩,⟨(R Z3119 u92 92),(R Z7244 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z722,(R (R Z4308 u22 22) u86 86),Z722,Z722⟩,⟨Z1834,(R (R Z5377 u22 22) u86 86),Z1834,Z1834⟩,⟨(R u113 Z2530 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),Z7592,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,(R (R Z7698 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4444 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2551 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3654,Z7814,(R Z189 u76 76)⟩,⟨Z1174,(R Z4728 u126 126),Z1174,Z1174⟩,⟨Z2099,(R (R Z5773 u106 106) u126 126),Z2099,Z2099⟩,⟨Z2761,Z6877,Z2761,Z2761⟩⟩,⟨⟨(R u88 Z382 88),Z3826,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5002 u76 76),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2252,(R Z6034 u82 82),Z2252,Z2252⟩,⟨Z2966,Z7104,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z622 15),Z4140,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1730,(R Z5192 u126 126),Z1730,Z1730⟩,⟨Z2378,Z6315,Z2378,Z2378⟩,⟨Z3194,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,Z7727,(R u1 Z36 1)⟩,⟨(R u79 Z792 79),(R Z4510 u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,Z5432,Z1923,Z1923⟩,⟨(R u113 Z2623 113),Z6656,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3703,Z7833,Z244⟩,⟨Z1274,(R (R Z4789 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2139,Z5805,Z2139,Z2139⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6915 u82 82),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z5025 u76 76),Z1496,Z1496⟩,⟨Z2274,Z6096,Z2274,Z2274⟩,⟨(R u63 Z3025 63),Z7150,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z688,(R (R Z4256 u22 22) u86 86),Z688,Z688⟩,⟨Z1782,(R (R Z5342 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6438,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z7343,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3521,Z7754,(R Z87 u82 82)⟩,⟨(R u84 Z951 84),Z4608,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1959,(R Z5634 u106 106),Z1959,Z1959⟩,⟨(R Z2672 u20 20),Z6747,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z291,Z3741,Z291,Z291⟩,⟨(R u28 (R u26 Z1299 26) 28),(R Z4861 u106 106),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨Z2155,Z5858,Z2155,Z2155⟩,⟨Z2855,Z7007,Z2855,Z2855⟩⟩,⟨⟨Z481,Z4012,Z481,Z481⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R Z5053 u76 76) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨Z2328,(R Z6176 u82 82),Z2328,Z2328⟩,⟨(R u28 Z3087 28),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z709,(R (R Z4284 u22 22) u86 86),Z709,Z709⟩,⟨Z1814,(R (R Z5363 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u49 Z2511 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z146,Z3617,(R (R Z7780 u40 40) u104 104),Z146⟩,⟨(R Z1072 u86 86),(R Z4664 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1999 u40 40),(R Z5734 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2706 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3769,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1383,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1383,Z1383⟩,⟨Z2230,Z5991,Z2230,Z2230⟩,⟨Z2912,(R Z7047 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),(R Z4086 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1646 88),(R Z5120 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2355,(R Z6222 u82 82),Z2355,Z2355⟩,⟨(R Z3123 u92 92),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z728 15),Z4324,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1846,(R (R (R Z5381 u22 22) u86 86) u126 126),Z1846,Z1846⟩,⟨(R u113 Z2534 113),Z6587,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7602,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R (R Z7712 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4460,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,(R (R Z5405 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u113 Z2572 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3665,(R (R Z7821 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4738 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2108,Z5779,Z2108,Z2108⟩,⟨(R Z2775 u22 22),Z6886,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u88 Z393 88),Z3830,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1466,(R Z5008 u76 76),Z1466,Z1466⟩,⟨Z2256,Z6052,Z2256,Z2256⟩,⟨Z2979,Z7124,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z645 79),Z4152,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1737,(R (R Z5317 u22 22) u86 86),Z1737,Z1737⟩,⟨(R (R Z2397 u106 106) u126 126),Z6408,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3199,(R Z7282 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z7736,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4554,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,Z5587,Z1931,Z1931⟩,⟨(R u113 Z2634 113),Z6688,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z260,Z3716,Z7847,Z260⟩,⟨(R Z1285 u90 90),(R (R Z4793 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,(R Z5813 u126 126),Z2143,Z2143⟩,⟨(R u63 Z2820 63),Z6960,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1501 26),(R (R Z5037 u76 76) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6120,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z7155 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z693,(R (R Z4268 u22 22) u86 86),Z693,Z693⟩,⟨Z1788,(R (R Z5346 u22 22) u86 86),Z1788,Z1788⟩,⟨Z2477,Z6496,Z2477,Z2477⟩,⟨(R u127 Z3253 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,Z7760,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4624 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1969,Z5648,Z1969,Z1969⟩,⟨(R u84 Z2682 84),(R Z6759 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z297 u86 86),Z3746,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u28 (R u26 Z1303 26) 28),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,⟨Z2162,Z5918,Z2162,Z2162⟩,⟨(R Z2880 u40 40),(R (R Z7016 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4048 u126 126),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R Z5076 u22 22) u86 86),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨Z2342,(R Z6192 u82 82),Z2342,Z2342⟩,⟨Z3099,(R Z7217 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z714,(R (R Z4296 u22 22) u86 86),Z714,Z714⟩,⟨Z1820,(R (R Z5367 u22 22) u86 86),Z1820,Z1820⟩,⟨(R u49 Z2517 49),Z6556,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3270 63),Z7579,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z156,Z3632,Z7793,Z156⟩,⟨(R Z1151 u24 24),Z4680,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2016,(R Z5752 u126 126),Z2016,Z2016⟩,⟨(R u49 Z2719 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3793,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1392 u92 92),(R Z4958 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2240,(R (R Z6002 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u49 Z2932 49),(R Z7051 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z567,(R Z4098 u76 76),Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5152,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2359,Z6244,Z2359,Z2359⟩,⟨(R u63 Z3128 63),(R Z7254 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4344 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1853,(R (R Z5385 u22 22) u86 86),Z1853,Z1853⟩,⟨(R u113 Z2538 113),Z6600,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z7617 u40 40) u104 104),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R (R Z7690 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4368 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1864,(R (R Z5393 u22 22) u86 86),Z1864,Z1864⟩,⟨(R u49 Z2544 49),Z6612,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3641,(R (R Z7800 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R u88 Z1159 88),Z4700,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2027 u104 104),Z5759,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2738 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z364,Z3800,Z364,Z364⟩,⟨(R u28 Z1400 28),(R Z4980 u76 76),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2245,Z6014,Z2245,Z2245⟩,⟨(R u113 Z2952 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u28 Z582 28),(R Z4116 u76 76),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5161,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2364,(R (R Z6268 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R Z7262 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,Z7718,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4480,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1901,(R (R (R Z5411 u22 22) u86 86) u126 126),Z1901,Z1901⟩,⟨(R u49 Z2595 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3683,(R (R Z7826 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4749 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5789 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2782,Z6898,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,(R (R Z5014 u76 76) u106 106),Z1481,Z1481⟩,⟨Z2261,(R (R Z6074 u40 40) u104 104),Z2261,Z2261⟩,⟨(R (R Z3013 u90 90) u126 126),Z7132,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4172,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1759 u106 106),(R (R Z5322 u22 22) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6416,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7290 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7746,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4576,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,Z5604,Z1942,Z1942⟩,⟨Z2652,Z6721,Z2652,Z2652⟩⟩,⟨⟨(R Z272 u22 22),Z3726,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R (R (R Z4798 u22 22) u86 86) u126 126),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2148,(R Z5839 u106 106),Z2148,Z2148⟩,⟨(R u127 Z2840 127),Z6988,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u26 Z465 26),Z3980,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1510,(R Z5044 u76 76),Z1510,Z1510⟩,⟨Z2295,(R (R Z6142 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z702,(R (R Z4275 u22 22) u86 86),Z702,Z702⟩,⟨Z1798,(R (R (R Z5351 u22 22) u86 86) u126 126),Z1798,Z1798⟩,⟨(R Z2501 u104 104),Z6512,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3258 127),Z7412,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,Z7766,(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),Z4640,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1974 u104 104),Z5715,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u84 Z2689 84),Z6809,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1308 26),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2214,Z5960,Z2214,Z2214⟩,⟨Z2886,(R (R Z7021 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2348,(R Z6204 u82 82),Z2348,Z2348⟩,⟨Z3111,(R Z7238 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z719,(R (R Z4303 u22 22) u86 86),Z719,Z719⟩,⟨Z1828,(R (R Z5374 u22 22) u86 86),Z1828,Z1828⟩,⟨(R u113 Z2527 113),Z6568,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7587,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,Z7694,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4432,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1868,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1868,Z1868⟩,⟨(R u49 Z2548 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3647,Z7810,(R u84 Z179 84)⟩,⟨Z1167,Z4716,Z1167,Z1167⟩,⟨Z2084,(R Z5769 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2745 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3814,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z4987 u76 76),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨Z2249,Z6026,Z2249,Z2249⟩,⟨(R u113 Z2958 113),Z7101,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4127 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1723,Z5183,Z1723,Z1723⟩,⟨Z2368,Z6288,Z2368,Z2368⟩,⟨Z3182,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7724,(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4492,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1919,(R (R Z5415 u22 22) u86 86),Z1919,Z1919⟩,⟨(R u49 Z2610 49),(R (R Z6650 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,(R (R Z7830 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1254,(R (R Z4786 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2135,(R Z5800 u106 106),Z2135,Z2135⟩,⟨(R Z2802 u86 86),(R Z6909 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R (R Z5020 u76 76) u126 126),Z1491,Z1491⟩,⟨Z2265,Z6084,Z2265,Z2265⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z7136,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z671,(R Z4186 u126 126),Z671,Z671⟩,⟨(R Z1763 u106 106),(R (R (R Z5326 u22 22) u86 86) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6426,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z7321,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R (R Z7751 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z4596 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,Z5608,Z1956,Z1956⟩,⟨(R Z2669 u20 20),Z6735,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z284,Z3737,Z284,Z284⟩,⟨(R u26 Z1296 26),Z4855,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2152,(R Z5848 u106 106),Z2152,Z2152⟩,⟨(R u127 Z2849 127),Z6997,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z474,(R (R Z3988 u22 22) u86 86),Z474,Z474⟩,⟨(R u26 Z1519 26),(R (R Z5050 u76 76) u126 126),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2319,Z6152,Z2319,Z2319⟩,⟨(R u28 Z3080 28),Z7168,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z706,(R (R Z4279 u22 22) u86 86),Z706,Z706⟩,⟨Z1810,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1810,Z1810⟩,⟨(R Z2505 u104 104),Z6540,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3263 127),(R (R Z7469 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R (R Z7777 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1064,(R Z4652 u106 106),Z1064,Z1064⟩,⟨Z1989,Z5723,Z1989,Z1989⟩,⟨(R u84 Z2693 84),Z6834,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1350 28),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2223,Z5970,Z2223,Z2223⟩,⟨(R u88 Z2900 88),Z7034,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4078 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5085 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2352,(R Z6212 u82 82),Z2352,Z2352⟩,⟨(R Z3120 u92 92),(R Z7247 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z723,(R (R (R Z4310 u22 22) u86 86) u126 126),Z723,Z723⟩,⟨Z1838,(R (R Z5378 u22 22) u86 86),Z1838,Z1838⟩,⟨(R u113 Z2531 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),Z7594,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,Z7702,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z4448,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2568 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z194,Z3656,(R (R Z7818 u40 40) u104 104),Z194⟩,⟨Z1181,(R Z4732 u126 126),Z1181,Z1181⟩,⟨Z2104,Z5775,Z2104,Z2104⟩,⟨Z2764,Z6882,Z2764,Z2764⟩⟩,⟨⟨(R u88 Z385 88),Z3827,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,(R Z5003 u76 76),Z1447,Z1447⟩,⟨Z2253,(R Z6036 u82 82),Z2253,Z2253⟩,⟨Z2976,Z7106,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z630 15),Z4142,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1733,(R (R Z5314 u22 22) u86 86),Z1733,Z1733⟩,⟨Z2383,(R (R Z6322 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3195,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7729,(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R Z4512 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1924,Z5441,Z1924,Z1924⟩,⟨(R u113 Z2624 113),Z6660,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3704,Z7836,Z247⟩,⟨Z1280,(R (R Z4790 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2140,Z5807,Z2140,Z2140⟩,⟨Z2806,(R Z6916 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R Z5027 u76 76),Z1497,Z1497⟩,⟨Z2276,(R Z6104 u82 82),Z2276,Z2276⟩,⟨(R u63 Z3031 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z689,(R (R Z4262 u22 22) u86 86),Z689,Z689⟩,⟨Z1783,(R (R Z5343 u22 22) u86 86),Z1783,Z1783⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7349,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z7755,Z88⟩,⟨(R u84 Z952 84),Z4612,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1960,(R Z5636 u106 106),Z1960,Z1960⟩,⟨(R Z2673 u20 20),(R Z6754 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z294 u86 86),Z3742,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u28 (R u26 Z1300 26) 28),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨Z2156,(R Z5859 u126 126),Z2156,Z2156⟩,⟨Z2859,(R (R Z7009 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4020,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5055 u76 76) u126 126),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2329,(R Z6182 u82 82),Z2329,Z2329⟩,⟨(R u28 Z3089 28),(R Z7194 u82 82),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨Z710,(R (R (R Z4286 u22 22) u86 86) u106 106),Z710,Z710⟩,⟨Z1815,(R (R Z5364 u22 22) u86 86),Z1815,Z1815⟩,⟨(R u49 Z2514 49),Z6548,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R (R Z7473 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z148,Z3618,(R (R Z7781 u40 40) u104 104),Z148⟩,⟨(R Z1074 u86 86),(R Z4668 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5736 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2707 49),Z6843,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u92 92),(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨(R u49 Z2920 49),(R Z7048 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4088 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1647 88),Z5138,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2356,(R Z6228 u82 82),Z2356,Z2356⟩,⟨Z3124,(R Z7251 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z731 15),Z4332,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1847,(R (R Z5382 u22 22) u86 86),Z1847,Z1847⟩,⟨(R u113 Z2535 113),Z6588,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R (R Z7612 u40 40) u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R (R Z7714 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4464,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,(R (R Z5406 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u113 Z2573 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3666,(R (R Z7822 u40 40) u104 104),(R u1 Z212 1)⟩,⟨(R u88 Z1217 88),(R Z4740 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2109,Z5783,Z2109,Z2109⟩,⟨(R Z2776 u22 22),Z6891,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u88 Z396 88),Z3831,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1470,(R Z5009 u76 76),Z1470,Z1470⟩,⟨Z2257,Z6064,Z2257,Z2257⟩,⟨(R u26 Z2981 26),Z7127,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z646 79),Z4156,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1750,(R (R Z5318 u22 22) u86 86),Z1750,Z1750⟩,⟨(R Z2398 u126 126),Z6410,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3200,(R Z7283 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7738,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4560,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,Z5589,Z1932,Z1932⟩,⟨(R u113 Z2635 113),Z6706,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3718,Z7851,Z262⟩,⟨(R Z1286 u90 90),(R (R Z4794 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,(R Z5816 u126 126),Z2144,Z2144⟩,⟨(R u63 Z2823 63),Z6961,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R (R Z5038 u76 76) u106 106),Z1503,Z1503⟩,⟨(R (R Z2291 u76 76) u106 106),Z6128,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z694,(R (R Z4270 u22 22) u86 86),Z694,Z694⟩,⟨Z1789,(R (R Z5347 u22 22) u86 86),Z1789,Z1789⟩,⟨(R Z2478 u40 40),Z6499,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,Z7761,(R u1 Z104 1)⟩,⟨(R u84 Z1006 84),Z4628,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1970,Z5708,Z1970,Z1970⟩,⟨(R u84 Z2683 84),(R Z6761 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R Z298 u86 86),Z3749,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u28 (R u26 Z1304 26) 28),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨Z2189,(R (R Z5926 u40 40) u104 104),Z2189,Z2189⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7017 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4052 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1553,(R (R Z5077 u22 22) u86 86),Z1553,Z1553⟩,⟨Z2343,(R Z6194 u82 82),Z2343,Z2343⟩,⟨Z3100,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z715,(R (R Z4298 u22 22) u86 86),Z715,Z715⟩,⟨Z1821,(R (R Z5370 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u49 Z2522 49),Z6558,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3272 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z159,Z3633,Z7795,Z159⟩,⟨(R Z1153 u24 24),Z4684,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2019,Z5753,Z2019,Z2019⟩,⟨(R u113 Z2727 113),Z6851,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R Z4960 u76 76),Z1393,Z1393⟩,⟨Z2241,(R (R Z6003 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u113 Z2940 113),(R Z7052 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4100 u76 76),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5153,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2360,Z6255,Z2360,Z2360⟩,⟨(R u63 Z3137 63),(R Z7255 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4348,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1854,(R (R Z5386 u22 22) u86 86),Z1854,Z1854⟩,⟨(R u113 Z2540 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z7624,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7691,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4424,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1865 u104 104),(R (R Z5394 u22 22) u86 86),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2545 49),Z6616,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3642,(R (R Z7801 u40 40) u104 104),(R Z167 u20 20)⟩,⟨(R u88 Z1161 88),Z4704,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2028 u104 104),(R Z5760 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3810,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u28 Z1401 28),(R Z4981 u76 76),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2246,Z6019,Z2246,Z2246⟩,⟨(R u113 Z2953 113),Z7097,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u28 Z585 28),(R (R Z4120 u76 76) u126 126),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5163,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2365,Z6272,Z2365,Z2365⟩,⟨(R u127 Z3165 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,Z7721,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4482,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,(R (R Z5412 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u49 Z2596 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R (R Z7827 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z4752 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z5796 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2791,Z6899,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R Z5015 u76 76),Z1482,Z1482⟩,⟨Z2262,(R (R Z6075 u40 40) u104 104),Z2262,Z2262⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),Z7133,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4176,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1760 u106 106),(R (R Z5323 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6418,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7291 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R (R Z7748 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4584,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,Z5605,Z1943,Z1943⟩,⟨Z2653,(R (R Z6724 u40 40) u104 104),Z2653,Z2653⟩⟩,⟨⟨Z275,Z3729,Z275,Z275⟩,⟨(R u28 (R u26 Z1292 26) 28),Z4827,(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨Z2149,(R Z5841 u106 106),Z2149,Z2149⟩,⟨(R u127 Z2841 127),Z6991,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z466,(R (R Z3985 u22 22) u86 86),Z466,Z466⟩,⟨(R u26 Z1512 26),(R Z5045 u76 76),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2300,(R (R Z6143 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z7163,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z703,(R (R Z4276 u22 22) u86 86),Z703,Z703⟩,⟨Z1799,(R (R Z5352 u22 22) u86 86),Z1799,Z1799⟩,⟨(R Z2502 u104 104),Z6520,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3259 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7767,(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),Z4644,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1975,(R Z5716 u126 126),Z1975,Z1975⟩,⟨Z2690,Z6815,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1313 26),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2217,(R Z5962 u82 82),Z2217,Z2217⟩,⟨(R u88 Z2889 88),Z7029,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4070 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5082 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2349,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2349,Z2349⟩,⟨Z3114,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3114,Z3114⟩⟩,⟨⟨Z720,(R (R Z4304 u22 22) u86 86),Z720,Z720⟩,⟨Z1832,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2528 113),Z6571,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),Z7588,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7695,(R u1 Z12 1)⟩,⟨(R u79 Z752 79),Z4436,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1869 u104 104),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2549 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3649,Z7811,(R u84 Z183 84)⟩,⟨Z1168,(R Z4720 u126 126),Z1168,Z1168⟩,⟨Z2095,(R Z5770 u106 106),Z2095,Z2095⟩,⟨Z2753,(R (R Z6868 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3817,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z4988 u76 76),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2250,Z6030,Z2250,Z2250⟩,⟨Z2961,Z7102,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4128 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1726,(R Z5186 u126 126),Z1726,Z1726⟩,⟨Z2370,Z6292,Z2370,Z2370⟩,⟨Z3186,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z7725,(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z4500,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1920,(R (R (R Z5416 u22 22) u86 86) u126 126),Z1920,Z1920⟩,⟨(R u113 Z2621 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,(R (R Z7831 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1261,(R (R Z4787 u22 22) u86 86),Z1261,Z1261⟩,⟨Z2137,(R (R Z5801 u106 106) u126 126),Z2137,Z2137⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R (R Z6910 u40 40) u82 82) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R (R Z5022 u76 76) u106 106),Z1494,Z1494⟩,⟨Z2268,Z6088,Z2268,Z2268⟩,⟨Z3018,(R (R Z7138 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z676,(R Z4188 u126 126),Z676,Z676⟩,⟨Z1765,(R (R Z5340 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6428,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7322,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R (R Z7752 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z4600,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R Z2670 u20 20),Z6738,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z286,Z3738,Z286,Z286⟩,⟨(R u26 Z1297 26),Z4857,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2153,(R (R Z5849 u106 106) u126 126),Z2153,Z2153⟩,⟨(R u127 Z2850 127),Z6999,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4000,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1529,(R Z5051 u76 76),Z1529,Z1529⟩,⟨Z2326,Z6168,Z2326,Z2326⟩,⟨Z3085,Z7169,Z3085,Z3085⟩⟩,⟨⟨Z707,(R (R Z4280 u22 22) u86 86),Z707,Z707⟩,⟨Z1812,(R (R Z5360 u22 22) u86 86),Z1812,Z1812⟩,⟨(R u49 Z2509 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R Z7470 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R (R Z7778 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R Z4656 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1993,(R Z5724 u126 126),Z1993,Z1993⟩,⟨Z2694,Z6836,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z328 79),Z3765,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1381,Z1381⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨(R u88 Z2903 88),(R Z7043 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4080 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,(R (R Z5086 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2353,(R Z6216 u82 82),Z2353,Z2353⟩,⟨(R Z3121 u92 92),(R Z7248 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4312 u22 22) u86 86) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1843 u40 40),(R (R Z5379 u22 22) u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2532 113),Z6580,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u126 126),Z7596,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R (R Z7705 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z758,Z4452,Z758,Z758⟩,⟨Z1885,(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2569 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3661,(R (R Z7819 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4733 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2105,Z5777,Z2105,Z2105⟩,⟨Z2767,(R Z6884 u82 82),Z2767,Z2767⟩⟩,⟨⟨Z390,Z3828,Z390,Z390⟩,⟨Z1452,(R Z5004 u76 76),Z1452,Z1452⟩,⟨Z2254,Z6040,Z2254,Z2254⟩,⟨Z2977,Z7118,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z631 15),Z4144,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1735,(R (R Z5315 u22 22) u86 86),Z1735,Z1735⟩,⟨Z2389,(R (R Z6324 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3197,(R Z7278 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z7731,(R u1 Z38 1)⟩,⟨(R u79 Z794 79),Z4546,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1929,Z5455,Z1929,Z1929⟩,⟨(R u113 Z2632 113),Z6670,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z249,Z3708,Z7839,Z249⟩,⟨(R Z1282 u90 90),(R (R Z4791 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,(R Z5810 u126 126),Z2141,Z2141⟩,⟨(R u63 Z2814 63),(R (R Z6925 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R (R Z5029 u76 76) u106 106),Z1499,Z1499⟩,⟨Z2285,Z6108,Z2285,Z2285⟩,⟨(R u63 Z3037 63),(R (R Z7153 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,(R (R Z4264 u22 22) u86 86),Z690,Z690⟩,⟨Z1786,(R (R Z5344 u22 22) u86 86),Z1786,Z1786⟩,⟨(R Z2475 u40 40),Z6444,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3251 127),Z7351,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,Z7758,(R u1 Z90 1)⟩,⟨Z969,Z4616,Z969,Z969⟩,⟨Z1967,Z5643,Z1967,Z1967⟩,⟨Z2678,(R Z6755 u82 82),Z2678,Z2678⟩⟩,⟨⟨Z295,Z3743,Z295,Z295⟩,⟨(R u28 (R u26 Z1301 26) 28),(R Z4911 u76 76),(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,⟨Z2157,(R Z5871 u126 126),Z2157,Z2157⟩,⟨Z2860,Z7012,Z2860,Z2860⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4024 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5073 u22 22) u86 86),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2330,(R Z6184 u82 82),Z2330,Z2330⟩,⟨(R u28 Z3091 28),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z711,(R (R (R Z4288 u22 22) u86 86) u106 106),Z711,Z711⟩,⟨Z1817,(R (R Z5365 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2515 49),Z6551,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z7485,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z150,Z3619,Z7786,Z150⟩,⟨Z1075,(R (R Z4672 u106 106) u126 126),Z1075,Z1075⟩,⟨(R Z2002 u40 40),Z5739,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2712 49),Z6845,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1389 u92 92),(R Z4953 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2237,Z5996,Z2237,Z2237⟩,⟨(R u49 Z2927 49),(R Z7049 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4092 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u92 92),Z5148,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2357,(R Z6230 u82 82),Z2357,Z2357⟩,⟨(R u63 Z3125 63),(R Z7252 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4336,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1848,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2536 113),Z6596,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R Z7613 u40 40) u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R (R Z7715 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4468 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1896,(R (R Z5408 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u113 Z2575 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,(R (R Z7823 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4741 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2121,Z5784,Z2121,Z2121⟩,⟨(R Z2777 u22 22),Z6893,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z401 u104 104),Z3832,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1478,(R Z5010 u76 76),Z1478,Z1478⟩,⟨Z2258,Z6066,Z2258,Z2258⟩,⟨(R u26 Z2984 26),Z7129,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1751,(R (R Z5319 u22 22) u86 86),Z1751,Z1751⟩,⟨(R (R Z2399 u106 106) u126 126),Z6412,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3201,(R Z7284 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,Z7740,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4564 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,Z5598,Z1933,Z1933⟩,⟨(R u113 Z2636 113),Z6710,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3719,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1287,(R (R Z4795 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2145,(R Z5818 u106 106),Z2145,Z2145⟩,⟨(R u63 Z2826 63),(R (R Z6964 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1504,(R (R Z5040 u76 76) u106 106),Z1504,Z1504⟩,⟨(R (R Z2292 u76 76) u106 106),Z6130,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z695,(R (R Z4272 u22 22) u86 86),Z695,Z695⟩,⟨Z1791,(R (R Z5348 u22 22) u86 86),Z1791,Z1791⟩,⟨(R Z2479 u40 40),Z6500,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3255 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3543,Z7762,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4630,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1971 u104 104),Z5711,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2684,(R Z6763 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R Z299 u86 86),Z3756,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u26 Z1305 26),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2191,(R (R Z5927 u40 40) u104 104),Z2191,Z2191⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7018 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z4057 u22 22) u76 76) u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5078 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2344,(R Z6196 u82 82),Z2344,Z2344⟩,⟨Z3105,(R Z7222 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z716,(R (R Z4300 u22 22) u86 86),Z716,Z716⟩,⟨Z1822,(R (R Z5371 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6559,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z7582,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3635,(R (R Z7797 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R Z1154 u24 24),Z4688,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2022,(R Z5754 u106 106),Z2022,Z2022⟩,⟨(R u113 Z2731 113),Z6853,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z349,Z3795,Z349,Z349⟩,⟨(R u28 (R u26 Z1395 26) 28),(R Z4962 u76 76),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨Z2242,(R (R Z6004 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u113 Z2943 113),Z7058,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4104 u76 76),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5156 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2361,Z6256,Z2361,Z2361⟩,⟨(R u63 Z3140 63),(R Z7256 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4356,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1858,(R (R Z5387 u22 22) u86 86),Z1858,Z1858⟩,⟨Z2541,(R (R Z6603 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3328,Z7626,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z7692,(R u1 Z6 1)⟩,⟨(R u79 Z749 79),Z4426,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1866 u104 104),(R (R Z5395 u22 22) u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2546 49),Z6624,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3644,(R (R Z7802 u40 40) u104 104),(R u84 Z173 84)⟩,⟨(R u88 Z1162 88),(R Z4708 u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2029,(R Z5761 u106 106),Z2029,Z2029⟩,⟨(R u113 Z2743 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3811,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1404 28),(R (R Z4984 u76 76) u106 106),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2247,Z6022,Z2247,Z2247⟩,⟨(R u113 Z2955 113),Z7098,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z587,(R (R Z4125 u22 22) u86 86),Z587,Z587⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2366,Z6276,Z2366,Z2366⟩,⟨(R u127 Z3166 127),(R Z7270 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z7722,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4484,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1913,(R (R Z5413 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u49 Z2597 49),(R (R Z6648 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R (R Z7828 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u26 Z1239 26),Z4764,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2133 u106 106),(R Z5797 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2800 u126 126),(R Z6904 u82 82),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1483,(R Z5017 u76 76),Z1483,Z1483⟩,⟨Z2263,(R (R Z6076 u40 40) u104 104),Z2263,Z2263⟩,⟨(R (R Z3015 u90 90) u106 106),Z7134,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z659 79),Z4180,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1761,(R (R Z5324 u22 22) u86 86),Z1761,Z1761⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6422 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7292 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R (R Z7749 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4592,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1944,Z5606,Z1944,Z1944⟩,⟨Z2658,Z6726,Z2658,Z2658⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨(R u26 Z1293 26),Z4836,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2150,(R Z5843 u106 106),Z2150,Z2150⟩,⟨(R u127 Z2846 127),Z6993,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z3986 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1513 26),(R (R Z5046 u76 76) u126 126),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2316,(R (R Z6144 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u127 Z3063 127),Z7165,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,(R (R Z4277 u22 22) u86 86),Z704,Z704⟩,⟨Z1800,(R (R Z5354 u22 22) u86 86),Z1800,Z1800⟩,⟨Z2503,Z6532,Z2503,Z2503⟩,⟨(R u127 Z3260 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R (R Z7769 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R Z4646 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1976 u104 104),Z5717,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u84 Z2691 84),Z6829,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3762,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1341,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z1341,Z1341⟩,⟨Z2218,(R Z5964 u82 82),Z2218,Z2218⟩,⟨(R u88 Z2892 88),Z7030,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4072 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5083 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2350,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2350,Z2350⟩,⟨Z3118,(R Z7243 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z721,(R (R Z4306 u22 22) u86 86),Z721,Z721⟩,⟨Z1833,(R (R Z5376 u22 22) u86 86),Z1833,Z1833⟩,⟨(R u113 Z2529 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7696,(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4440,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1870 u104 104),(R (R (R Z5399 u22 22) u86 86) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2550 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3651,Z7813,(R u84 Z186 84)⟩,⟨Z1171,Z4724,Z1171,Z1171⟩,⟨Z2096,(R Z5772 u106 106),Z2096,Z2096⟩,⟨Z2755,Z6875,Z2755,Z2755⟩⟩,⟨⟨Z380,Z3823,Z380,Z380⟩,⟨(R u28 Z1413 28),(R Z4989 u76 76),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2251,Z6032,Z2251,Z2251⟩,⟨Z2965,Z7103,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),Z4132,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1729,Z5188,Z1729,Z1729⟩,⟨Z2376,Z6298,Z2376,Z2376⟩,⟨Z3192,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7726,Z35⟩,⟨(R u79 Z788 79),Z4504,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1922,(R (R (R Z5417 u22 22) u86 86) u126 126),Z1922,Z1922⟩,⟨(R u113 Z2622 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R (R Z7832 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1273,(R (R Z4788 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2138,Z5803,Z2138,Z2138⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6913 u82 82),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R Z5023 u76 76),Z1495,Z1495⟩,⟨Z2273,Z6092,Z2273,Z2273⟩,⟨(R u63 Z3024 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z679,(R (R Z4254 u22 22) u86 86),Z679,Z679⟩,⟨Z1770,(R (R Z5341 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6436,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R (R Z7753 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),Z4604,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1958,(R Z5632 u106 106),Z1958,Z1958⟩,⟨(R Z2671 u20 20),(R (R Z6741 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z288,Z3739,Z288,Z288⟩,⟨(R u26 Z1298 26),Z4859,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2154,Z5853,Z2154,Z2154⟩,⟨(R u127 Z2852 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4004,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5052 u76 76),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2327,(R Z6172 u82 82),Z2327,Z2327⟩,⟨(R u28 Z3086 28),Z7170,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z708,(R (R Z4282 u22 22) u86 86),Z708,Z708⟩,⟨Z1813,(R (R (R Z5362 u22 22) u86 86) u126 126),Z1813,Z1813⟩,⟨(R u49 Z2510 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R (R Z7471 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7779 u40 40) u104 104),Z141⟩,⟨(R Z1071 u86 86),(R Z4660 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1998 u40 40),(R Z5732 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2700,Z6839,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3767,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1382,Z1382⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R Z2906 u104 104),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4084 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5087 u22 22) u86 86) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2354,(R Z6220 u82 82),Z2354,Z2354⟩,⟨(R Z3122 u92 92),(R Z7249 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z727 15),Z4320,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1844 u40 40),(R (R Z5380 u22 22) u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2533 113),Z6584,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R Z7598 u40 40) u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3394,Z7711,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4456,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1892,(R (R Z5404 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u113 Z2570 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3663,(R (R Z7820 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2107,(R Z5778 u126 126),Z2107,Z2107⟩,⟨Z2774,Z6885,Z2774,Z2774⟩⟩,⟨⟨(R u88 Z391 88),Z3829,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1455,(R Z5006 u76 76),Z1455,Z1455⟩,⟨Z2255,Z6050,Z2255,Z2255⟩,⟨(R u26 Z2978 26),(R (R Z7121 u40 40) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z634 15),Z4146,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1736,(R (R Z5316 u22 22) u86 86),Z1736,Z1736⟩,⟨(R (R Z2395 u106 106) u126 126),Z6346,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3198,(R Z7279 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R (R Z7734 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R Z810 u76 76),(R Z4550 u126 126),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1930,Z5462,Z1930,Z1930⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z258,Z3710,Z7845,Z258⟩,⟨(R Z1283 u90 90),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,Z5812,Z2142,Z2142⟩,⟨(R u63 Z2815 63),(R (R Z6939 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R (R Z5036 u76 76) u106 106),Z1500,Z1500⟩,⟨(R Z2289 u106 106),Z6118,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z691,(R (R Z4266 u22 22) u86 86),Z691,Z691⟩,⟨Z1787,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1787,Z1787⟩,⟨(R Z2476 u40 40),Z6446,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3252 127),Z7352,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,Z7759,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4620 u126 126),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1968,(R Z5646 u126 126),Z1968,Z1968⟩,⟨(R u84 Z2680 84),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R Z296 u86 86),Z3745,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z4914 u76 76) u106 106),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2159,Z5890,Z2159,Z2159⟩,⟨Z2870,Z7014,Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4028,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R Z5075 u22 22) u86 86),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨Z2338,(R Z6190 u82 82),Z2338,Z2338⟩,⟨Z3092,(R Z7216 u82 82),Z3092,Z3092⟩⟩,⟨⟨Z713,(R (R Z4292 u22 22) u86 86),Z713,Z713⟩,⟨Z1818,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2516 49),Z6552,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3269 63),Z7578,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z152,Z3620,Z7788,Z152⟩,⟨Z1129,Z4676,Z1129,Z1129⟩,⟨Z2015,Z5748,Z2015,Z2015⟩,⟨(R u49 Z2717 49),Z6847,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1390 u92 92),(R Z4955 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,Z5998,Z2238,Z2238⟩,⟨(R u49 Z2930 49),(R Z7050 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4096 u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1659,(R Z5150 u106 106),Z1659,Z1659⟩,⟨Z2358,(R Z6232 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R Z7253 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4340,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1852,(R (R Z5384 u22 22) u86 86),Z1852,Z1852⟩,⟨(R u113 Z2537 113),Z6598,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z7615 u40 40) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R (R Z7716 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4470,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1899,(R (R Z5409 u22 22) u86 86),Z1899,Z1899⟩,⟨(R Z2593 u82 82),(R (R Z6643 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R (R Z7824 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4744 u76 76) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2122,(R Z5785 u126 126),Z2122,Z2122⟩,⟨(R Z2778 u22 22),(R (R Z6894 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨Z1479,(R (R Z5011 u76 76) u126 126),Z1479,Z1479⟩,⟨Z2259,Z6068,Z2259,Z2259⟩,⟨Z2986,(R (R Z7130 u40 40) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z648 79),(R Z4164 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1754,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1754,Z1754⟩,⟨(R (R Z2400 u106 106) u126 126),Z6414,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3203,(R Z7286 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R (R Z7741 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4568,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,(R Z5601 u106 106),Z1934,Z1934⟩,⟨Z2645,Z6712,Z2645,Z2645⟩⟩,⟨⟨Z269,Z3722,Z269,Z269⟩,⟨(R u28 (R u26 Z1289 26) 28),(R (R Z4796 u22 22) u86 86),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨Z2146,Z5828,Z2146,Z2146⟩,⟨(R u127 Z2834 127),(R (R Z6985 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R u26 Z1506 26),(R (R (R Z5041 u76 76) u106 106) u126 126),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2293 u76 76),Z6136,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3056 127),Z7158,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z696,(R (R Z4273 u22 22) u86 86),Z696,Z696⟩,⟨Z1796,(R (R Z5349 u22 22) u86 86),Z1796,Z1796⟩,⟨Z2492,(R (R Z6506 u40 40) u104 104),Z2492,Z2492⟩,⟨(R u127 Z3256 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,Z7764,(R u65 Z116 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4632,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z1972 u104 104),Z5713,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u84 Z2686 84),(R (R Z6786 u40 40) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨(R u26 Z1306 26),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2204,Z5954,Z2204,Z2204⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7019 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z512,(R (R (R Z4058 u22 22) u76 76) u86 86),Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5079 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2345,(R Z6200 u82 82),Z2345,Z2345⟩,⟨Z3108,(R Z7223 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z717,(R (R Z4301 u22 22) u86 86),Z717,Z717⟩,⟨Z1826,(R (R (R Z5372 u22 22) u86 86) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2525 113),Z6564,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7583,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3637,(R (R Z7798 u40 40) u104 104),(R Z164 u20 20)⟩,⟨(R u88 Z1156 88),(R Z4692 u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2024 u104 104),Z5755,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2732 113),Z6855,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z4964 u76 76),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2243,Z6006,Z2243,Z2243⟩,⟨(R u113 Z2946 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z580,(R Z4108 u76 76),Z580,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2362,(R (R Z6266 u40 40) u104 104),Z2362,Z2362⟩,⟨(R u127 Z3162 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4360,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1859,(R (R Z5388 u22 22) u86 86),Z1859,Z1859⟩,⟨(R u49 Z2542 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7629,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30702 ok30702)
