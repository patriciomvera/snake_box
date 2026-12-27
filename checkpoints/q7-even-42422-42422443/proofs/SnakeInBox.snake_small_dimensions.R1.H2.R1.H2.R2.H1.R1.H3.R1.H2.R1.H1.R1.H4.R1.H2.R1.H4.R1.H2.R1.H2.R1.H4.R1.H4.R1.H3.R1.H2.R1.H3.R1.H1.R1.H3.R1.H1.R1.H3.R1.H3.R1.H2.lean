import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s34659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 101166210285606) (lf 57349)) (node (lf 8191210140627507527822) (lf 7379562399781945344016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 8855419045659984740416) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 891803990382395400) (lf 7047258185) (lf 7047258185))) (node (node (lf 1812045835) (lf 3375457) (lf 1062947375842918450) (lf 1812045835)) (node (lf 15906201765) (lf 864791188308672536) (lf 15906201765) (lf 15906201765)) (node (lf 131405532717255) (lf 108864469516296) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 972892974139195400) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87970662170764) (lf 13086916632) (lf 852048) (lf 87970662170764)) (node (lf 134702591025331) (lf 864776895999770652) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104419557713690646) (lf 1004403883113906214) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140753998905528) (lf 7748371182666264117268) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 84628054252196339615170568) (lf 131948912214051) (lf 9003002015344788996178) (lf 84628054252196339615170568)) (node (lf 1564847) (lf 8043681235024925491252) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 108864469794886) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 91270471270436) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335431) (lf 3440955) (lf 7969876236634862157862) (lf 1335431)) (node (lf 303139) (lf 963882480107700240) (lf 303139) (lf 303139)) (node (lf 118760746303684) (lf 8043744296414825070664) (lf 118760746303684) (lf 118760746303684)) (node (lf 15772246187) (lf 11945787400) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3260781) (lf 882806689014251576) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 963875879145439256) (lf 16040452263) (lf 16040452263)) (node (lf 7583965201) (lf 14966423564) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 7231790286609372577804) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 878301994572759086) (lf 891820483728162884) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 927827290783072284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106505241) (lf 105014769811498) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298289549712696230074) (lf 97866467393556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 963849490866044944) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1135006070466052148) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1099000918718709842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 8707691955289546227748) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 8707691958588081111082) (lf 4630683653)) (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243915) (lf 963883575726997582) (lf 129206375243915) (lf 129206375243915)) (node (lf 15906726093) (lf 13288128520) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537246853) (lf 3449251) (lf 7969939296925250109496) (lf 10537246853)) (node (lf 63225610002451) (lf 138552156323864) (lf 63225610002451) (lf 63225610002451)) (node (lf 1089988771729391762) (lf 1004410478975811604) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549875) (lf 801717706465624076) (lf 16980549875) (lf 16980549875))) (node (node (lf 83418980840616371656237060) (lf 963877534855512118) (lf 972885278631592004) (lf 83418980840616371656237060)) (node (lf 3825655861) (lf 864786791604420654) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 122607895183416) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975724) (lf 9932963860) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506572230797) (lf 9297861653864642740240) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 981884780365381686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 990868890009567240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 8117450188125295378468) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 972870984980430890) (lf 11208417415)) (node (lf 7046897673) (lf 112161863352344) (lf 7046897673) (lf 7046897673)) (node (lf 130306960629901) (lf 122609103093823) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 1062957271447273480) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 129755526299716) (lf 11745222795)) (node (lf 1482805) (lf 783712102706954268) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 882810541331480612) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 129751768203276) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 1080971125838446656) (lf 972892974139195472) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 918834391621746740) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725718605909) (lf 15839518828) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 7969939277134040809492) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 7379508356586416799760) (lf 188431) (lf 188431)) (node (lf 127008023044231) (lf 8855337980866691924032) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 801730896981164040) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 8707809048879858073636) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548869) (lf 3457327) (lf 8117396146029278461990) (lf 548869)) (node (lf 4362346525) (lf 7896071233846752313360) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 112163608494152) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 990883183660941320) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3490145) (lf 12348686392) (lf 9597722763)) (node (lf 1941645) (lf 100061195714584) (lf 1941645) (lf 1941645)) (node (lf 999912930287337614) (lf 122609640030216) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132188991568) (lf 1098993765584617480) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5570224147) (lf 878297595318222876) (lf 14093713490) (lf 5570224147)) (node (lf 101716973625493) (lf 918844285615931420) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 1004413778718703654) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 8707601874500905631764) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378259) (lf 1080981571400237142) (lf 1062968266563846232) (lf 1946378259)) (node (lf 1441222253865320480) (lf 112162266316852) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6241853473) (lf 1004421477716131914) (lf 6241853473) (lf 6241853473)) (node (lf 17249050817) (lf 8707610890496253411364) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3375425) (lf 9002956955159259398182) (lf 1335443)) (node (lf 1351843) (lf 927820693713305616) (lf 1351843) (lf 1351843)) (node (lf 14497161412) (lf 113263388557390) (lf 14497161412) (lf 14497161412)) (node (lf 68727060930661) (lf 1062947375842476040) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206980094170578948) (lf 3375473) (lf 891813888269008952) (lf 1206980094170578948)) (node (lf 1433745) (lf 112163608395800) (lf 1433745) (lf 1433745)) (node (lf 47834460741651) (lf 1004421473555382284) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315699) (lf 6789140486433576091660) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465171) (lf 900827139535339566) (lf 7969903274725300846660) (lf 29139004465171)) (node (lf 101717107957911) (lf 1080949679992766492) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973286937) (lf 1004410480989077554) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227619436) (lf 9002812830075578630164) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 7379562420672666271798) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876163) (lf 1099000919389798492) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 111061680865316) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 120957688315946) (lf 13221601413)) (node (lf 1035923583015338118) (lf 900805692213133336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 8855401038958056620110) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 14496235528) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 3391869) (lf 972878681561825336) (lf 1171471)) (node (lf 100617462112403) (lf 1135020364117164056) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369477) (lf 1004418175557320724) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549813) (lf 7453313345080875483148) (lf 16980549813) (lf 16980549813))) (node (node (lf 85771907383428) (lf 900827140743299136) (lf 9003002007648207601732) (lf 85771907383428)) (node (lf 3825655833) (lf 7600959373956556062766) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855819) (lf 105015709335608) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609204256988) (lf 7969876226739257507860) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572181645) (lf 7084333429808762830864) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883271) (lf 8855419040162426601526) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258181) (lf 738671705165299720) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 891802891542118436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3277139) (lf 11946033202) (lf 13745036271623)) (node (lf 1400875) (lf 981880382318559256) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 105014366601224) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 108858631045128) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 864770297789153296) (lf 120959567364166) (lf 13892968591)) (node (lf 29140480991253) (lf 810733700471226396) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 909832139095752740) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 972854491232206860) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 927851485340483656) (lf 990910671452045392) (lf 14429905047)) (node (lf 855786745484361882) (lf 837768492375031860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820701) (lf 1004413780731969604) (lf 6241820701) (lf 6241820701)) (node (lf 2056383) (lf 9002956945263654748180) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 7896017190651223769104) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 981896881838440512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 891802890870751240) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 990882084955062308) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 11140726822) (lf 77978150488493595035746308)) (node (lf 270361) (lf 918844284810625040) (lf 270361) (lf 270361)) (node (lf 48933703852041) (lf 927851480038883400) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 828755793682972680) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3195235) (lf 12348883000) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 900822184887795736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436465225) (lf 129757338238984) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 120953259130888) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 878307490923020316) (lf 129756868477016) (lf 10403094675)) (node (lf 828761849185206420) (lf 8855337961075482624028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061472918) (lf 1099000915765919782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 747678907372978196) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 810727101253746704) (lf 1099008059235991656) (lf 6107127827)) (node (lf 1153027620231119008) (lf 1135019268364009524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585317652275527712) (lf 1099000918181838922) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3187075) (lf 97867541135396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3506497) (lf 1062940778773151782) (lf 872488965)) (node (lf 1351717) (lf 9298086833846011674640) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694914) (lf 117661435084884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868458) (lf 891813885987192840) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 112709673787531) (lf 3506545) (lf 8117477220718175928376) (lf 112709673787531)) (node (lf 1974465) (lf 981894675969933336) (lf 1974465) (lf 1974465)) (node (lf 63227757748243) (lf 860277698713649172) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727329415253) (lf 738667311682322444) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29138736029701) (lf 900827139937992756) (lf 107759119499332) (lf 29138736029701)) (node (lf 100617327796375) (lf 9298239962830412316700) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 1004421476105519154) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 828743702276407316) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 7084252365015470014480) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907840344261) (lf 8855301946572114755638) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 738667307118723080) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 120957285662756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 882795696851353733) (lf 3195211) (lf 7969876238833885413418) (lf 882795696851353733)) (node (lf 2617548809) (lf 981870486713761816) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 981902372551442516) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484325) (lf 16375513096) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 3539325) (lf 1062950674377801784) (lf 5301739535)) (node (lf 102816619585683) (lf 138546787287064) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 1099000914557960212) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 98966516703364) (lf 112163273834560) (lf 108858631127110) (lf 98966516703364)) (node (lf 4362543129) (lf 1080976072432812078) (lf 4362543129) (lf 4362543129)) (node (lf 8191345281055680184474) (lf 14966931530) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 9002893894868871446548) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084556) (lf 783705505637187600) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 7600959380553625829434) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 9932275720) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 9002920925262728740900) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677795333) (lf 3408215) (lf 11946229810) (lf 1677795333)) (node (lf 11745452171) (lf 864790088797028376) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139655) (lf 105015306240008) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 111057654333448) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143082815497) (lf 1080971122617221136) (lf 13556645962) (lf 18143082815497)) (node (lf 64325255864357) (lf 918834390011133980) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 1004418176631062564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17248985305) (lf 1098955282677825548) (lf 17248985305) (lf 17248985305))) (node (node (lf 18143619751945) (lf 1080973872671359048) (lf 1062970465587003472) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 864790090139303988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733389981) (lf 1004423676336767044) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958111) (lf 9002983966861419020308) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 7084369458605781860368) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 8855365002464456196160) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 990882084149297160) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 9003074047650059616292) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 129753513033766) (lf 1335429)) (node (lf 10805813393) (lf 8855337954478412857360) (lf 10805813393) (lf 10805813393)) (node (lf 99135754527527676485877768) (lf 963880277192114248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 945849385739436040) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 882806687403638840) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 900825483422728216) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434513) (lf 860277698176778252) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 1099008059235991560) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 134155183489116) (lf 14161207443)) (node (lf 1098977826827436180) (lf 963882480913006620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 1004413778987139114) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315707) (lf 9002758786880050085908) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 900799095143333904) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 9298086853637220974644) (lf 614467) (lf 614467)) (node (lf 876645) (lf 134155384815696) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 828752496758816804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 7453313361573549899818) (lf 1409392645)) (node (lf 1026919682161262724) (lf 1134986279256752144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509478091) (lf 1080981572004216918) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057873101) (lf 990893079265738760) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787525) (lf 3277173) (lf 990893079265935416) (lf 112709673787525)) (node (lf 1466419) (lf 13690896408) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 860285395295158292) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 8707610877302113878028) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 83418980732527781374738436) (lf 878304194132918326) (lf 945863680867319876) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 918834391219093550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191374874) (lf 12819300408) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224719069) (lf 108861583835156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875817996) (lf 702640712344371216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1026932878649893058) (lf 963882482657837110) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925283) (lf 882782497342062600) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 7305793448880598712356) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 990885382684540970) (lf 4764803079)) (node (lf 7046750217) (lf 819750793317302296) (lf 7046750217) (lf 7046750217)) (node (lf 130305886871693) (lf 1135026961187029076) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 945863679390810120) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3539327) (lf 115461874925636) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 1135039055815114776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 1004400584444756004) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023667) (lf 9395896332) (lf 2023667) (lf 2023667))) (node (node (lf 3691192343) (lf 963877535526600768) (lf 972888576092667978) (lf 3691192343)) (node (lf 12953526453) (lf 981880382318870574) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 14967079004) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 972858889278717972) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 9297942718657935556624) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 918844288031850560) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 990873288056143880) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 90166933454884) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899151881) (lf 3440987) (lf 8707755013380910923826) (lf 4899151881)) (node (lf 1400997) (lf 98961684070424) (lf 1400997) (lf 1400997)) (node (lf 12322920481182758551622) (lf 1564680) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040714415) (lf 120952453726216) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728584) (lf 107215269134360) (lf 134153975529546) (lf 10035389081661512728584)) (node (lf 11363716797751741530132) (lf 8855274910680699322396) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 47834326425623) (lf 1062954526426628132) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999134936) (lf 7231862348601457147924) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 48932092846089) (lf 138552156323875) (lf 8117540285406610391122) (lf 48932092846089)) (node (lf 516143) (lf 9298023803242437673012) (lf 516143) (lf 516143)) (node (lf 121510666272924) (lf 122608834707526) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067569) (lf 1098959680724336660) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 7084387473004291375120) (lf 1237135) (lf 1237135)) (node (lf 57729796874311) (lf 1080969471202066496) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720617126) (lf 801731996492808200) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424553) (lf 765703201487142950) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 7231952430489609371686) (lf 90117)) (node (lf 1318945) (lf 918839886764048400) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 9298140903429819285568) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161865) (lf 91264834125832) (lf 7584161865) (lf 7584161865))) (node (node (lf 2885787659) (lf 3408225) (lf 1098976173398753330) (lf 2885787659)) (node (lf 15906201741) (lf 900819985864507416) (lf 15906201741) (lf 15906201741)) (node (lf 113813078204559) (lf 122608834625544) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 990907372917112840) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 117658683621400) (lf 15838576720) (lf 1204243)) (node (lf 99517816152213) (lf 8043645193033766928412) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 12819152934) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753864687800) (lf 7969732111551181389844) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 84628054252200188107210760) (lf 131948912214083) (lf 1062964968028962898) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 8855337974269622157364) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 1099000917913403462) (lf 1827031) (lf 1827031)) (node (lf 1056833) (lf 747687703466000420) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1597575) (lf 3506491) (lf 9002893904764476096550) (lf 1597575)) (node (lf 319523) (lf 981896878617214992) (lf 319523) (lf 319523)) (node (lf 13490503876) (lf 8855419050058031251528) (lf 13490503876) (lf 13490503876)) (node (lf 9224444023324234301610) (lf 882803388063301640) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3309933) (lf 8707746009480191049784) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 981890277923356696) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716465226540187664) (lf 1004413776973873164) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880275) (lf 7748299120674179547148) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 878304193596047406) (lf 7969885260326791331908) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855364982673246896156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1099000916034355242) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 981863889643962384) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 9298140896832749518900) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1004423677678944344) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 9002839860469435924516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 107763548586026) (lf 4630814725)) (node (lf 127005338427527) (lf 783712100156669976) (lf 127005338427527) (lf 127005338427527)) (node (lf 129206509461643) (lf 981897974504915022) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104396091621) (lf 13556596744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758472325) (lf 3187075) (lf 8117513249515194957880) (lf 13758472325)) (node (lf 63225878437907) (lf 113255335444504) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089990970752647314) (lf 1004411578487455764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662517) (lf 8707664920497642422284) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626131) (lf 1080971125167358006) (lf 8707836088069808390212) (lf 99516339626131)) (node (lf 31339772813337) (lf 8855301942174068244526) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139083) (lf 1004418177973239864) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 129752305074196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521223348365) (lf 6641611572038928285712) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1080963973643927606) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 76972793364488) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 882795693897973796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 101167015591986) (lf 13355901063)) (node (lf 1333096278577676296) (lf 927837185984806936) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1062970472097464516) (lf 122604941836296) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960527) (lf 1098986069003108360) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706443) (lf 878300893047848976) (lf 134153572876356) (lf 13892706443)) (node (lf 31339638579237) (lf 7084360458003596869660) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1004410480049553444) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 134149814779916) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 1135014321366990912) (lf 990907372917112912) (lf 14429642899)) (node (lf 102816351084699) (lf 819754093865517108) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 16376127604) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 8117513229723985657876) (lf 2056439) (lf 2056439))) (node (node (lf 516119) (lf 918833289694183440) (lf 516119) (lf 516119)) (node (lf 8486466157489772093634) (lf 9298059838636526469184) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1099008066820014244) (lf 828752495148040200) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440927) (lf 9002956954059747770404) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 828753597881057318) (lf 90119)) (node (lf 270365) (lf 8043645186436697161744) (lf 270365) (lf 270365)) (node (lf 48933166948361) (lf 981896882375311432) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 91266444738568) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3514795) (lf 115461069619256) (lf 10403029131)) (node (lf 15906152589) (lf 1080963973643681816) (lf 15906152589) (lf 15906152589)) (node (lf 1071978770998050958) (lf 122610042732552) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194349) (lf 118754235842568) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570256915) (lf 878300893853155356) (lf 134154512400466) (lf 5570256915)) (node (lf 134702591025317) (lf 7600959364060951412764) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 122606687223846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266907) (lf 9002749779680795328532) (lf 8255266907) (lf 8255266907))) (node (node (lf 1946378251) (lf 1080983770423492698) (lf 1098997064119681112) (lf 1946378251)) (node (lf 12953526433) (lf 963882482523619380) (lf 12953526433) (lf 12953526433)) (node (lf 8657805393) (lf 1004423676739420234) (lf 8657805393) (lf 8657805393)) (node (lf 2105585) (lf 9002758795676143108132) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597587) (lf 3408193) (lf 972868785957175334) (lf 1597587)) (node (lf 1368227) (lf 7896134284241535614992) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 963883583645859918) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 1098976173398310920) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094371930116) (lf 3408241) (lf 909828285167910968) (lf 1206980094371930116)) (node (lf 1974447) (lf 927851479636181016) (lf 1974447) (lf 1974447)) (node (lf 63228026200147) (lf 1004423672578670604) (lf 63228026200147) (lf 63228026200147)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496389) (lf 1080971124630487086) (lf 945863679390908484) (lf 15944596496389)) (node (lf 135802102669491) (lf 1134992876326518812) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384969) (lf 891817741525762098) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619420) (lf 101165002326036) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944730714125) (lf 6641530507245635469328) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 918839889314185270) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876131) (lf 129755190755432) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 11006509092) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11409358890) (lf 11074183301)) (node (lf 1035927981061849222) (lf 112160655245336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 8855419053356566134862) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980517101) (lf 14764703752) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973579) (lf 3416479) (lf 8707836081472738623544) (lf 1140973579)) (node (lf 133602945179827) (lf 117653516222488) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610195) (lf 1004421474092253204) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443547829) (lf 7969822179145682452492) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966516703378) (lf 112163071459363) (lf 1062957271447568452) (lf 98966516703378)) (node (lf 4362543157) (lf 900815588623450158) (lf 4362543157) (lf 4362543157)) (node (lf 120410684874907) (lf 13154902084) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 8117450179329202356244) (lf 1056891) (lf 1056891))) (node (node (lf 720662262378037388) (lf 7379481334988652527632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98530627489893313900199942) (lf 9298239977124063477814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 747678904554258440) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 7969885242734605287460) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1140924423) (lf 3293523) (lf 115460666966066) (lf 1140924423)) (node (lf 10994736874783047434250) (lf 1080959575597105176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854107422429315212) (lf 122606552645640) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 1098987168514752520) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 878307490117713936) (lf 13288407110) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 8043591149838238384156) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 1004413778584485924) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896665) (lf 945832894541742092) (lf 16577896665) (lf 16577896665))) (node (node (lf 963870385950048390) (lf 927851487487967304) (lf 1062968266563715152) (lf 963870385950048390)) (node (lf 1126004372998078634) (lf 7379562419573154644020) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369885) (lf 122608700489796) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 8117540251321749930004) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 8043591143241168617488) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 1080976073640771648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 90165322481672) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 9003001990056021557284) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 118758396592166) (lf 1106053)) (node (lf 4362346513) (lf 7600959357463881646096) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874249) (lf 8043708267617806041160) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 11408850952) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3228003) (lf 129754720993336) (lf 11476885643)) (node (lf 11142328850567594852390) (lf 112162668757016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843434569) (lf 134153237331976) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679251) (lf 1098999263142838280) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 134154915053656) (lf 12013707411)) (node (lf 1098979476296319140) (lf 9298059818845317169180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 860285396771553322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 7748380189865518874644) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 819734300642705424) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 927840484922605620) (lf 1597507) (lf 1597507)) (node (lf 1585337443753328672) (lf 122609640030288) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3195139) (lf 801730898994544676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1098969576328986662) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 963849490866536464) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328513094792527882) (lf 119860458373204) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441399517284) (lf 909828284765110280) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537246859) (lf 3539313) (lf 909828286778523704) (lf 10537246859)) (node (lf 1974417) (lf 1080973869248479256) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222141603906) (lf 1004392886789505044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329415221) (lf 9002749775282748817420) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801155093) (lf 963877534721294388) (lf 1098986069003206724) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 7084360467899201519662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978131) (lf 105015306682418) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245789) (lf 8707691946493453205524) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10477894764999764770828) (lf 7379400270195359711248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 112713432342661) (lf 900819986669961270) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 747674506507681800) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 11006705700) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3244363) (lf 7969903260431649685546) (lf 1105927)) (node (lf 7046750245) (lf 1080949679992307736) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 1080981565829988436) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 891820483057057800) (lf 15906676941) (lf 15906676941))) (node (node (lf 3154239499) (lf 3359103) (lf 1098979471933636664) (lf 3154239499)) (node (lf 133603213631667) (lf 1080981565829988376) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 1004393987374891044) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896983) (lf 107761535320076) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237015) (lf 927848738507571264) (lf 972886378143219782) (lf 1237015)) (node (lf 106115288719541) (lf 1135019267961356334) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675162) (lf 1826896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 8117459186528457113620) (lf 1007727) (lf 1007727))) (node (node (lf 990878240020267148) (lf 7895990169053459496976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118211393167559) (lf 8855337977568157040698) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564549) (lf 882786895388639240) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 945846087204864036) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1677860873) (lf 3424599) (lf 129754318340146) (lf 1677860873)) (node (lf 12550758539) (lf 900818886352863256) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 122607492284424) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943791) (lf 1098989367538040840) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 107212852920344) (lf 118760812511306) (lf 44531361882121)) (node (lf 64325255864341) (lf 819740899725983772) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1004421475165995044) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 6125057704176870785044) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759285257) (lf 1080973874818842696) (lf 1098999263142838352) (lf 31337759285257)) (node (lf 532543) (lf 7896071253637961613364) (lf 532543) (lf 532543)) (node (lf 139103053766813) (lf 107764958167108) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 990873288862040084) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 918834389205827600) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 9298086860234290741312) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 90166933094408) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 6789167522324991524902) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 134151559610406) (lf 1597573)) (node (lf 12953329821) (lf 9298059812248247402512) (lf 12953329821) (lf 12953329821)) (node (lf 99135754527527676485861384) (lf 981894675970031688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 972870983906312200) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3178861) (lf 7748515317645549535288) (lf 1155085)) (node (lf 11745452175) (lf 112163071459352) (lf 11745452175) (lf 11745452175)) (node (lf 7583965257) (lf 1004392886252634124) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 6051198665889813790732) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 1080971123422527516) (lf 15838576744) (lf 12013756563)) (node (lf 1098979476296204436) (lf 981896879422521372) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603545) (lf 1004418177033715754) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250203) (lf 6789167512429386874900) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 112159849906192) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 963869282075836468) (lf 680003) (lf 680003)) (node (lf 876647) (lf 1004421478253002834) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 7969822192339821985828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 828755795293700138) (lf 2483134469)) (node (lf 1368103) (lf 8855401004873196158992) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 1080983771027472474) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177963) (lf 101162049536008) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537279629) (lf 3309941) (lf 101162049732664) (lf 10537279629)) (node (lf 32439284441139) (lf 117661435084824) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 1004400583371014164) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798452) (lf 6789167508031340363788) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83418980840616371656237074) (lf 878307492667850806) (lf 8707809066472044118084) (lf 83418980840616371656237074)) (node (lf 9076653868811560468630) (lf 819750795330633774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388745191309338) (lf 14966784056) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304224653533) (lf 9932767252) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164982626875768844) (lf 7895909104260166680592) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 918844288368394372) (lf 1080976072969682998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990851) (lf 76971182751752) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 882795692287361060) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 93465468338218) (lf 4765048839)) (node (lf 3825508361) (lf 837765192095219736) (lf 3825508361) (lf 3825508361)) (node (lf 130306960629957) (lf 1135039055815114836) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211051) (lf 972885277557686280) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956871) (lf 109964249595939) (lf 118760409858116) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 6641611578635998052380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076869) (lf 1004403882979688484) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023655) (lf 118756651761676) (lf 2023655) (lf 2023655))) (node (node (lf 5838675991) (lf 981890277923356707) (lf 990902974870585418) (lf 5838675991)) (node (lf 105565532897460) (lf 1080959575597416494) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241869909) (lf 852031) (lf 6241869909) (lf 6241869909)) (node (lf 2105591) (lf 990873288056635412) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 6715425569931664982032) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 7600959383852160712768) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 81370839941128) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1098968476817162276) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 97863514849330) (lf 79791760533807327459983364)) (node (lf 1400973) (lf 963869282075574296) (lf 1400973) (lf 1400973)) (node (lf 12322785372643846045710) (lf 1826824) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8855513644349823500462) (lf 6979977224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512712200) (lf 109964249595928) (lf 14093533264) (lf 10035389081661512712200)) (node (lf 11363716797751741415444) (lf 7379562406379015110684) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12618104419557713788998) (lf 1062972118612672548) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140753999134904) (lf 7305649324896429572116) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 84626873552489231146975240) (lf 1080977173353726030) (lf 8707836095766389784658) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 918844287226544180) (lf 1581247) (lf 1581247)) (node (lf 138553297944732) (lf 1004418178912763974) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056893) (lf 9003074038853966594068) (lf 1056893) (lf 1056893))) (node (node (lf 1826967) (lf 918836588229115920) (lf 1826967) (lf 1826967)) (node (lf 44535120453641) (lf 1135012667535818816) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161895) (lf 828753594659684360) (lf 7584161895) (lf 7584161895)) (node (lf 3457321) (lf 8707628905994274553894) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 828753596270444582) (lf 155653)) (node (lf 2214830105) (lf 7600923328666862616592) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874309) (lf 9298239982621621616704) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 945847186716147720) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033271307) (lf 3440993) (lf 107764488110136) (lf 5033271307)) (node (lf 1351821) (lf 112162400288792) (lf 1351821) (lf 1351821)) (node (lf 131405532684431) (lf 122609103093768) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242064) (lf 115455700910088) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3422724115) (lf 117660831105048) (lf 16375513168) (lf 3422724115)) (node (lf 134702322573477) (lf 8855301932278463594524) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748119) (lf 14966636582) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 8117306064141126238228) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107194376) (lf 131954482479188) (lf 1098993765584797778) (lf 84628054252200188107194376)) (node (lf 1441187619047669792) (lf 9298059832039456702516) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1827023) (lf 122609103142986) (lf 1827023) (lf 1827023)) (node (lf 2105597) (lf 7969741127546529169444) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1204363) (lf 3522875) (lf 91266445082662) (lf 1204363)) (node (lf 352291) (lf 1080976070419546128) (lf 352291) (lf 352291)) (node (lf 118760746303684) (lf 9298140907827865796680) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 97861903990792) (lf 1941613) (lf 1941613))) (node (node (lf 1206973497100812292) (lf 3342701) (lf 891813886658396216) (lf 1206973497100812292)) (node (lf 8781505959233624260750) (lf 1080969471201902616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 122604942393356) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 666609717644263436) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496403) (lf 878307492130979886) (lf 891820485338775620) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 963856087936303132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 860288695843356722) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 7748434233061047418900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1080943082922508304) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1062972122102333528) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 111062083518506) (lf 10000375941)) (node (lf 819750800901554310) (lf 819740897712504856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 1080977167783460942) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057823949) (lf 655368) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758603405) (lf 3219847) (lf 945857083797553208) (lf 13758603405)) (node (lf 92487031301390908245950482) (lf 963883575726948376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1004413777510744084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 101164465455116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 1135014320695902262) (lf 9002983993249698086980) (lf 99516339626117)) (node (lf 4362543159) (lf 9298023799943902789678) (lf 4362543159) (lf 4362543159)) (node (lf 121510733373595) (lf 1004421476508172344) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 134150351650836) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506840682645) (lf 6715398548333900709904) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834058006599) (lf 1135007169977679926) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 1062926485121237000) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 8707745998485074772004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 107764085456946) (lf 13356032135)) (node (lf 1333122668064718884) (lf 95663149137944) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 990904631520952460) (lf 105013292728328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927727) (lf 108857020432392) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 111063962566726) (lf 11745222791)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 891817740586237988) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 7748515293456293724172) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 112163608395811) (lf 115455700910160) (lf 12282159239)) (node (lf 138001260109995) (lf 8855256909476329340980) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 16376389748) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 945837292588253204) (lf 2056431) (lf 2056431))) (node (node (lf 10551816850932691550222) (lf 7600869285471334072336) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7896134315035445444742) (lf 927853686309896256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 11006148616) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 972867686445547556) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155655) (lf 3162419) (lf 8707691956389057855526) (lf 155655)) (node (lf 2214797329) (lf 8855301925681393827856) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 1080976074177642568) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 1062940778772611080) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3539297) (lf 118759604551736) (lf 13624254603)) (node (lf 129753781928076) (lf 1135007169977434136) (lf 129753781928076) (lf 129753781928076)) (node (lf 1071978770998018190) (lf 122610311200776) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17248952557) (lf 1062968266563715080) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 120960775323736) (lf 5570453523)) (node (lf 134702591025301) (lf 900805693018800156) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 1004421475300212774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 91269397528596) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 702640708586242064) (lf 1098999263142936668) (lf 3959660571)) (node (lf 17248559289) (lf 981896881033134132) (lf 17248559289) (lf 17248559289)) (node (lf 6241787937) (lf 111063493050442) (lf 6241787937) (lf 6241787937)) (node (lf 2105537) (lf 7969759141945038684196) (lf 2105537) (lf 2105537)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 9002983976757023670310) (lf 7158066364012550996100)) (node (lf 1400995) (lf 8043708236831480463376) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 981897982155374670) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 12348489736) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720907) (lf 3457393) (lf 7748542339243313807416) (lf 86321394720907)) (node (lf 16174669969) (lf 109956800512024) (lf 16174669969) (lf 16174669969)) (node (lf 50033483997203) (lf 122604942589964) (lf 50033483997203) (lf 50033483997203)) (node (lf 9224480056519836713138) (lf 7748371178268217606156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 878301994975412276) (lf 972885277557784644) (lf 29139004497941)) (node (lf 101717107859607) (lf 8855419025868775440412) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376776) (lf 909832140035276850) (lf 14564376776) (lf 14564376776)) (node (lf 14020102025499227553884) (lf 828743700665794580) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 18143888187405) (lf 6715317483540607893520) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 7600923349557583544374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1099008066416705644) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 115459727441956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 134151828045866) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 927827290380009496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177933) (lf 851976) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973575) (lf 3473789) (lf 990893080071340088) (lf 1140973575)) (node (lf 102816485367955) (lf 119852807913496) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972369429) (lf 1004423673115541524) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 8117396131735627300876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966046916740) (lf 112163072270400) (lf 1098986069003403332) (lf 98966046916740)) (node (lf 35737953542169) (lf 927853685101936686) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855771) (lf 14966882372) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 882786897804951572) (lf 1056887) (lf 1056887))) (node (node (lf 8117288054694580748428) (lf 918829991159250960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 7600923351756606799930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 801722100888010760) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 891802893152731172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677795335) (lf 3391829) (lf 118759201898546) (lf 1677795335)) (node (lf 10994736881380117200906) (lf 1135002771930857496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970472097415308) (lf 122606686879752) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 111056043720712) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 900799095143686160) (lf 129755660517446) (lf 1187857)) (node (lf 64324987412501) (lf 8855247889082935050268) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 105014366961700) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896633) (lf 9002956940865608237068) (lf 16577896633) (lf 16577896633))) (node (node (lf 13745439023113) (lf 109964249694280) (lf 1098997064119550032) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 918839889179967540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718556701) (lf 1004418178778546244) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 972858890352525332) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 8855247882485865283600) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 1135019269169315904) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 945846087204503560) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1062939679261524004) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 120957419880486) (lf 1138821)) (node (lf 270353) (lf 900799095949033488) (lf 270353) (lf 270353)) (node (lf 57730333745161) (lf 8855365006862502707272) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 882798990016725000) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3309923) (lf 134152767569976) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 927843783054671896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965263) (lf 134155384815624) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 129749620686856) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 107212853379100) (lf 14764802140) (lf 14161191059)) (node (lf 1098979476296319124) (lf 927853683893977116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 14966669354) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 8117315071340380995604) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 837748699420622864) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 8043708256622689763380) (lf 565315) (lf 565315)) (node (lf 1585337443753263136) (lf 122610042732624) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3219847) (lf 801730900605157412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 97867943788586) (lf 2483101701)) (node (lf 12148056197) (lf 981863889644453904) (lf 12148056197) (lf 12148056197)) (node (lf 12175328519691862294538) (lf 131955086458964) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441600868452) (lf 101160438923272) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 86321394720901) (lf 3178869) (lf 945857082321141816) (lf 86321394720901)) (node (lf 16174817425) (lf 1135017065582231576) (lf 16174817425) (lf 16174817425)) (node (lf 102158438002440724053245970) (lf 1004393986301149204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329300533) (lf 6789149493632830849036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801187861) (lf 981891933230809140) (lf 7969939303522319876164) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 7379508373079091216430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 1098983324385181746) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067180253) (lf 9002839851673342902292) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 918820095554453520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907571875973) (lf 8855337975369133785142) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 828739301008310280) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 129753378816036) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 945849385739747370) (lf 1543577607)) (node (lf 3825524745) (lf 1134992876326060056) (lf 3825524745) (lf 3825524745)) (node (lf 130306960629963) (lf 1135024762163740756) (lf 130306960629963) (lf 130306960629963)) (node (lf 16980484301) (lf 909834881834975240) (lf 16980484301) (lf 16980484301))) (node (node (lf 3154239495) (lf 3383707) (lf 108864805060676) (lf 3154239495)) (node (lf 133603213598867) (lf 1080983764853276696) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 860280998322323492) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 108861046964236) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910035) (lf 105558753935395) (lf 1098987168515031110) (lf 1677910035)) (node (lf 12416639157) (lf 927837186387722286) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 14966997074) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 7969903248337021779988) (lf 974959) (lf 974959))) (node (node (lf 990879889489035404) (lf 8043564121643404345360) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127007486189767) (lf 981886979388637242) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852564517) (lf 81369229328392) (lf 7852564517) (lf 7852564517)) (node (lf 3473689) (lf 972867685371740196) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 134152364916786) (lf 40133852274697)) (node (lf 15772115115) (lf 112162266054680) (lf 15772115115) (lf 15772115115)) (node (lf 61028331806791) (lf 105015708942344) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 115454224498696) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389073414974177288) (lf 95660598911000) (lf 13556842570) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 8855256896282189807644) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 1004423674189283364) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443449529) (lf 6789140490831622602772) (lf 16443449529) (lf 16443449529))) (node (node (lf 48929945329673) (lf 13690896419) (lf 129749620686928) (lf 48929945329673)) (node (lf 516155) (lf 8043645206227906461748) (lf 516155) (lf 516155)) (node (lf 139103053652125) (lf 1099000917779185732) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445859000902036996286) (lf 8707854076080038838292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 819734302656217104) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 963875879145603136) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1062939679260966920) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 93469628776486) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 7453367402570055188518) (lf 1138823)) (node (lf 12953329809) (lf 927853683088670736) (lf 12953329809) (lf 12953329809)) (node (lf 119310502125765) (lf 1080973869248577608) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 93465468026888) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559947) (lf 3195245) (lf 7969876246530466807864) (lf 15944059559947)) (node (lf 16040452267) (lf 927847081589604376) (lf 16040452267) (lf 16040452267)) (node (lf 5436416017) (lf 1004400582834143244) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 6789068428839538032652) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 16375513192) (lf 14161240211)) (node (lf 1499191) (lf 1080976071224852508) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 1004421475568648234) (lf 5973401673) (lf 5973401673)) (node (lf 16846250171) (lf 93468420816916) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 927820693310210064) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 981883680853753908) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1004423677276291154) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 8117396144929766834212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 7969822195638356869162) (lf 4630618117)) (node (lf 3691372583) (lf 8855419019271705673744) (lf 3691372583) (lf 3691372583)) (node (lf 129207314784459) (lf 1135026966556016730) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104127639757) (lf 1062950674377408520) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479126669) (lf 3342709) (lf 1062950674377605176) (lf 112710479126669)) (node (lf 32439150206995) (lf 119860458373144) (lf 32439150206995) (lf 32439150206995)) (node (lf 1089990970954113218) (lf 12819005460) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724904574675183108148) (lf 93467883945996) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840614172431630340) (lf 900827140072210486) (lf 9002956971651933814852) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 837765193840148526) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1004411580903374904) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 118757188632596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 8043483056850111528976) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 1135019268498227254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 945832893064773640) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 7748515306650433257508) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 1098971775352045610) (lf 11208351879)) (node (lf 7046897701) (lf 864786790262095896) (lf 7046897701) (lf 7046897701)) (node (lf 121509793800333) (lf 9298239994716249522262) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 990899676335603720) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 107212047581200) (lf 120959433146436) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 7084333436405832597532) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672078421) (lf 12819136548) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023639) (lf 120955675049996) (lf 2023639) (lf 2023639))) (node (node (lf 5838659603) (lf 981890277923381312) (lf 972888577166475338) (lf 5838659603)) (node (lf 1531963) (lf 1135002771931168814) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 1564776) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 81370840432660) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 6862999522521609830416) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 900825484228100160) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 1098959680723648520) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 8117513238520078680100) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3539291) (lf 8707809056576439468082) (lf 1138699)) (node (lf 1941675) (lf 1080962874132037656) (lf 1941675) (lf 1941675)) (node (lf 12322920481182758551566) (lf 107764957872136) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 129749620490248) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 13691543576) (lf 14496235600) (lf 9731956877)) (node (lf 101716973740197) (lf 918839887569354780) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617969311018801217558) (lf 1098983323445657636) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1153056760913395896) (lf 7453223277486374420500) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 84628054144109948558278664) (lf 117660831105108) (lf 9002984000946279481426) (lf 84628054144109948558278664)) (node (lf 1564859) (lf 7600959377255090946100) (lf 1564859) (lf 1564859)) (node (lf 1135028616763637916) (lf 1004421477447696454) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067521) (lf 6567788577942053109796) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 837748701165731856) (lf 1564815) (lf 1564815)) (node (lf 57730333745223) (lf 8855401031261475225664) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274569) (lf 11140382728) (lf 7047274569) (lf 7047274569)) (node (lf 3506473) (lf 97867675353126) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 286725) (lf 3408175) (lf 7969822193439333613606) (lf 286725)) (node (lf 2214830097) (lf 864770298930003984) (lf 2214830097) (lf 2214830097)) (node (lf 44535120437257) (lf 927853686846767176) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 972868784883023880) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3473761) (lf 111063023042616) (lf 5033517067)) (node (lf 1941669) (lf 927841584031383576) (lf 1941669) (lf 1941669)) (node (lf 1071978770998051014) (lf 14965932040) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323209296) (lf 1062964968028782600) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5570207763) (lf 131954482479128) (lf 120960372670546) (lf 5570207763)) (node (lf 134702322573461) (lf 9298023790048298139676) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 1004410480183771174) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 738671709728833556) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 138551552344148) (lf 9003002018643323879512) (lf 1269787)) (node (lf 11806492703664705568800) (lf 927853685504589876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6241853521) (lf 1004418179181199434) (lf 6241853521) (lf 6241853521)) (node (lf 17249050865) (lf 747687705076613156) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3350935) (lf 945847188192903206) (lf 1597579)) (node (lf 417827) (lf 1135019265948090384) (lf 417827) (lf 417827)) (node (lf 14497161414) (lf 9298239987019668127816) (lf 14497161414) (lf 14497161414)) (node (lf 68727060930667) (lf 97863514603528) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206980094371930122) (lf 3285391) (lf 7969885253729721565240) (lf 1206980094371930122)) (node (lf 1581231) (lf 1135012667535654936) (lf 1581231) (lf 1581231)) (node (lf 50033618231379) (lf 1004418175020449804) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731))) (node (node (lf 46730922074131) (lf 900815587818102830) (lf 9002902928456405270596) (lf 46730922074131)) (node (lf 101717107957927) (lf 981870486714220572) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 14966734898) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852675792889672658419804) (lf 801722104512135188) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 1134986279256260624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910847266882) (lf 918836590779252790) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990885) (lf 1062972122370768988) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 108862657576996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11409162282) (lf 11074117765)) (node (lf 1035927981531652258) (lf 864776894657298456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 1135020364117213262) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177957) (lf 14093533192) (lf 16175177957) (lf 16175177957))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 8117540271112959230008) (lf 7526974222789667537028)) (node (lf 102816619602099) (lf 1080977167783411736) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076883) (lf 122605479264276) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980549861) (lf 7231952416195958210572) (lf 16980549861) (lf 16980549861))) (node (node (lf 810733704834072708) (lf 878307492936286266) (lf 990899677141106756) (lf 810733704834072708)) (node (lf 35737953558553) (lf 918844286823890990) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139035) (lf 1004423675531460664) (lf 138003542139035) (lf 138003542139035)) (node (lf 1139548161054703836) (lf 7748515297854340235284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506840682637) (lf 6862972500923845558288) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834057990151) (lf 8855401025763917086774) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852597349) (lf 1098955282677071880) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 9002893903664964468772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 891803995751956615) (lf 3162451) (lf 111062620389426) (lf 891803995751956615)) (node (lf 1333122668064718856) (lf 963865983540641816) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1062962225558880396) (lf 122605478772744) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 972886377069330440) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 864770297587589136) (lf 13288210502) (lf 13892706439)) (node (lf 64325255864371) (lf 918833290499489820) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 1004411579561197604) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 9002893890470824935436) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 112163609141320) (lf 1098993765584617552) (lf 14429642887)) (node (lf 138001260109979) (lf 7379535397975390371892) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 1004411581708681284) (lf 8389369941) (lf 8389369941)) (node (lf 2056415) (lf 8707809040083765051412) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 810727103401459728) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 112163071623232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 882795691481792520) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 9002983975657512042532) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3309875) (lf 107763280150566) (lf 155659)) (node (lf 4362346521) (lf 9298023783451228373008) (lf 4362346521) (lf 4362346521)) (node (lf 57730333810761) (lf 1135019269706186824) (lf 57730333810761) (lf 57730333810761)) (node (lf 7181262891) (lf 1098969576328445960) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3162467) (lf 120958627840056) (lf 11476787339)) (node (lf 1433647) (lf 864793387331960856) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 12818645000) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 1098997064119549960) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 864776894657355804) (lf 14496366680) (lf 10134659219)) (node (lf 134702322458773) (lf 8043681221830785957916) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1004423674323501094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 7231871355800711905300) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 783705503086870544) (lf 9003074078436385194076) (lf 6107144219)) (node (lf 17248559265) (lf 1080976072835465268) (lf 17248559265) (lf 17248559265)) (node (lf 1585337443753328720) (lf 1062972121162809418) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3162371) (lf 9002776810074652622884) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3473729) (lf 990883184466690086) (lf 1089541)) (node (lf 1466531) (lf 8855364976076177129488) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 1080977173957705806) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639371844329750628) (lf 882806686598234120) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731940491) (lf 3482023) (lf 7969903268128231079992) (lf 9731940491)) (node (lf 1581201) (lf 963880277192015896) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 1099000914021089292) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 8117306059743079727116) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 878307492533633076) (lf 990899676335702084) (lf 46731190542357)) (node (lf 135802102669479) (lf 9298140883638609985564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 945860937054306354) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824900700) (lf 8117396136133673811988) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 51129505521677) (lf 6862891436130552741904) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940565910645915652) (lf 864791189650931766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 666609712007053320) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 118758262374436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 882798990822244394) (lf 13221798021)) (node (lf 3825524773) (lf 85767544340504) (lf 3825524773) (lf 3825524773)) (node (lf 121509793849541) (lf 9298239990318203011150) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590605) (lf 15838576648) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154255887) (lf 3506557) (lf 9003002001051137835064) (lf 3154255887)) (node (lf 133603213615283) (lf 131948912214040) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995625029) (lf 1062972117538930708) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980596) (lf 828739304229896204) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810733704834072708) (lf 112163071483968) (lf 9003074065242245660740) (lf 810733704834072708)) (node (lf 3825639449) (lf 112161863663662) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675210) (lf 14966898758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 8707745989688981749780) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084564) (lf 7600842263873569800208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821732469624815622) (lf 8855301948771138011194) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 828743699054886920) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 7969903257133114802212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1140924421) (lf 3424597) (lf 120958225186866) (lf 1140924421)) (node (lf 12550791339) (lf 819754091852234776) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 122606955347976) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 945866977925742600) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 900827137522073616) (lf 134153707094086) (lf 9346855575561)) (node (lf 31339638464533) (lf 9297969746852769595420) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 122606553006116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577667257) (lf 990868890815528972) (lf 16577667257) (lf 16577667257))) (node (node (lf 48929945346069) (lf 963880284506996808) (lf 120953259130960) (lf 48929945346069)) (node (lf 1126004372998013082) (lf 7600923348458071916596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766861) (lf 1004421477313478724) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023615) (lf 8707836061681529323540) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 9297969740255699828752) (lf 1826977) (lf 1826977)) (node (lf 44535120453701) (lf 927847081992372288) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 972867685371379720) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 1098968476817358884) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 11140923430) (lf 1204357)) (node (lf 532513) (lf 7896107262643771342864) (lf 532513) (lf 532513)) (node (lf 99135164195684672269221896) (lf 9298086864632337252424) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 93463857414152) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3342691) (lf 7305793459875714990136) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 102260219002904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465169) (lf 1004384090159480844) (lf 5436465169) (lf 5436465169)) (node (lf 7986896947) (lf 134148204068872) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 129757136912476) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 112160655704092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 1004410480452206634) (lf 5973401685) (lf 5973401685)) (node (lf 16846315739) (lf 747678908983590932) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 864770297587499024) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 8855364995867386429492) (lf 581699) (lf 581699)) (node (lf 1585337443484827680) (lf 122610311200848) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3227907) (lf 101166076067876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 101166478721066) (lf 4630585349)) (node (lf 15369412773) (lf 1080943082922999824) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 138552156323924) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091627) (lf 972878680487821320) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940485) (lf 3228021) (lf 972878680488017976) (lf 9731940485)) (node (lf 131954281660560) (lf 113263388508184) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020455122562727954) (lf 1004396185324437524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 747674510937079820) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83417800140907063963435012) (lf 1135014320561684532) (lf 8117513256112264724548) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 810743596075876398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374922) (lf 1099000916571226162) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304224719085) (lf 107762072190996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164982626875818004) (lf 7600761199080276983824) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125907840311429) (lf 112162400534582) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 9395339272) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 134151425392676) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 972870983906623530) (lf 2617319431)) (node (lf 7046897703) (lf 810743593928343576) (lf 7046897703) (lf 7046897703)) (node (lf 121509793849485) (lf 1080983764853276756) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007368016167116) (lf 107757508788232) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301985295) (lf 3506559) (lf 13153992772) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 1135026961187029016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 1004396186398179364) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 111060070252556) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910023) (lf 107215269298240) (lf 945866977925791818) (lf 1677910023)) (node (lf 12953526455) (lf 963865983540953134) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 14497079384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889000144529899582) (lf 945837291111841812) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 270363) (lf 8855220860888101011472) (lf 270363) (lf 270363)) (node (lf 113812943986823) (lf 1080966172667183162) (lf 113812943986823) (lf 113812943986823)) (node (lf 6778560549) (lf 945837291111350280) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 990882084149657636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899086345) (lf 3391835) (lf 882803390479368242) (lf 4899086345)) (node (lf 8633913991695749628042) (lf 927840484519739416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523106831) (lf 122607894986760) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 118753162035208) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728588) (lf 105557411520536) (lf 129755928952906) (lf 10035389081661512728588)) (node (lf 11363446580124630417428) (lf 837755298235498524) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 65426781003847) (lf 105014367158308) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248755897) (lf 90169885884436) (lf 17248755897) (lf 17248755897))) (node (node (lf 48932092846101) (lf 13691543636) (lf 134148204068944) (lf 48932092846101)) (node (lf 516151) (lf 8855301945472603127860) (lf 516151) (lf 516151)) (node (lf 138553297944780) (lf 1004413780866187334) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105473) (lf 9003001981259928535060) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 8855256889685120040976) (lf 1826971) (lf 1826971)) (node (lf 48933703852103) (lf 981890277923520576) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1098968476816801800) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 7231889380094826070054) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7748515307749944885286) (lf 1204359)) (node (lf 105563922071696) (lf 112159850397712) (lf 105563922071696) (lf 105563922071696)) (node (lf 118760746303684) (lf 1135017065582329928) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250155) (lf 1062942977795899400) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559941) (lf 3244397) (lf 8117450199120411656248) (lf 15944059559941)) (node (lf 11745419407) (lf 105558753935384) (lf 11745419407) (lf 11745419407)) (node (lf 62127843385361) (lf 1004403881369075724) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662547) (lf 81373255860236) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 878300895061114926) (lf 134156257230956) (lf 14161436819)) (node (lf 31339772796967) (lf 1135019266753396764) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 1004423674591936554) (lf 5973401625) (lf 5973401625)) (node (lf 16846119099) (lf 9002776801278559600660) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 79170474541072) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1080962874132299828) (lf 1630403) (lf 1630403)) (node (lf 942115) (lf 1062972121699680338) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 828752498369429540) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 828755796904312874) (lf 2483200005)) (node (lf 100617059360903) (lf 9298140877041540218896) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 1135039061183922288) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980484331) (lf 13153894408) (lf 16980484331) (lf 16980484331))) (node (node (lf 13758505101) (lf 3252619) (lf 1098979471933440056) (lf 13758505101)) (node (lf 63225878454323) (lf 131955086458904) (lf 63225878454323) (lf 63225878454323)) (node (lf 981902380672499858) (lf 14966489108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676543674628493180980) (lf 97865930522636) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 107214598209590) (lf 8117540277710028996676) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 918839888777314350) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139091) (lf 1004413779926663224) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 120956211920916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 8855139796094808195088) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 963870381587464246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1597603) (lf 972854491231649800) (lf 1597603) (lf 1597603)) (node (lf 3490065) (lf 7969876235535350530084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 945849387216158762) (lf 13355835527)) (node (lf 7046733833) (lf 900815587817930776) (lf 7046733833) (lf 7046733833)) (node (lf 130305886822541) (lf 9298239996915272777818) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 107759119400968) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 878287698908119056) (lf 13154189380) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 918829991964557340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076821) (lf 14966620196) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023607) (lf 9396092940) (lf 2023607) (lf 2023607))) (node (node (lf 5838921751) (lf 981891934036115520) (lf 9003002010946742485066) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 7084369478396991160372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869853) (lf 1826920) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 1098959680724140052) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 7084360451406527102992) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 8043681241621995257920) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 747687700647411720) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 945846088681275428) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006739467) (lf 3318163) (lf 9002956961756329164850) (lf 1006739467)) (node (lf 11476967565) (lf 1135006070465789976) (lf 11476967565) (lf 11476967565)) (node (lf 12322920481182758518798) (lf 122608700391432) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856946281) (lf 134148203872264) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715085) (lf 113262784528408) (lf 14764703824) (lf 10805715085)) (node (lf 101716973740181) (lf 7600923335263932383260) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788950) (lf 1099000915631702052) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 135256306548920) (lf 738671708118220820) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 84628054252200188107210772) (lf 119859854393428) (lf 990907373722501202) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 900818887158333492) (lf 1564855) (lf 1564855)) (node (lf 138553297830044) (lf 1004423676470984774) (lf 138553297830044) (lf 138553297830044)) (node (lf 1056881) (lf 6789149506826970382372) (lf 1056881) (lf 1056881))) (node (node (lf 1826959) (lf 8855274904083629555728) (lf 1826959) (lf 1826959)) (node (lf 48933166964745) (lf 9298122889031309770816) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161893) (lf 882796790993436680) (lf 7584161893) (lf 7584161893)) (node (lf 3162411) (lf 8707664934791293583398) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p34659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea654c8349175113061d184c09e1f3c3c78984ed203d3c3e26c84d51e1d4bb610492eb831a06da974c4d9226d4b9e27684d922714b9610592e3911a06dc3eec8350fb94b1e10b92c6a5c3064c38692df894e14e296ec66b0cd2170296dc20b0ad2164a96cc0bb03a54b5e5fc8bfd094e300296acdd11b6e06c472552d39ea24514266913ca5a33ddc8a484d723014b3e1ca8041027a4a4c1d644c18d561302966c1970166072a965c7870c961d02814c5830dca0f642884f199e3240a426b9022a59333446d084d71ae9442e7a2910b09ae438a260c11f09814b1e3c1859324620e22962c3a10c421702961c5b10046092a8fdc04923f50db61be836ca583183404185a104d6225c401c82710050f0622783c0a57f013c1e052bd822a130a95dc5810b0612f295cc5f50be21dd2162c22705894ade1d1811509814ad638a836c87231e241c84a8387461302454ca83068a2a623d4c87f0f5120164548804a567033c14b436f86fa0dba958c37d0e2a0dba957c19903a14ab6953826c8ce719dc33985c087530e541d4426d844a020c1365153a2a645042009122a2a710341fa9152a55710342e483aca5531834112808324fa09b4953d1d50f594a960258146a5471d8c3ac8700a5431de439548018732183c400929aa53f00f494c529d86fa1a74350836aa5370894043826ca533173c1d752978b9e18341ca8225010600f413687ff075d20fe43f883ea52b17840278238a3df041c01f82f509b247d48f7813c8f9721fc3e5529390821f3641387cc9d273a0c74984d51cb94a4694884eb09a63a22948ce8309b23a4a947c5ad0b5e1c828dbc5f7236d4a3609a81b68ed31da43b2876304820cec0fc82a4a5171da43b2824305494a263c48744a50f19841bc80cf05294a163be8386a5071dfc25085948e93031405d80b30e920174016526d84520c3c9365281872a173c1d5527f850a3b4a93ec083113d49ee8ea87eaa4f320343e15277a48e1e143ba5275873e16142c183eaa4e705d4272813ca4e3021c135480d91862032937c229061249b60258238a4d7037c08052698b821b0432b44c5823e1312191c3770645499e01b83ab00f61e9441c52658a2e147c55c519386e6464a931c037075549861cf805f01d20faa124c22b00ca0a84124525f864e46da92ec5170a3e2b4292dc08d088d49660cd8197088d495e2c191bf005a065410052558942125450e525386e61dfc917923b24a320a4927c8d5100949360f681fd0201492e441924991961f62923c7110e1e1702922c22b0491490e0468448a36f08ac8db524186f60e4291fc7130ae61d1291ec6610d0d48ee330823d052d122e2c280e9091548e6046844aa46f15cc3a35235842e464c919c595246320c4444c88b111148be1bb8345232548b6386819306bd48ae1be871d0cd21dd2914c04d07790756355811f05b5074e0e981e703a9484e2d092130c65489e17684ed020a04fa912c35106922eaa911c7ed0f4b23143d2457d835214bc391857ca44311c485b47038e2a1dd237fc7030eb61bfa90fc7870e7d487690087eea4371c943408630a4331c94319489f806203cc052479990761a043cc889f0c5d485e34085e70c5e48562d092139136230c44752118e4a13ac35f4233844200ec119520f8d024836305862ea41718343175209875618cc903c83b240322fc44f47ffa4021ffa902c6e902d20cda901c2210465213e4279201918620da8ffc5d3008213b41d751fd8b76169c8fdc45d078147e6354871f05b947de26c8107027d47d62ea82f5046547ce37481690a1d47c610581e50b261f7c46a8880a3df1fc43e4c8a70f9147b642788c30f5947ae02483bca3cb06c405541518e26154a0a5c151002e052a31ac3a123c918c631a85990c6147a68f08146a3cf182c31951e58c42025c22451e39e8a0c2c79551df8e3a0daa003c007000a477a8f0c111021e08028e7c80d118622d2245c6790915466e2c28679091d0eee1ce83ba8e9306f40e180b30402043c8cd47478e8e1d643a4519b8456031c01681bd0386466a8d8c22f060e46c2004c0090006473a8efc695058947762c2848a909321fc42451c9a3921ffa454c8d51151476e461884e90870e741e047918f22210a8ecc1130299475e1ce85e10781471e1ce91c6a3ab230c3ff51d3908a2142434c00700061834135479b8f3621a2000c009000247462f383cc9133116c1e047958f2a2262422c7951089473e3058432877f0e741df480188661e7e3cf8800a39b18cc8e5c84f2393230c44d51c78bba0f028e2c2851dbd2156089814e8f3f1e7c42a51c381f6470644387bd915e1ef28dfc16302ce00b28dec16502c200b28ddc7130336154a8dcc0cf01f146de032824a87130dcc1c451b5811e0a6c13b51b385fe044c16d509ba366131c26d909aa367427426790c0a363044c35082daa35f07a40f881d0a35b065c0cd844aa35741a484482e7220946960f581f303a1399e1f9840d0812399a8d1d1a5234546a6844906905c63eaa8d3cebf1d560bac77151a5a34a3edc1719074a34b0b9c1788f90a3473e5c83182eb2129468684886812125467e2508a10a33b01748cdc061040146560249194a33301140a751978992136c7b14dafa32e36bc01880351d3536be8cb8dc9007636ba8cbc033007200fc6d8519588a60f028c9c217070d) (ReplayFast.packedGroup 6 0x15ac3bd820b1102220c40e9249114e0d841af81b703721cb439592110106183434a81050c5e226c8ea880d111e09ac16286d50cca224a9afc4a124654cb632f932ca6bb10ac234535b808a031a3f0d2490fc11f763ee88d0a6b3064c3868360a6af064c29d52d3a5a616529aac66f0d1d4d4e2ed83b8a6a3056c0c1534f8efa0e229a6c19b0aa94d2e32f847ca69317dc1f4534783e604029a2c18f0aca4d0e383853aa683034432f80f904be1a1a99fc4370aa94cf621b848aa677069438f8554a6730f4c244474f825e06da344c3d3091a1dac28846838d121d3c34153378416165299ac78107114cce3df8830a6631e0c1c4532fa49606e2919c78324660e22996c0d108f94cae4568686a653195405f846ca64f1c4c2aa48b3906622ca992c78f106d1f4692487d0a6474c6c2cb53218fae20c298fc18f0e0e4b7a98ec5952637222445853198cce0a5a98bc0f90f821a1a3cdc79b10794c563838538a607164c969c72d2583229c44152b3a5064aae8e080f8a53302f40e65285907e1f9a939c46d08ce10dc2bd52718f3a1f9a8e1c4a123864a0a0f2c1e511291f063e088b2a4d319b424652678ba64b3a931c66d0d1d48d61e98510a45f034407c52278ef615ac2c94825904a223290cc11f0d560b720a7c013003e053a908c72b0b9a1cb23a4c0450e91482611292c0a3eb176493451ef872a48228f2c39524cd47465d492d2a37300cc93948d98072479246bc5cd242123562e6921886e70dcc91a48d386fa4c0a465c03725552006043880087830e841e048c986f24aca462c3732509230e11091ee91830e5494c48bf872a498a45cc60f24e122be1cb91d0911700fc8fa487f8f0648ba43dc041244d0a561bc829484d708941354835842646e21e7c397079d0c961bb8324852f0de414b429186f20a42219c39908650c861bb832085270de4149438786e60e1a1c2c37307090eae1ca83aa874f0e541d343af872a0eba25ac39b09690f2e1cb83ca879b0e5c1e643d1872e0f42259c39b09651f8e41a87e2906720d44194825906a209240dc83510351f0641a87c083cb222c0f247db91161f6a42ec88b10b9209e445887a8f7f222c3df47d791161f5a008c82700211fd641387f48f6f209c3db47ab904e1eaa3cec87f0f39219643f88648f6b21fc3da486b90fe21aa456c8af1159216e457885a909b22bc4264809915e20223fdc8af0ff521be460886e902323044084873918221ca425c8c11095229e46588c890ef232c43b486d919621b240fc8cb103d224e46a88928f4323543d0487591aa21d242cc8d510b1207646a881c902b235440a4897914e22e2431c8bf10c5214e45f88528f6322fc3d84861918a2182447c8c3111d1e3e461878e90cf230c433475791b21d5a44ac8d70ead224e46987568b43224c2d0489191221682447c88f0b411fa644b85a08fcf22542d041e58fce07923f2c7e503c91f8e3f481e48fbf1f8c0f247a18fbe0792008c7a100211e763ce80108f2f1e5c00847938f2600423c7c78f00211f6610585951106232c3ec818d036e2324384872b1102235440e82ed06bd4c4e026884286bf0dd41af436186ea0d8221ac399086910c61cc8430896f0e6c25b519789c6465a44cc39d11314bc610b92f082a316040a8439186f60e428fdc39d23f54afe1ce92bea58b08b496252b586fa4ad295ec3a32579497e2fb925ea5070854941529b8f06464a945c60f25350396072928aa4b30e8492c525b8742496a262c6ab098948e61d09238a3ff0e548ff52f58ba208ca8fcc22f23f148b61ba922ca4870e8492151fd809247f2914c39d245147ae1ce91eaa3bf0df48ef51bb8ae646ea152c381054908e61148238891f16142475195874246521dec39d0779153e2c0854e87730e741dc444d87421132223c3a1088d11161d08444a36708bc8d944898b0a1222243c585090d12362c2848c866b0dfc19a433986fe0ce219dc37f067512f61d184bc86e30df41b8436b86fa0daa1b4c37d06d1092e115824a848f08ac123424d845609328dac22d23690b5e11782d685b708bc16d44bf874612fa122c22b04890fa61cf83e88a27160c28945118b061442287c5830a1d0cce1bf8332866f0dfc19b42df845e0b7a16cc22f05b10b7611782dc84ef08b413b43eb873e0faa1f3c39f07cd0f8e1cf83e287cb0e7c1f2444987421122225c3a10895130e1d184c28a17160c285450d8b0614322abc5810aad154e2c085528aa316042a845558b0215528d6c3a123594b0e1cf92f4a5770e8c95d45bf8b7e4b0a936c5df24d94a561149294a3e7160c8f941d5845e0752902c37f24094c4602691c6a4f304141629279027d4c3e0bf930d910a1f4e46087d2a61746dc21242498bee09223f0c7e103c94c2602083aca60f04fc982d29307591fe646087f8902f230440b51cfa39e0b12981c26f06d14c060cc81caa5ff091412380130b4608e2967c6bd075a20fc45d4f19820a4b3a787cf0f1e311fde92787f6a5fb072c0cd8576a5f71f2c45d52f98bea1bea44cc5db11314bde31b86430b814bd603285f707d5038607280e100590eb61ca83aca5e716c40119244a5e31e0c2c952ef8f0614942b4812f25b6492c976501fa5ba1a3a5d4cba9099613942708f4697532ea426c84d51e912ea67b084ed226922a65d4835111513c4e38985730e85)) (q (ReplayFast.packedGroup 6 0x531c69082c129a6528c115837f0702091c97f94bb0b4632e463e8c7518e2320493794d518ca324c0208cbc9973352c1c0837f04564bfc69082c129a6528c6408037197232f46898d389a4b21243f34d13a9aa358a65ecd1305c21a5496784ed1979344e1848d38997300dca5182c119020e541be838106fe091c2d68245003a09dc2f285af0b46007c02994bb1a42534c6958d251a2649bca6a8225197234d427683ad106e1e441e683cf08de13cc2248d2d0c1e021c447878f096234ba690c2c104c231e23ffc7ff07550b0616082871b550b06a698d7304f23484a518d81191e0fd402c803706fe0e041228247297600742d685e51a660b046c6844908de0f343c882c2a9ab08ac1bf838106164bfaa69cd5d0b92352aa68c5ad0cad533e20688bea99b04343c74805a8ba201446454cb80260532a64c4ed1e31531ea608cdca98b00f41d5818928f9530e009801f029953066ae825f18f152ee1be837f070252ec12254bf8fe652f641f83aaa977007c16f85af048d52e616c82d70b5e007c1264c8187e610346404ba781060292161c83707550b063068395044e0df41bf8087075620dc447878f05860b045d354b78c42025c13b54a79a060dfc1c094a70b46091aa5ac60d111d52ce00983bca963183c21954af802e210aa56c0131085529ea538d02a957041417694a9a9224bec8dc54918b8e0bb4a484793908a1e4aa48c695292134be5418d2ea94f0dfc1c08843294b004c12254a386fe0e04a50c5f700ca0932a4fc6152471527600e80c6a8cf0ebca338840a9371fac3f987ef23b61ed49008433014a126431754998d0218baa4bc0870c1e10d2a4ac085113d524e04280a8a923139435e548f8bba47ea3ebc7d702fd523622f8842a917047c35582dea913185432b54878092210aa42c8970d7918b6900862ca907117c1de54818fe61ed4052547f827a4bec35e547d810602a2136c60d04d951ee3d887eea33307248cc54798802179ca3bc059079d51d628192b6a8e71a6408684b4a8e304540a6546f8d7a225c3f8546d802e08e2a35c6950d7951a635e88bd28cf1fd49015465868a2dc2a31c69f257951861bd835aa8bf177c11c545d8cc21a12a2dc3750e12224aa00c1eb03e6500260acc15094212545094c159432125c60a54598976144a352c6a90d491cb6384872ca8af3cb485f82f51f3151562ee91eaa8a7198424f8686a8a302440448466a80b085406894050b2d513e05e821903a151360d2871f0aa54fde3bd93f6a75f084403a849d275d512e06c80db005951269998386a88f0634384835ea88b19543a254438ef615742ca54418f0650fa9e1c215092e4f0aa1fc215093a165aa1ec6d702be0c92a1dc65f0d0950e624d8491164550de24a8b10a65f4cbc2c9543582d2144a9bbc21126ed50ce2ae8a54a8631c1c969542f8422060a08cc11d02320802a16c603083150ae560856b14952ee60ac815b177150a6107877d069a0e1aa13c37d03320802a12c19906dd508e0cd843d0aa94ee603a93b8a843159c29292c6a83f19e4074848ca83b01340a6481f903e20aa998c21726614d5e3869356a837066495a54198ef2085425085672741505e10384a10efe15a49d05415a38203da0b7c21501f21ee43de87a1110e05bc2cb5409a812067c16b541385060dbaa04c1d528120b62a08c1dd02f5503e0968205036d50363eb8818a7db4fb40db540b85ba47e43558552a8131aa42a954078ec647e419b540588fa216e42d8886a807077c1af5401818a072a9ffc2bb24594ff615d835ea7eb057c9fa53fb82260b5a9fcc1690a214fde2c992c1a5821caa9fac3750dae0aec191881b90361d5a969c77b25a54fce1d183a10aa14fc60cc81ce8fa31f440d9485f8fc6217a9f7c55503e647729f6c7db10451f7e3e987de8fb315ac3ec53eb83e615529f4c0a503131edc4204129825206229f3d1a502014f9629292f0a7c7031495753e18092226238ec71d04ea0dba9cdc37d27354f7e8898f3d09da436a9eed2c10b254f6e725901504a23ec29ecc7d3105a0e1a9ebc64b0d1d4cfe389933ea7ab46dc21353d3a3c205329dec27327794f4673d8deb04a6380a0dac12f03694f3e43b8882a79b4ccc94d53cb841a4f2603980f8a78f0e240dc93c58fb620c29e1c0d101ed4f069b783aca77f012c11c53bd85a200b21b0c18d06c14eee0ca819700594ee60ac8182a76f066c0e853b58a72132c39353b38d3e4ada98bc60300ee4c5a9d8c19925614ebe2cb930d03094eb63ad87630e894eae31993a98f6e22929d3c0c50caa074c95781d10e8a1d1c0cb93a58e2249b49d1c27705194e869c39282a73f1c543a2539d8dc21dd29cdc71906da1a963528774a733199c14a539784364aba9cac8311112165a9c9c03d01514e4630f8276a71f1c741b7538d831a06e29c5c76b05494e262b5877b0b294e1e44388ad0f7a220492780cf0cc248f4464825901f10d863848360a70b17741df538387124e06396937f914e20aa9bec07501f148ce10b9232a6f74c8c3425379842a01d429493778b2e4dd69868182a6e71e5444e537180920eea9b7c7f510814db68e08596a6d7493c3dc5369a37a0ce29b3c0d708fd4d96104856b26bd4d8e38f8556831306240db53618c8e170205bc0b7015e00b236ac57f0aa9140636b815f0a011996384818d06ea) (q (ReplayFast.packedGroup 6 0x31446af85851b2a13d46bc92c31a16096464344759b12362c2c38d8483cb026c98884690bba01341df94dd03fe160c0f78585083a0404a958c611b0e362c6c28c851aee49d407985350a66156c5148a330b16163423a847709ee13e40f2552b813607fc0f781010bba01341df841d29ba1614a958d9d1b2e547e646951f1afd54ae04d81ff03de04042ee804d077e1074a6e858524ea14c46c98c891af603cc238855b145149d604d81ef262207dca9581d124e954ae2c085690ad6195462c552983de07dc2c081d1137949d62c08b271636159c32a8b2e8467172c1194d038a62340a2f2c5e524ea35faa93c6a102260c1c16e48af810a22baa92d47d03122302a8dc2110fc6546aa90c4f508e25482a91d48f03de07dc2c0931129b554862c1858518831494620551f81e611c45158a28aa3b13d42388c40a97f52fc901551b88ea162c3ab45ed88ae496a02dc05b0bda0f3297dc69325f647daa46c0490bb65232a8cc0491132543a515c5830b02161451584a71459545e089804b029954563af876d067a1beaa89c15b0422147c3bd9511a61e164aa87c7670ebe160422e87410aed54362c0873d08c215daa85c45f2621542604d81ef03ee160409181b1039a14c42698b26aa0f116ca82c5db262534e669c8840aa071604595855f18b154062c0858529ff025c310844ca9fb1a8416e54f9889e53e2a7dc7230af553e62c08585088e111400a85a510854dfe24a8abe8e534dfc39454f78b061604a6b54f58ece1d7c3648742827b04f497dd2fb0d7d2b5e3b3875f0e892946528855f0ad62b5aa79c6a10d9d4e6606b9398a9e3160c2c28ac5092a2b4aa77c20b29db539c2ca54eb8f621e9a995d32b070d53a63bf84a12506539e98d86868f2f1ec43cb51938f02464a995d32b105d539610b87830e0e157446294e3a6fe1caaa70c75f0eda1be2a6ac32706b532b6a6a8caca9bf160c2c094d8a54b044c95254dd8d3e4aeaa6dc1cb0af1536608a84bea9ab318c12f94d4a9af0e8c26254d5850e326aa69c5810b0a530630a84448e5f1dec39754a79656528e2ae8b26a8731c7c0d2836ea7071df43839382a86f0bb4916534980ca4d22a19d439286e2c2a528d43314a1527e3c587008e071e1c381534782322a0a6f0c1e7268d32660428c989b9b373417582ed1b9137366e682f51bc1526e2ce84b6a90b0214305949aa8df04fc3e487b2a78f1364349948490d721ac40752538f161be47f8c76b0d1d3f4690a94989f2712942ac8f929f931c4c2a74f938a9e3c262988c329b571b742854cfd8b5a491266ec621089525963c5868e876f0124027804d005e005400985dd0bb60edc1da8cdd12ca13647288013002a00bc4b284d9223a33f426c8daa99fb004c00a802f12ca134c26684d9223a3e4c7f88feb1fce33f467f85a50b86168c7e48fd10896150c13082591f463c247c54fc99f921edc452920f1fb53f26042889f1fb53e4e0098015005e259426c825f2239028603480a09dfb03cc0554d6380160282658c085014925967a08dd10b86168c6b189651962097c7854cb18b4a168c26584d104be3bf47818f050896150c6598cb104c2096477a8ef31e13092c92282a1065e1bdc3ba4efb8aee066c2bf4e9b8aee15fc6c6c19b0aad360636e852c92cb259412f8f0892cb097c4b291db1136483c77f49658c1602141cd8d35086a11bc25384ad07ce3bec2f3840100b20f3c4b287929ac7097c74d4cdd9ac633746e88d8104be3bfa69ac085286933762e180131b1a337469a8de499bb4f1c12f8693020e170c2d18d811f260bb466e886b24a63f227c9cd811f25519e2f3840100b20f32a1ac60b0865337645d8cdc98d3179c2008c68a78f097c12c82611b024f1c7c083271f314f1e2d1824b1f013f2625a84f307d23f22929c40118114876193824aa39b1c543a04dab84be3aca6c6ce511b02097c7ed4d81882630226b9c32705b5358e7a0911d0b8634d47d94d398f9a04f269ac69304420bd4a37888a918705d446146cd8d9a1d02699c6e9286934be042860b239a10ca696c03b006a36e2695c5d70086480a689c209278d340e0868699096d33e639e8cf78bb21b3a676c5d70086519a674c60d0c65228644b88a099cb1f2441e83ae99c3005c01280c68f371e6c25a4cdd8d261af266ac459293d32f630688d4993314c421a4c75a43a18ba634c0590ec122be054856523cd1d8623883cc8013530400442c1810a10ca004c00905821d8465e8009850a3372000c4710012474c0004761993200c463442c198ea0b0468194a306fa0dfc1c08245048e014c00e85ad04ee344c67b8ce518d23354670840119f23264041876108a233b467484710c1e22ba3b0c37d0702340c1bf82470b5a091400e827718ea344c66a82c100a633dca518ce519c231a4200876119f3114c22f8ced19d233e43058471010e22be4578d21a3a610ca65ec2870ec31dcc3b08cbc9a271dcc3b08285050e32f63478cb987020dec65c4c8181ae494a63acd5d18ea32041c0828506f619f465cd24d056d32061c08d0306fe091c2f294a31902324e2e483ab107231f63ca860498eb0df41c08d0306fe091c2d68245003a09dc2f285c90582528c64083ab10721e5442087b719aa31d433e860498eb0e041bd82b701da02fc5d38c9898e31a7c5414c658e4a47ba160d4a71a06) (ReplayFast.packedGroup 6 0x217e420883b0f6e48040548633035253ea000c0011ac2537c04d8d5f0ee207fc3af858303de160434781011092217c6c38d850d0203cc457ca37147a129c51d485f9aa602142e2920f2752227a424c5c5190a321c907889b1146476c3da8d35092e32c2000c031190a00ec018803d1ac231ac6a6802f1abe1d7c3b685e124de0efc64380011906107438047a984f20dba29ac5c90e1510b63af876d0df50a0619c82da80030fe4000405380a606bca838d5f085a14cc14085c90a6914ce01e85348503014c0d7842d0f5221046af82870f6e0a04a8394df04fa14ca140c5810e7a15ec0d480a928fa021468c828119d51ea621695071abe1c2c29ac28719c510b6a8394df1abe16042e5803b085a1cf42bd81a90a6a21046a6870b8756198e2068405190d14d601d87b7015202146a8442d9abe35fc01d8d5f0b9614d4385866310821fd421682328e17357c2e582210a6a541c6b48d6d2a3e34a41cc869905d608cc3f5888f0c1e09f468b4535aa0e357c3b381f729ee044c27b828704fa0dbc29982210b9600ec29a87eb0fe620fc3318d691aea35b4a8f8d1707321a4c307888e8cc71d7c2c1876d07561be41f6852c8a6b08cc12e825305c20b5c69d83271a0914ce2c1858519c633fc6788ceb19ae0e542e4803d0d2613541d782250c1e20dc44785e90bce13e666992c319cd13de350830719f112be10b8783070e48c497841af80a6357c6628085035e12bc66085c9007a0fcc1d5883723b6331c2388d350866333c307827d196d12ce0f781f70b02536a257cd5f0216331c23883f9095e116c66785c50d0234d463e8850895f331c633809b03fe07bc2c280f30202287223bd2c3196a094c1438cb283cb103463341af9abe16142c181ae80a7014c65f41af99864b0c65a825918cd042e2c185850bd2179c65a92c3198503c62c0858507f211c4609405383ca026c0ff81ef0b02161402980f129be042ca70847d083a04040d78d931af6322423880f31452156c51641af83ca014c078810b29c211f40d784d108ed11f62c1852c88ef366404d81ff03de10746c18101192a11d623880f3145506be0f2805301e2042c298809b03fe07bc2c0858518862b340808a35092e01cc643410b82163644a6f8d8709a2318404d81ff0ebe160c0f7876d0b02161437c8d850a5a10746bb8c85020203cc514899f146a28cc23b815b0e1614d427b951a821711d4a6f8d871b221a4c6af85c709a20e6c0d7804d01361d9c3af810b0fce21243d4847d0bb61cfc6c784690e4a30da23ecd8518c2026c0ff858303de16041df83ed083a32140808d77006203cc519805928ce13e427b847700f628d429a85332a35042e110822512ea33ac68c828108d103c602981e50136357c3b3875f29be35341ca85c9007a03c40858d871b22133c34983af106e06bc4478221044a33ac68c82810e7e11ac6c7872512f106be2c185850bd2179c68492c31aed042e01e8d5f0b920e54a6f8085035e368408584e7119620dc420883b23b61edc900843504be33c414388af1b3d06be01e84cf1932213c1d7410ba9be3222078c0f10213537c6aa40f18b3a014c0f28d4d007a357c2e4809b0b06161426783af106e210443387b7096631846c88c85081a12bc25b800f0212042c616866304b23424961952901e206bc07780a4835f217c23e40f1807a06bc07880a2aa53026c0ff81ef01e611940808423142130b62c08585185912be01e85c9099e0ebc41e88970b3a157435c43c7895e0f1c3c747df8fbe05f2616c465185912ce0f28d5f0c16183c2598dad1a460a04967ccff1aff097c64a44b39abe12cc409c25f18f51f5e24b80d1042a4db407c44b380a635342678d5f0a62183c305858109661f5c2068c1a8faf31bc648828118d512ce0f280531afe3534267859d007a357c2e483af106e219c29884b3096e057468185150ebe1db42c083ed259e1bec19e8acd05ee08443eb8812aa3f160c2c285e90bce341c9618d66aa3b338c7c9c25f18fd35fe0f294e09877160c2c28d112586360a2f2c11305b910b61758d2680a7079402980311919014e6d494df1b3a1a4c6af85c71b1602146bf8c3b0bca54146b884d50b0616042c28c31186630a41d784af085a014c41b4c3ba9be36746af87710ebe160c2c08da71b2e1a3c3408c3b1872129c61a4d7f9b52357c04d846929be36746c5809b03fe07bc2c28d7f1ae201342ed83bf1b2e3e4c6d1841d0202547a7c9c4cb2a3935fe04d83a508c91796110822519ea0a0468f458d8b0616142f485e71a1e4b0c6bf41e59abe32fc0f2858d1ab1014e8ed839908661e3c4478053078e17922c6d529010a53743b3952b2a5a172401e8f930b1a364c20283ab10821edc2b480a88b1b026c2c64f93899e3e4aa96d4dd01361d9c0f781f70b0235b42988f930ad2074458d552b8136119298dd31b0d0954a6a6e809b1b0e362c6b484cf08ca16360f781f70b0230cc2af81d1162d0796a6e8d5f03ca11d42c68da31b3a54746cb8da31abe160c2c285250a2e54aca948d7eaa57160c2c28471158954766cb85830b0a54aca8e8d7eaa57160c2c29529a586343c12c8c8c8b1b53742c68d9b24eb161c6c9458d813614c42c584c71b2a16340798c8a8b1b026c0ff81ef020215a4a94458b8a6207fc0f785810b0a310c2c58497020228d22c5c5810b06)))) (q (q (ReplayFast.packedGroup 6 0x116c4248c9088eb53e40ff81ef04be326c6758cf1020211d46774c8d993a32342698cf104be3222656ccad1b5213646ce4cad89d6134c6d04c9da9ba323427592ce991b33d412f8c8c989b3134a6e812303de07dc61692950d9232740e78cad1a8e09846464cad8b02134c5288c8902e6350a64ec1ef03ee1604a4781cb0af531362c58c4d195a136465b8d9d1a1e4aec64e842c996f013c09187670ebe07bc0fb858123f622640e58cb38e8215ea656c04f0ee207fc3af81ef0b0a32546d491fb29f2226465781011b2236b43478d99193f03cc2388681145d31363af876d09d6134c6888da1257616bc62686fa993b16bc6264c97861608e242fc5e1009e217a27cc5830b0a13e223ec41d08f9320e19391b298db0c9c16d801f2439319e2f385e90b153196036878e8d7b136435e4c4da52a160c2c084bf003e310e1aa824a985b0c2c94a4c238ee21d7c347462d8c5a20ea610c1c902952e563b6875f0e0122462c1858519064b0c636458b9a9e160c2c292c31a0911de17f91d88217094c12f8c6c821301140a640f180a622bc0008d5f0b02537c0788cf119363354a85950d19d6338c67a85c9099e0e9c41b88671a0633640299527000222bc64d876703ee504a078c0f1021254346ac4109800232b2078c053000216046568cd50212354429884771abe160c2c08585021610a461080f12586162c12f8c8a8b17161c1298d0a81e314c407884f50b0e35e2078cd9501e235f2085c10b00a60004656804505c21bd40a6811305c734ec1718d2688ef042c02994df0002013498884512a16328c653847705c21bd464f814d05c6044c64e410b80a600046af810b195a537c2c08cd52a1654346b48d6d1ae214c42c5858119aa35a42c185851ad611c46b392c304a6341a2c5c5810b0a2e543648c430ace3132085c05329be00046af85830b0216141d28cad19aa0974129825f2a1a162c44892c3021634f46a18d3f1a8211c42678531188522466808d0b0dea161c68646b9899e3c222c5c58119aa343c0858d4688ef32a4263858a82170c3464385850b064b0c6418423190a11c45be4053915e00046af8c971966014c0858cce83cb0c9c16c410b8b960794a468cc100860eac41b91db0b02335466285830b0a042c2ce8283196e021c663843308e211dc66141e587da079466085a18bb60124a41410b8b02335466283990b9608840858837111e183c1418cb680a7357c4578cb30b96000464b85810b0a319c35c8cd100a6331492d8c3b08ae331c6608ccd080a010c63240538d7233446168c671abe22bc65985cb0442042c0008c9707321684900805303ca3304a8c8ccd198e1c94340862a80a722bc65982210d72357c2e58cc718ce042c6688c2d073222443ca80528d73000464b8d5f0d72079461185dd19811ae663386b8996b16042c2808d0899319e305860d198a540465b4c2387da0794660879980920efa35cc6b90c4a22bc6598001192e357c3b8875f0b0216143cc8cc1291e333461d8cc50a621a3c66386811896308c2388587198610746654c3b8b021614229925a8f33172c0218cc70f320eaa616c5830b021a4c34a8cc929ae32ea457c285115d2cc62d1926e95af0ff41f98d6e915f0004650485f883a0efa385c2152385163611285c5296914d61a68533a7b205fa119cd8f0a62367a0a3cc2d1661000600095010466051ca6984510a66345429a828718d514d6a6984511abe16343db88410a6a35322c6cba701e6354a0a3c0011abe35840a3870b2a0232dc2e294f9198200f40f2858d07551c2e0a380012a0232dc6b08ccd0e16334465e88a30f6a331c93e8c668e17357c6b0814701361dc40ff875f03de5374664868f198e319c080868101e622ba35cd4dd1991051e6b082330002051c6af950119ae18342e28cef2932228c3da927d18d5051e6af8d61000232d40a394df2a021c2c42f8ad70d72346a56bd5010d2649b435c8d2290bf537c3b381f71ada1a4c34c8d751a520dbca93470ba9be1714a80870b1a2e547c6b682250c1a0e6c7e88d6a8e17540468a86b9807a1714385858d8c1a020c01e885e828f32d46af85c52a02051c68f8d17072a537c68d84cf253e20f444b86b90d26163235cd50124da348a2c6c7250d71051e65a8d5f29be334c0a3926d1ae9051e6af8cb529be334c61d860d0b8a0e5401e81470b1a1a4456b8da1099e1a6494b8d3706ba044c18182dc95af177c1878ad70d9d30ee6af85e90bce49b461d458d807a0e5430682250b42223c90987b1106e51f42b6929e828f08940258d5f0b0216142c68da90bbe0c3c56b86cf0d2216d42d0844d0f6200940a34cd38c1a08942e28d09072a334c2c68d9d09aa1a4c942929e9a13183411285c51ada547c6b8839b0e4a1a4c9094cd3872a139c65e9207253d32d693694df1abe1dc43b3875f29f21cfc3478d651aaa354c6ac872509a21a0462d4c6190821edc5d34147a8fa06a40a34c2d8abe317a119c0012a0208cc118809b051928f6170814a846700ec6af85cb046621043858a3c8467160400085850c2a1134012807d002a00ec6af87b70fea02a411982e10352051c65f4a3d8002534c2288d4c915f160c2c088ae80b711c402d4a2d875e28ae0c480a890bf160442f49798b8a366461d8975a41e06be238889b23b634d2029c6810c0900060d780530001) (ReplayFast.packedGroup 6 0xb7a3a4c22b0e91362e26c92fa9b0f53749a34d018b9e47ba1edc6e107b5330e2948d00995b084c6614cab995a32aa216c55b0859360e0188efc9aff1714a4c4d7d8aba50c26bdc529275d35e624b9404900b19844024d77841a4ee26b8c49d26f1332e24e8cca995332b46544905841624120dcc55f0371131617684c48e070df438143af807a0eba6b6c5cf23cd359e2e2920e9aa708549af4d4f8ac64c7a6a3c22925fd35161bc923a9a33175c68c4d2d808634b26a1c6e128b135062b894229a7f08249a74d3d84164e22698c56f267d34a61ca929e91970e5446548b9844a22e268fc123115d347606f92689a3716048dd4d1980860eaa68bc5c9299d00fe26c803e9a1f020c306826a9a1b14f422543db8b7a16ec8df802d07b61442685c55b27c9342610c93e69a0f10ec07184889a0b1ba49fc4cd584de50e260accd51829340e0cd85529a0301e41a4942e99e71c5c67943e580c60f9267ac1f103d20732679c19b097215c42a94cd78c32113266ac49d093612445174cd38ae2130a668c5ef07cd333e02f8200943b12742488a1c999b127424d8a24999712846064cc7998e148c294899e9993148c2948ac2998f26642928a1488f7034424b847a998b331460f852515693316291852915a1330e1c292511191330610c80db040132f627384ed1ee532ee65d8cbd195a10046554cbd997632a472b83f91cbd32ee65e8cad197632aa65ecca91ca532ee6568413224132de1aa8246995732ac8984cad880e32b265accb521060bd47934cb585d60ba47bc4cad881a0fd48a84cab88260fec8924ca9995239ec1f98e64995310141f78e68994f1a9416e4ca5841e05fa651c22b073e17dc92349058abe164a481c903120a170264ec2090426083c4c64c4b8a4a15a47b54c499892312c5b8812d153d312e09a812f14e131265238ae302662c02616c621012e15d42b9844a984719c42e043738f060dca5cac0d10932197c23f4b21812a15142254ad78f0a1be24bac219017a49aa409c21b24811e6e32f94e88373063c0dc442d8a2e4b849e78590878f082c0db41b9841606e2161c4bf0b4e52ba119c5e1257d00fe01f82f525f503c634a82c480a7162c1cb81ef03ee16042c288130586537411980531952366c0008039024610b407881cd1b4606c43cd8ad712ea3624a8084471a3a01f411280a916362c541e387ac92eb14c458d479b8002368c0d887710ebe1614a848b211b1211446ca868f092a2ca2078c7710ebe1614a7c952308b636246d2868f01e23652029c233058653742c587710ebe16143cd8053194e367400094f92a46116c2168d871b3e1a3c6c980f188e21a0462240538f36162c1fe8233058613d40298123000203c46558c2329f2328c652952129e1014e2c5881307fa13d41e1858300a610b42138c188f37162c11989750f352b5e2c18b1892eb131c27a85590b0607bc0fb8975164a073409180010b0e32924bac55f12e91e6ea6e927484670b0c2ee94dd0f36162ca47948718761dc43af85830b0a117c34782331b2e36746c58da70d0211c427a8c4884671dc43af868f15ae08cc93a858309ea131c2988c530d02361256bd27512eb160c2c084f5098e31423cdc2c3291e30eca6e88130b1616042c28d891b46366c298948d184636946ca868108e2312a161c8130b160e5c6338ad712ea17246168001115e014c07894df172a1e6c6548cf31b4a366c698822100861a6464e888f05853276303860b196a36223cdcb95185a014ca6f88130b162b5c0788975115e162c56b8397193a33646788cad09ea1a6408684c90f35327645785c900860eac41c8795193932b66358cf10992232a64ec5c918ce181464e8681190e326612f8cee972b204c61680531a0a46c41938b949917157c51a4c2d92ea10b4409858b15ae172402083ad106e0f0c2c18425185a5374645851f1831322e4098c8b1b3605cc6a288131a0a162c1cb825f19e6325c185801719321a846b94c2d9026162c1e18425085a2b5c556497592ea53746b6497592ea162c4098d6f09ea10b456b85831832162c1e1841e92eb22bca8e481392ea204c6a68c2d1a76098463d4c9d99f6097c64848139026337a64cccdf18ce0a1c13c8d271ac2345434c858c92eb162c1d28974992f177c64b4c8d988a125c51b4c4da8ca2d8a621c531293632624bcd48f2a31222e22d84b2898b041434a91cf292111d6110888b24f622e2216cc4d085a11d47c9842d007e172c23a81230b16160c2c084ed07e64b2468883a3098a12fc95d8d370206007c2d7869105d225e4162831d049525e6a5e880e885b11d44bc8c4d085a338c2768cfe885b048c2c18581085a323427692c918863442646c5830b02341c6b68c43897e4aec00b801f0b5e169c6218238989b25e423a94dd1ada31346a1826119113136a6e84e30dea366a4bcc4750b16135c2668d6f12eb0f0c2c18849884614b223ac4750b4e17742f092bb109233fc26c8cf09093162c23a85a72576177465685db2a1e53e44ba84d9109125d62e58ca71b0e364c4ba8d9e9093364465789791b5911d62c581ff0b0607bc2c08585189a32348fd94f908ea537425f80171132308c080884904be326c6758cfb193e33ba424c1231b5e31ac6318c85192a324464382210b9652144454475824636bca7c84751912318c26c8c952a46)) (q (ReplayFast.packedGroup 6 0x13546ee55b5ab6a13b426b8e88ab6b398c26c8e58ab67135c7f1400d801a01eaad8c6950d7d56be34986beab5756ac7268de504a637f2ad5d5ab1f6656b612c8f80ab57094412f9016909f213c21955a99e1e09647f792e71e0d3ef67de8ef909b23f1aad3cc1d092a3042ad2c1490631568e71b8f9b04a2401aa76ca990a4a2f72812c77f29d94016802826104aa4092802d0bb04b24012ad0cbd92b3f0d44554559da176401412c8e34ab3719c491c953ea7a356549e85599a13238d420690baab2f1b2456b5595ab2a096412f8f82ab2b3f641289024ab27564c7268e3f080a3912ac9d5930826103486b5593a1be101c88055918b8a173c8a04f7d899213847444cd199a23df400f84c2ab1f010427692668d771a4c35d55538d56554a9d5c60d01064eac052558d9c9e446c12f8fb4ab171d943ae8744ab131dfca73558797d6126c5ec5585a49e4e62ac1c55f1865425e9d7840507f2425aac0cc350ad22c72a41cb170a4a292a7bec76b0bde520ca984f639ec613547a543c7831e157c1e34bdb9efa2f6c5f04f7d89363df2abfc781070d55f624a8c06aaf71e043425579822605225edc49517b54dee3bf937a989704bc6255577842e1e0c2cb9231266155d643984fcaae71d743b595718d921bea37ec6c90df955be21b8488817302c405c91bcaadb07a40fc8100aad70e7c1ce8420aad302fc23348258e0e063c2b2853886c334f44128360aa8f1dcc3b8861b04ee551c0478200aacf279424889e0aacb125c5ed5563a43234caab0c7650eba15d4a22474f8ada1d3aaafd0290b8106ee09681baaabb184432b555b8aba2c0a831cf2b20c60ba47cb5559842e165aaabc6552511555632885c08d9b229c39344ef82661adc27746c58eca1b1432586cd25b9554e08f84c2aaa32874508554f8eca1daca8cc2c72a320db2aa6c4a117d50f7e1ef8066aa971d943ae8740a93b004ca4e55498286072a9f2c7650ed64f92a85c49b2a151cb62b5872c84e709cc04c5547812654d2aa2cfab20d20bac8825543822a0522190c159064155062f783eaaa7f037c244553d81b6019aa9dc217041608445235539aa72102420a8e3eaa73437c2058e4caa6f443c86d840d1c9154d630d8276aa67157c2b48c1aaa6317bc1f1552f81b60594033552b8b4654aa965cb070abe300a362c6c52595504ea329412837753c49e281baaa5b2fac24a8be4aa57169433d41b3841253c49e281b2aa531864224552381160224100552180260054075551f80be0f9aa8dc3eb084d54660f88336aa2300940a4550f82b22ebaa86c12f0ada1deca57c525295d47c62af818f23e1542e24a8aaaaa1315a4a575501845e0ceaa7dc23d2879533e3bd94ce804300841f354f184120e1a25cc4b90d5953a610a84970b2d5386a1c8578a9bf16bc2da867aa3cf08141c3882d10621f4c3ed91e6a9b70cdc19a81652489534e3bd812d0ad652ba1b8c7650ed60b4c1b8833a8fbb15b43ee528d831a4a32a67c2110a4a04cc2b39510a61b4c342c9437183e20dc2a5ec3d30a1552d6115822f066952be1028593110a220c3e9924923cf479c0bf53eda88e06349f64c238cea308aa4dc2cf06d93d9e2b4812f0b224c340be4f4f9ece13247a74533869a083c0968532a93301140a454838a1e142c0b383e6a8cb0e8c1cf850aa8b308bc1d186ab0b8150fe1d28466a8630b2c19b530f8a4a0844097930f25b5064e38681930a71508e7e683f51f85504e8df8510a80b15bc2aa52e38922148c105856925c54b3e28892cf0a154fe65418556a7cb155c0f885129987056466153dd826604bc56d53b9842205649af47dd8e561f740db472da7ba1cb29d7d0bb214a0fcc84c53958ae64d323cbc79701512d3624b8b4ca5c74b8c2c85389910a21bc2775379804a007c075535fa61e16429a7c2c724094d1e0b4833aa67f057c27f52e5a67e4b94576533f825a04bc5cf52e582662ca293dc75d0ed60d6437d4f95a5ca1652793c3570df532d665a927b1f2a3fba6e6cdcd1e4d1cbe453872e9f2b0bb417a8f94a63f1dfc95f481b86ee1b5c40d943ca5ff1dec2b38592a5f715ac25752cf82c6130a95fc15926ed4aee3bf8596a53f05640bf52978efe163a93dccb51e0d1f4610287d102fd454e211852b2585399e8a98e669f7310342008fb89f7737ac7dd840d1fb149d628f8c52a4b747840b54ec18f063b0291dc20f025a4f640c05213834a0674261520f82d20ce282ac4d520a947be294943e9c5721dc4154dcd846237346ee82e91c551b363b2875d0d9906160ac817a830306140ec8180a3cf07740db47d98ef61f628e7cb97092e27b28e1c061049546ee22e83baa2a3486419d51258ade1cfa841d083224a10442018de6a24b3eec2058deaa10737bc7ea84071f7d3f460d283709f2701949224f7d89222fc2752c0611d493c9e6e68df69e13125c5f84bc782b605645e34e679d16399c72d4e6b9cd63a5c1f98e629dfb3d3465e8f789de71bd42f14ef19de60bb47be4ec18a524dda752c32d0495368e10b8da29cd34c3c2cb4dad826605fa6d4cef11d4a0bb47604da782260b6a6d2d1d51171368e3c18d9fa72a4a6a055c2b905ed029e28a8596800702ac00180a69b3b06641b642a3854619ea6ccc2190395365e02084ed1b2b1a549334d91827e003c0544d8f8b4e168c193921d003e) (q (ReplayFast.packedGroup 6 0x25444a6802ca7b30604162c20f27b1043608682c4acff18542254bab95362eac1a18b6ca4b7496c10055f588ca57d423651918b9e17242e99190ab6f1724adb548580765212b3ec5b70b52195ab3dd1f3236d59e630a828ca2f734147c9920ea2871b7c19b42c985920cca89dd3bb03950ef602785e107793dbe1be837f05fe0b5a7a7cf4f1ede450c26b917a9e9f3d3c27184cd22750ea658b856b186d06260c483a8acef0894041878eabdb013caf6507f907648049054f29a7d222fa427c84f1a3112de34984b69e4b41fc79484d51e4941fe27684d720fd59d62ed9488ace7114c02480c6a7ef15ac10593f6a46357f4918957e8ac3158497048778e9a1d2c25384ff0a7221c643b88708cef0e0433b8774ace3086405d81d0a65f082c997566f818a11b2b2fc1a32cbd59b620e9664aca7594c246566b8bb2195ab34c357102559761e9965c8d3b1a7434f8d0291a306949b184c111a1599e0d288d18e3e0db21c4c8d110660e220ddc34d037548d636e852b246959962ee83b8acc719d41ee848cacc306fc0a4565f833e00b2b2ec50d0a1607e43b5848cacb708649355381a7020e1a9e2d3c5070d596636e850eacaf1d7437c5655890e12243b5965383f2144a9f5c48709121d949f55651817a1192a42d48525e94d8e0d293628e2f1c5c38d85c0ac9f19b48ee564d81be1232b25c04d077d12063b584810a25592600c80290291544600a9510ac8f140c29e8d0d0b6a12f2b22c2991f25590e1548f92ac83184c30a854eac7f109c1dc486390c6211ab1ec68b0ee921864308850ac7719b44b256398f1658de36e86f8ac6b007c0a456338906547ab18c62f0b361812aafc04519c2052234cc39d0762557a162c699058957a62ba95e8886b182c21a55518efe1652603d551092e301ab17c6c10d8e308ab16c37f0dbe1dd29b0c63b26c158a63c095f699bb025c66e562780ca58a2a11c6dd0df546768ce824c9f73589c7dc9422ac5729cc03989e0ac5317dc1f356279be6379c1f98de8ac4b01e403b8990ac471b9428854698baa51a2b10c07314911a8e35386a30ee93f7626a8fdcac3f2aa40398a10ac3b218c41d469b8d3a1a6c3ba561b8e0e158439356198286051407052c18ef6159c35b87092582163a98cc0d72631585e333823d1191367e3c082170936367ab0ac6db0db21702b04c3512c11555631f9554ac270f0ca0f56118f1a0d6440952f78f164bdc36c86c10df5583e32f84990d09583636e83d3246a07e4246560b996247b469a5449842601cca2480f8ac1301cca17932125354c8e991923cac0f4c84abf56058e261c3c3b1852b15ae1b1c96783d9248d580e3c483592ae106160398184abfb1dfcafe56018f0a1cfaaffc3d3283d57f610a84a10b2d57ee3608ad6abf31b74288523b869a48eaafbc661019e4c5aafac615089957ce2f98774abe3169422655ef8b4608e2af6c5e1077d57ae26784e723094e2e9c5833aa63751eca3e45b3a6364532010c5b3004157a632a8746aa9307ac0f980bb1b3255240a2944aa9c701341dd54298efa538ca1455e78cbe124c34355e58eca1d64347515182d234148f98f9322a1578e364874682832174405413b80a6357a002c141000a04eaa77c77f29dd57860f881f90131577e77d8d990afd57762ed845b0cad57661cf95d8abb71dfc3bd8c04a75f180c3415097a75e425c85083ef215100fe2ea803e8547186c15155bf8bae56fa952c303254950c63719430a6cf199c9b353958e264e52907c6e9241d3e4e2fb8f929a87058c6a14d418e36350298bc49f262d4e9e2ba93a6ab13562495d424f849e097412b8f84849f3f94127902aabb317bc2e043a7a40e0e9a630cc610755111630c8444abaf126c2488c2e92e312544b847fb8ff61f52aeac3d31a0956ce8e88ba909c613247b4557383064c841c2454b812a152c0d34ee589b23b9298dd18509ae3de294bd2972b663c2a94bc4d509da3c027c4c2b31f1140c614395aa9fdb1dfc98d92969f131d943ae8fed0ed6565cab98355067a1d943ae8f890d921d0c2ac85150caa0abc15482872ba64f4425795869f133e2481855d38be2091a93ad275159e145c56952758a4a49d2ae8cbb106922a92ae7d0131c9209447d754ada0024c7671682511f2d3e2615482871f1256aa81cc77f263a1a12459c8b32afd40c63ae87651fdb1b243a04f9f8bde109a7c4c6550ca23e7ca5695ba854717c41514e958c16183481c4db39b86095c6d94e0da4fa4a9c6874df59bea40c47f682511d2937d67c48df504a638327c4c25f1f115736800825921214d7e108935eab9754e4a9b55c991664cd2763cdb5081a3b1aae3d50b1565455620683f522a955f6abe8c0c916722ccabd54b1810e52c2744c4e7099e3a22ae2c21d0721570e7ee8f0509b23faaae0cc35092a30a2ad4cf0f04a256a29e0cd2b0bae010c9e055b78ba63fba7c4cf8904b23fb29b7cd2b26de34626cac0371b29488e18d95790625402e18d832706313e1e01a807b2446480a7bfc741291e1d126f1cf7f1f0e37cc6ef82571bc53e1e7c3825d049e382a7c3d5b71c753dfe7bf826104aa096c7c34f9f8492108a7bfd00b1efe09647cf500b84be094480555bf8b9e17247f655bd8b9617442eb914aab7717c492255b98be20a8492255b784a637ea933c03724cd56d6ada8dd31bae) (ReplayFast.packedGroup 6 0x4fcc4af855d1fda3d4c3bd92e326f624941bc8685112a224c4448827118e16542c7872703ae132c29c468587ea244497c93f312be15747f6868512c21dec97186d122e2163c440888310ea229c39386af0d6e45e44978949128e58e44ac52f992a23d4c34289610ef60fd448892e326f624941bc839f074615642b8895f12ae4ed439386af0d6e24bca0a888511021f4c43a8893128e2564699963912765c1447c49478f164dec36b85611276251c1aa82c725f150562ac92e30ef64ed439389571fda0e741d1858f09c2132c89553b592ae15647f68f530ef64b8c9bd892506f2233c46388891126163c36891718a2a145ca3289589fdb2544342896107ea24441ce83a12e2e254c24b88eb017a193423348ab842a50542ca468592a245c42ac97192e2a4dec49286610ef60fd448892e30ae2257c4ab868520723fb445888ab03ae209c45393b4a2e319f41fa89110e464fcc4af855d2e325c541ce83a122e25944b3e5715873e0e8424a9714ae334dec492866111d65c2e10a84a120715bfe1ce83a108c54f961cf83a31a6624ec0ac88f8a5c70e841d187092dfd3d4e9bd8925073e0e8432c8667090e254a1fac56b04161dec1d083a312ae0fd49b18947031a3d4c4ac85170b26220c924970a9ea70e8c1d09363128e06341cf86dd27ca144ca3288f903f214ac097848f12924b8c4a943f592ae15ac10581a90e4600ac1ce801b073e0e8c4af857b279e256469986dd1276519447c814902b21454295812f1ea63d2c4a483ef07ea3d9a9e7c56b04161dec28b8d4f279e164ab8bc39f07425bdab8ad53f12a54dee154937aae27189432489610cbe5c4624a9038ad4714b46c08512ad435a8cb50570f865e092a3f0c15b0a3e4dda0dac7e103695c360f392408723086c1c85701982a4f429bdc2a72e013f261d083a31f91245632f937a922715ac2b3891491e724544798912ae171d3c47c57098a565c1e36e9464ae0b330c4a45703a7e6257ab80c2ab2e011f7609a86b70fb912a68849115099e437a0aec15d095213fab80d6fd12a6258432f88eb01a20e741cf970112c61de4b81931708462522b80c8eb2df22584b7e895309320344b805703841a23e2b80d70112be085407c87bd110e4a0c2ad8956ae030e841d187130a9e15bc4a856fd8cf25bf2b7fc9470e0e4d8c4af56fd873e0e84074848eadf707c40f481ceadf323ac03988f8a30f45fc26b8f72a2f30e7c89fc39d19753a0e1cf83a10cda123a72ed179227e13548c34dd3873a0e8c8bc913f09ae3daa479c8f3073a237c03a8e831ba6397426b8dd89ba7134c2678dd29d070e741d18dd71d0613a472c53f383364fcab7bc66d090d466e074919aadeb0b1c8a156f38a3e582297cc6df066a4be4a6d56f18d4e12f2b1cc52b2c715bbe0ad87d310e6329426984fca69f0d549a756ed8eea1524b5556eb8e761cd43ba56e988aa4772b0ed61d09455b9e36586fe84e7068413956e59ebe135c8b356e38f0a14b438056e18a7e1c82397c56b118a1cbc41556df8c22184c3ba56dd8bb25b6e34f86ceadb30bc488956d78ca619042e056d5a5ca294c09a8a7ca0af2ca45fc92fb18b53d668b68f5922b23f5423a9056ada71b7cb68c7850e015b3e2af84aead9b122cb3d56cb8ade0542b64c83b240218c2b63c1632cb156fe34f84c2ab7b1dac3ae87008887038c2214fc5ab7a56fc7e285c51f855b1636086c70b815a263c69688a7bf4f7cb628f3709c23d12b62c4e309ca438ab61c78923995b062f986dd07d55afe01e83aaa7d334a401e93e8874f0e9c31856bd8dbe0ceab5dd6bb2d7e5af418590c909c63cc2b5fc4e109da3db2b5ecf7909c6462ab5dc309061e5aea25dc04107550f661cf83d902c612eab5dd0c909c2434a25dc50f09761702b5cc0b32a215ade1478f92953f2a2454f444388864772b5ac4552911166601e8083014a1eb43db91d5108209ac2cc83aaad67125c56356b18cda5502b57c7850e821d8c56b43b787760edc1dc542d8416157c2ca530589364aec442884b26094c8e301877f093614a49915305893650b2002d30500094d1e3749346896301641cd87910f1e12c4a3c567bacf64b0ab56c61d0a86112ab55c6a309855aa62ee86cead4f1a7cb52c53d09855a8e17582f51e415a867a282e920e95a7e88c84ed21b94cce99980f4aac7558c902569d8b4a16d4367569b818a07429cec58327395a6635282dead27169c32b55c989325722a3fc693020e51faa52c29f24890ebea0d836d0e321b3a0edc0df0d120f4cab6842108a654fa07dc5d7075d03d607a81db01f54dfe9bf8ab6a88b07c41b64d138efa063c2b28d128a7716549e7853a95135a4c157899f09422a245278207288a55443bf94a4a88b1e345448a4f0ad62b442ac855f159a2ae43899444a9371c64a4d569787a654fa544ca892d270ac456756918b4616bc3674a8995722a242ac96932d222b443bc84a1042a4a0ca52d387054e2992544d69506ae2a24b088a7904360a9c06293e314ca07440e98a97047a06549fd82bb029a52947fe56958f1a204ab34c78d2cd15a4e157899ead23086c3c482a7274e2ae2b47c5750e8d4dae11e80cf0cc223249b580f8ad1b0d64b45c6c90dfd5a261ab96878dbe1c02b42c5290b2d539e330877f2bfa1284a7356838a7e12f2a42c5d129095a06aa98d32929b))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c65d88fa878b0e7c1d18d330502146427f83c5120e26240ad89850f0612bc98785590ab6246c9f9898a878b13fc15983c507264bccb7e839f074634cc48683ef0b6e01e446ec07711b916de140839d073e247471743ef91f625bc0ad83ee878b0e7c1d18d33050216ec2d485b70b62054c0fc8e83121a0fbc48188dd11fe23ec03b83c487df083c1f7892180f201cc47743ef850214641ce839f074238bc7188e3303061f543de83ef12d611c491788ee92130a041cf83a112123b021e2c3c51c6124761f78e3089ff13fc01343ef87de38d248cc6d71b7d0a061cf913f05012426a9f897a906b15a4946434391de084c28c83430f06165c484888712d61ef4b7e883512510a06140890d11f5245e3c6821d248124361ce839f0845242ea11852d0dfd0a0614082af12150a0628c8281036923ce3c2957085030cf414088f312170d4401348f3870613fe3c6937b09fd1f7e0f4924085030cf41a8937b004e5a54140892311e614ac28c8963069224e44a088e5127e2484486815b00e6033c0c6812f0fbd24260688497255653a2479c8f325e60cf41a880270f1a0ac41a488132482258c0f48393124224f4991894291e70d449bd48df8eca1d0a140c351050121de8e0883490db1894ab444ffa48207a4979839285030cf49bd80270f1a204c140924103d20d24979893f07271b7c19c4343893a25f218fc77b0b250a0619e8281004e1e349bd83a307424d8c0158023073a16c400d8149063e4904436857b03d20d0c0978f4b230e5bd412682571e290d0e28c802b0036052414083a307424d8c013857b10ee1e34920821d04064dec48e8909123223cc46f92ff0a562214440891710e6493c253815b09fe1d5436b88c9121a08ec1c9431f867a0a041d183a126c60e7c18f8d33069e24dc4858935279e24ca18fc5bb067a0a042d486cf0056006c0a4937b00460e742d883a305b60934787892d06860c7c4858f25025e3c8a496c5bb00560cf414085a90d9e006c0a4839d0746251449686b722150a06013878d26f614642dd802b0e2a49040f381e906de0db413e81b525e61d0437586c9050121b62ad85691231201e436880691e700ac00d814911e5386ea75807a9c0f1d8c3a14dd3841e55fa6dfc4a7267d1b4e3699478930f04b41e3497f842239a248ac495122925f64778497094225acb8b897292f7124424d897a92470dd41bc892292c7081410688de92c3056c652495f842a4aaa4acc603093648f24abc2af004d06460c8931492a703140e946cd8d9a220a4a8c34129f513362669136929b197cae44949898e3d1a4a3c39f07421254a9f896a920303142bb452184d20a3228cc9471292148447d85191201148628d852112d9252628a956a928f1454b83897d0a2a16ec2d485b70b62240c293956b12dd24ee039936a925f1c1c3be872a903f207ca23491383ee1dd243bc39d074621dc6e984d309d244d243bc39d07420e8c7a48f551ec23dac29884cf10ed244636f833491b706641b4487792fe3f249f98913130d16fe3bd91f0836b0e741cf8e6703690e4e163833506661d8ca2241b5922221dcab583930b7e236c0da902b04aa094449d8fe4836b097c1308259200e06d47c248dbaad6381c745825304ae37bc0da8e36872724441c988db1d16172412b825d1c0e37bc9798285050e0a3c14c8dbf1d1a386c01e87ff1a1d236e43b83551c6d0e4eab5891110ee0e4c1aa956b11b60e7c1d090af214e568c97996fd244225aa46dc25b04c23f921c9c03711b60e4c1cf83a3050a0a1c13c892f127606d486090a71d96432c81e85e70106345c41b84b10b1906d62d4926f061606d44b6493bad7625b2497c39d0742098412a906122ba46248159591117e4bcc41b828f1b49244643b956b073a396c488909d04c24502488c8fb00e623bc1aa8910924b0acc4b94911873a24f42df9021047a0aa449448f991f23eba43bc8f910ee3eba47cce4904be443a475c55d2a2521de2d4801b04711e862e7862f240e22fa37ec7850df90fd610783512afd06d61ce83a3175245140c3cf7109ae45f207bc7630e81009e07b83f512c64dec49283790056008c013839d00360e84497895301ae25340c388eb10ee244410597130f42119c4ac809b27ca255c0da88f890ef24ec013839d0aea02f4afa47a191d61e84440887691d70fd44b18023003600ac01380f7125e253449d895f073a15642af95f5017a244243bc8f90a3e056c011801b0056009c4a6818707ea258c49d895f0b2621dc4ab47a18046006c015802701ee24bc4a6818726f624944a980d706f223ac3d0418787ea258c49d895f01ee061c0c789110aea513a49dc56f1f9124be1cf83a12a7d23ae0ad88f881ef4dec15b83f512c600ac0118027073a006c1d0894d0c92119c47583f512c6008c00d802b004e25344a3892f0aea2444103855912ae4dec49280cf01365c5c4a980f70f721ef492788872c2e164449d86df22e1251e1fa89630046006c0158027129a1924b7f48c78a2a56ca368c0cf0d0b085407b43f58d0a231c1fa89110ab21574b8146858d0a18941ce83a1125e23ac368846712a124be250849712c25c5c4a948c78ef6231c47582150b2a221c3de937b124a033cb7c80f8918f1a14312802b0046009c1ce801b07421b44233894c8da30fd405d89108d0b255c1fa891125f2) (ReplayFast.packedGroup 6 0x1d14a608743238253746cd8d6b0ab207bc0fb81cf0ece1d7c6c487430e8a074414192b12a4e4c442c193b31ade0a2c2c0858529821bd46c982e30d7135be6b78d88a3a3289c2ae8a229b3707bc0fb948d2a0a07326c9cb8d0ab62e226c4c58118651ae62c08cf119c61ae46754d85a4ca2aec2928c309adf1564a7a4d6b9ade366c35c8d88987b36146c986b91ad530ce61985670ab630f261bc15b12fd2c6e8e88b1f0aba2c6a619cc370aba30ca8e8c55f0ad630f28e0c5811ae335c42b495829ae32c6c2ad8b168b17015c02c858a90ef1dec6b847df86a621dca8c83370eb21f7a8dfc78d0fbe450a322c68d2c7918e631c86450b81193e32a95e28c7b16047c486c90f0a1c4c39f87750c7a193c7334c418a3e125462051bd86b25712562c515158a125456785172cb22b4a562c5151586145cb2c8ac4a3130844096856b2822503a8c3c6cb0d8617028bccf931a0945c6089830702994576179817328fd3f26a1c82de9ed73f240b1850c8a6b056c29a491b831e246a7a5cf6b232e3d2a89fc77f0d0d44862b8819b2241333e0318ccea2771dfc99b5137834a1c7ca2684c106d9448610c929890433edc1768f908643208440b8320a183039c01650a7816a3662830c0c10166347280fc0bd1b31401e7c9848b2c4d3fb6250821525653f262858d050dc20b6a7cac2ab296d349669283cc9ee31c4c3a04f6f8ed61d7437d4f6785fa363c11c40b1816204027b0c04d28e13d56a3694fc9ea717bcaf9487190e2246200dc01b2d893d2600d96d69e4b006caaa471780361c5a791c01b2cbd3c5600d913a9d83006c9dd4e8d80365522741c01b2c0939a600d92f69ccf006cb0a4e6580365862729c01b26d138ce00d962e9c17006c9b040b9803602e2362c01b0d89380600d93bc9847006c6114dff8036512a339c01b0ce502de00d80b69bf7006c96e474980361d226fcc01b24ed377e00d91f49b7f006c92b4dad8036491a6c3c01b2379347600d91be805b006c01645c180361702603c5251b592ea622a94c091ab236439287b30f6e225c45286bf0b3a2352014c029003205324c5c78727ad26269b98604930b10dc49049718072582a4b4c4052d7d21964b889688e571adc2b3872a901f2194407497d8b9e4792432c8650945248e491846692f71b74295949e922707d44894973845e08acb5e472d84161cb2495c525125520d6105883485031374140496f81be5ba24b6c2112d0925ae108932292c7085c9184961943a301a4abc2132c512536295960c928f0d54b7a49458f0655624a1c6a72d0525063899404927f175cadb493d811a59ca164c161059124e62289674926f1b64afd49358f06576a221c671088524ce0898f6e81c3006c46e80e0926312649a0492d84163e52396c77b0e5924ae1028f669253566cb26474f840a1d3a0ddc20f0375249634f8d86924711b42b8844c9243037c8ee491f8e26555a48ed33124a20a5a48dc565281d24360cd85712ce1242601e947c920f03143fbc21b276d099e11e8d450fee099a481c355045e08ac48848ff8ad648ca47dc2172e21009e1078351004d23c6109957e91df084c4a648e586a25122438c87125c1238e32f84952af5238688c8fb105d641ba46ec229045656aa463c20d00e605ea43fc2110a4a165a411c205288e15ac41193ed111205dc18f48778ec61d6cb86836c8b7704bc0998ae68b6f21dca2045b18a064d222d4c01b0f16407a28cc51f12c113fe37586f10ee90fde0e4808d26b50fce25089e687e31dacb2b43c58db617e21d0cb7f093a279a0c3cba923a2231c0c3439f9cce0e841cf840307e239921d1c2591e1d0e861cf8e5307ee395a1cfc3ff0822102c890439d8c1a00dc680428189c2132c89b41b589ba136c263913c82bf155c2a887130afd009e3c0932a804737840e5401b921a06d4140815f26f6009c979801b06b2567200dc15f26f60e7448680230036146449888e3123e180ca73439d92ae057e486815e8687144c29642b5841e581c652415f80360a0428c8d9f02be16da156c5d3075906d60da815f003506d624d801a804745e40118519036a0e741cf884882bf251c4be40238a3206d400d8281073e0e841d18d330a56595449e896d12d623ec0ac877f092a008a015d5a92b69008e099897e80372434015801b09fe0f140119179073e24f44778d1d055a25ac49480d70cce08f414b924f105221fa011c02700460ad44774023804e4dec01185b104960e741cf82b511ca238411e8e011c160fcc6ff402b805625cc00d88f1078a250c27f890702b2057c484802682bf006c15788f080570f144a184ff05021464b848989120e1b5c0af942f0f9e1f4c40a882d064a08f4495887f26f5006e48683c5003645e449e401b804613fc1e285b104960a048bc8973003637ec11e82ab1251006e28c801b004606d42d8824b0b7600ac2d486f506864dec013892906b208f416d82391262383c6ef82eb1bf10d0e07683428b6f0a0428c8da289ff243427f9179124913fe49088dd11f50fbe3c586f8878b0f141aa8357004e0e7c1d18d330502146448681b50dea0fbc10784ff131225cc0ad80792ae513fe1ce839f09fe32ec49844ff8566009c10785a9003608e41408519073a0e7c27f882d0fa624840c1818102b625bc7dc82f51cd513fe013820f05020e121f7c90d073a)) (q (ReplayFast.packedGroup 6 0x33ee67d91049aeb399c2c04d699f5211c47d34d659f6610346f24d6185e63eda6afc58b04993566a4f86ff0bb2399a6a8c11300591d4607f80fd040113ee442888110e621d427d84fd0ea235426aac707063e2214440887310ea13f46a8c1dd0a7135362ee96da9a7734ec6a68991026a26326a6c12f026626aa69dc99f13ce04b44dc4d39a55a2e9a69bcd1d0a25349e38b854e9a471d9435686729a3f00e43e587b51b21345617782f31fb534465d396770f5933fe01c946f000533ee17a8f3a99df0bd48894ceb8bda0b6a65fc221044608947c182791ff12e5e65f8491197e126c5cb4ce78c3a11322a6c54d12252d2624b8b4899c755945004cdf8e2e155266dc60b0732173434992152419310e38981a68f87041c0d8803918861f0c09f4cd9810a03ea667c4712c15330621f8550997f2e0c24a8b7c996715ac2ae8b0e995f02542254ca782c204824a2c49b128932862948c9f893a368a64dcdff02013266a1c9552992b084403c930499233944079910490435a844108ef68fbf1494099834d0f065422163c2c70fbd185e962861708cd322607082a4990f018402e8200990b07cc92c91ad0ce2123208fc11f0d5635ca63fc0371a7131ee170929498ef0a7c1004c738ba64c22156c4ed10f64a4c1564c6f804a0532635c703037a0802633cc6718d63da42738f4698d7133c2688f5098cf3d8c7bb4c638e2a1d0a61dc0930401308636f8f2698331c249fb4ba981a2197c98b4aaf84364c0253dc449088e18742a949798dba14ac38040018002333a480c0011ea51916000864489ff000427f48cb80025b7a457c0012dd9224600096aa91170004b7547e78002496a3bac00127a51dc600096988cef000433b47678002329a3b0c0012a451a8e00086a28d37000434d475f800246723a4c0012c591c0e00091e88d4b0004660466380021c0a2f6c0010d49177e00094268233000408c459d80024e6a2c5c0012571161600087488b0300046fc44f9800248aa23ec00123c110ce000877484030004100428384124f14976427f8a2e2a820ffc001199e0f9a0fdc59b086507be2ce86be82771a04905410b8566258207dd2f500765202023c2b313c100066cd9515008e0a0c6ac877103fe1d7c0f785850276042c07d8c6b193607ec671847d29f2357c0008ce719d6048c27c8cfb19de04043478c9e83f7042c02380fb193631ac09d876703f61bd46af800119fe103466c84ed24cd03ee2ef810b03f60a0c6ac8c6304fe048c07d8c7f29f2321427c8c91290a321a27cc2831116356207dc27f0216318c0fd85810ec203ea13fc27f021713e40858c868b0313b426b8c9529ba322227cc10b008e32646af410b821613e4642804719d60a0c6ac89791ad2101c1418d5912f213e46b485d7006e07eca5f44f9850635642c085850bd9042e1418d5912f2357c023810b18d613e4671410b808e172c2c5866300860eac41b825f0216476c4488471296209ec637476190821fd4695458b808e547227cc66318ce011c68b858b106e1e4412f810b0ec213e23d4c29905191e7628b8525155d1db660c851f15591d9e0238cdb18ee177e12f8d5e8b07145438040538ba6364a023c75f008e1db437d80531abd07de28b8a7a80a7014c12c804700a6095c63b404783ee1d9c3af8583008e325c3a082831ab21604480857a8b0707dc09d8d1f0dea160a259c07313cd0a2e349858c83ef347c14582831ab207bc0fb81cb0b0212cc32a857a8277357c3af876d0df204ec12c8c7a8b0707bc0fb81cb050635643b3875f0b0232ca0fdc1fb18f509fe0008c6283f7357c6108d650f52349c0fd8cdf05ea32fc08982e1050635640009199194107ee3d4827f03f65374a7b8d3683f709fc3d481fb1a6e362463941fb8ece07dc13c836f04fe0b840fd9295115e00e46af8d1f0b0636846918c951aea4b241cd8107044a020c2c59325119507ee3b381f704f20dbc13f8d5f03f6160c6578c95008e3d9c12c8d108b070b842ef8f5484ff1e74650827f1a2a08942c085831a76535c457879d19420a2c6b08d5509b2041c349839b1abe171c6338ba90b1a1fa441b8c7b0066162c46580111a9a021c61d8d508f3b16042c18d3b29ae22bc6aa81070d260e6c6af85c718ce00e413c8d15044a020c5d487e70f3a162c63d4ba9850635642c085850c1a183c6b08ba91aa134ee3d48d2683f707ec69d42e385c608e23d4c7a905da35946cdcc7b1b13357c610c25902751ea61708cbf050635640008c2119410b8e009924483f70b8c45782f303f604ec6b241fb85c622bc1798d6505c622bc17282e104760cf4693876d03f60ce43b381f70d421ea416c42e399be366c09d833d1b120cf43b681fb04760ce41718cdf1b370bc46b242e3867a46c41718cde9b270bb4a644c43a3b6219c6214d8999be32fc1778d3a9adf0d3c1a58a98800b01040024d3981e63ca2678c5d505d656c266cc6930d2a33c4a7b8cd8937b27042ae89bc987b47fc0208d38821708ec085825918d50a0e61e85590ece1d7c3a282830caa30f661e8d891ade540a6c4c55b0b0215a42b38b2e9adf30f42c0856b294514d610785349ad7035c333891c987b0a0c2ac81ef03ee5a6a35cca350ace28fa141c5590ece1d7c2c085851b121d143a194c10506161c8e094dd1b3630f2141c5810b0a1d9c3af85591b12) (q (ReplayFast.packedGroup 6 0x525a8e0c1e9039531fe2038c7e8277171409d4c378a3e30da74cc4d91d311cae3bd872a980f08446034f1591ba3c5264ac5291929008601091c0a8af174467440b181b202c2891c7812245489e01e9524859f1c6416751bb809246ea660c20b244d068e0d18cc098c71e2463151bf86ae46fa31cc8dd0c710fde22b83f6a65b126499654158d5250528a8c53d089e169422580250b4e130a2c5c23b0b1544a62fa84329e530bd472847a1806e3ca228dc51b2ddd167e30687a0875f06641d744b18b3e12c247dc65f11f51cbe105872ea247180caf350518dd24542700c22f1c01382e2458f9285ab191c46e8e0b1bf617e20cec19d05a93e366148497143d016e82891292042448c02d912c9a433e346908fd48b6f12742db4d159a2a515aaabd10521ae13b479d50bfa1323cb427690be889b11342335225a44a555a291c5230f394d061a88a72a5bb0cdca5a8d8686674d041158332a27b2a640968afa9ca7134c96e913c900f52d472944f1900e13c216ac8dd05aa0dbaaacc11b04010b3e167836a996332c49d4920caaaf2a6c1a28a84aaab148c55c4dff91ba37fa9c0c78b0df508261049380aa93083c9c0c77d2701231679e8faf05d241b2394c77d0e522312a99c7471ee215e216ac27505aa0db2974cd1d0a1d4b462b38beca59314a42918a9e8127024c13b4cc9a5a24b249748c66912304644484b1f8752159c2b48b1e98971dec3668594955714546648aab1822312c58555238dba5b4295cd2b9086554763c38744aa3319bcae955159cce4cfc3988432aa13321c9224ced9f5e33b486d472183361c82a81c53f0aed53e67c98422a9ef1c4c21954f586a2368aa75c143028a00b2390c1f51226066439054e7843202f408054dda89e02f46f054d7aada0e4aa64ce49221e104c87e54bf9bca4dbc71f54b3a822527ea4f94a39f66096c726549f84ba09846f25481a902393412a9016a903098412b8dfca8ff13b426c90d89c6f3e6c864825f1c6d51ce334866b230e3dbaa37c23b048e162e004858aa8db494c36385a8a8cf1a3c9318cd6a2f345e49a35465a1be400e71f8259201d38be80182591c5d512e16782d306b551267918550a88b3ec4725825f222951060f880991b0d509e76087e6a7f3005c9fc53f38dda4fcaa0ac36702360b7aa08ce2d1f2e097c8484ceb86de0674675836aa80b0dfc6c3802d0402046c19d522ba45608029fbce39219a097c7ce53038ef64c0a475cbf5153e2fec4758bf6839b37840e64acd959a157456853f39196461a9f6c47d02914f962928c08a7bb08f498c40b9817255b29ebc01d07d51b9637285f8a7a70df410053c5a1be44748388d971e814ef67288e3f1ba2365c71053bb91ba006c3a041ff80024bdc0ff4f7f8f0e1a3c3b28f7ea76f32cca998b12965f156c597515dab323f3e7e78413080e42827f8c75b1fe13d562038f549f9f38bc2028e3a9f0b11f4a4c444d889a15142364e9980664572730ce611d3213547434d9589c23652690cf851f963f3c02dc60f010e11c4690805aa76b12bc5b6486188e2128e69a886109454e761b291f4a7373f941308deea6f7091c12285a3296535562ae8d54a6e71a6c2f68318a6d30dcc5f35361956a2a645248d131561364e6d18bd89a2b364c68a82f11ebd4d0637383369a871b9c19d4c3d89da30f21ecc3db07b2350a596d3dd148604d452b4147828e15ac2ae8b2c90d721aca3946238ec6188a99fce670df14cde2b5955a8c47188c3734fd18e3e3f42390c8cb0e414cae28f94d2a45700749155325a40a4d22991c43b23b94c5e97296d5159d30863c68c20a61f321c12241cd84320732984c6e708654bde97b8422a5f30fc4ade918706b54bde214852b2a814bce36f835511e54bb63c28748a5c7162c12552e1865e10ca7b5c1d51ed549c602c85e724e14b762748c66a593319c27692d08243048401652b9a73a1b942e052b38ad62b9a956d4230a5909fe13f8a9f0a3e2fd2955c9b9140e4bec51c5299892e2f9213fc52504fd4a4e2ad856718051ae635c855b0aba28e2946c211132d49de00d8f6e9ddb0e0448092609453125451444b98e2e12e226bc4d709da3bb2751c11915053a867508ea709aa3a8a933cbf9159e0d1c5e150cf92020f9a852ce35217610048524f2f9e5e433c26c90c28dcf1b9c37185c0a4cb3c8c2aa525b8f0a237437692578cee006a923c61d086548c637686f3086548ae012816aa44304cc0c051f58dde1bdc2194d919dbe364476951e991ba36b47bb47c38f863b628f2d197221a13a479e51c19a3a0f928ccd1991c9a47047225199a33243ac1fd9100a33347048cc51e1aa662c323e1d0ff21e23cec3e190faa3830fe42098e40a33b399c37d51998802439a872d1dd2c4e32ea763cec71d9d27fe2fc8dac855b37f48078ffd1e1a0ab480d472d937e27fc3968a409ff33ddc3b188f29f871c547bb4fbb872e0e648724f838bea5c3a156c03705591d7e11d80090402361c3af4f778d923da63c287409ecf1e143a24f638f0606ea7aac5cf2c3a22fa7a9c49114093d1e0f98f2783d6073a6fcc7630eb21bea121c2430059379e7dd8df91bce104c7e14df9880a101c6f94da1838e07041004d9b87e62e7a6c9cd151dfd218ea3388630945203e84a82f51e5503c640780f09b2310346db42d585aa17026c4d1b70845) (ReplayFast.packedGroup 6 0x3ad66a08cf30b8116762ce96d91d6941566d68740a09f413c82a905cae4715a42574c3b811e30ea75ac59d1d694f5e08987668887110c9eb4eb39d664dbc77356d7893a277a717d72f0f165ce448883930dbe058437d94fd0d425cdc67b97390f165cbc1c981e9248205940f8920f06fe38bcb6b9723197635bab9cce2f2e5e0ac45375737a4ee198a717cde3050e378c8ae828504f238ba93bc8dd0cd219ac93b57358f16237436086c71bf61a3ab99d4730d1d5cc61ea83dd0a595cbeb94972d850e378a366c77b0d9a0c7ab95d6670aed5ca646e947312c90f7e0b383deaa63140ca98507f842a0c7a63ac60d18e940360e4935a87bf039c1ef4ff3a40e0eaa717c67d201a36cc7178ff30b9e41fcb5f46c591ba1e1c362544183f25102b93c09104015c963b185f8ae471a3c21180012d615c8610a820b131918b62e7862d2501019e0f98066ae3f0aac7c9571d818202cc403500d9c7a403412c90d0ae371d840635719846e178a63ac5d118ea480ab6cc2750b8154260328806a737004c1f4479d942a125c608476d8f3a1db2850c01f2e313f2e2c5950887c7589c1f14eb7adb24232754d5bd12c919966da8ecf04be3aa21f2c66519810ce6373833887c7483c1f183e50be60ce271bc6791d6d2d7e71b939b04ba2d7a6f7cdef08023f2a75bc0e905493ad69c785c09b673ad46d9826104aa3ada717ce2f21415c6600e81a7190d58d60099634ae2f17242e790d09fe740fc70882591fe53ad67678db504b23ad2b8ac4870916574a983d307084d1bf67bb87630df95c4e08b82de9c17382c9614e8ba17638d412f8f9896bf096c7454a818bba1092537ca8116be29c41a28a6e96bf0d441a48b5ea387308c4904a87892a2a1a286c49b29dd142e8f991b70a1614342fa91c2ac4745ec1228f93048e059cb1156d9adb23eba407c80f1f2d5c4608b82dcae1f4bf42bf570d9846121ab83c77105be169caae52fda5fa074a597c5690ace2cba8cbd41f056d3d2e36f970692931b24adb8f76899b465c26684df129113368cb84cd1e9547968f290daae135c24566502389b6137481157098a3e3142b83c6732d355c162578bd8ae0730142ae8c00adff2f8c2ae8bdeadfb14a453c56f5983a2f74b7a8c10aa4b12bc5ee472f8e5e2c32a4bd4390af530962ad856718494a5e8889297221d336687a8edf19b23eca94bc68121f92e2ea928821292e2e2a67dccfb1f553ef634792632a51348694b8fbc8d8b192c362868e80b7016c9b78d209ca744bc9b78fd69463394c24a84a114615be63b282a4adeb12541b956ef8dba3e243c28e8308655bb626f84dd1ebd5bae2958d04add32fbc2928a9c9857147c61c849518552b1693a8c4115895b7e29595f89ebb4dbc7e984d51fb53c467888f5d04a63bfab4dd69b0b015b6e09a813314955b5eb58868e96d357d42f7951484132dc45b48ba115d21c242b58208abe718fcaf95023a04645341298fc69717278c5b68a752de62e2a92ed25d18a9556eaad8fb2ad9b3bdc2718fa4ad8b1a047d5505999ba122a23acfd71eb6456c82c847522e55af61ea84390b81314662a855d18a147060f891c0ad773e5414656b389164b0a338c4892c9a19c4590562f9e46155aaacd62f09425aca98fcd9b263d4c1eb668f928c471dac3114e539482125c6274cc980824c1a08bc1172ab1319e6648c6709d6394ab55c7310b16377ab53c6df0df15a9628f8b56ad3709041e254f7a9ee5a6ab50c5e70d2a163298fd31f1511343668685b52d494c7e5b1931f173d15362a68890ad3729d41a88b6ca7a7046c08b93d305b1186630c844a95030d3c1a58341150155c61c982da9dfb1e1437d4cbd9dfa32f4ab8569986a229e2b49caad16fe04b45865685953a125455256838afe13042a954f7869e0d2c54d54df8f1253da923c6cf29be1a6a30cc619248d59f659484a1137159d624d8c08ab8f571ca858491158d59ce22791c6abaf308cb2648d589d6235292ac4af16e1187630c861d23e912fe29e84be985f183469c4a25a4aa289424b8c2eaafb122c8e74b8fabae55f25c3cb87092a2e3a8e7d1cf094212544f2565f84324c02986c18104224c329a0cc0917ce367c61a4d6f9ade4d045b55657972612545cf5655ad3a59aab28c74925c558f649b86732a2958be4d28495133958b62448487283e07ac0fc9546ac531f4c463461f8c3e186c918561d8e920d6ab0cc34b069e2a7ab0bc99b09422afab0ac37f0dbe232ab06cb8f0942278aa68c5a329a14676328919c997b3bf465e84e92319581e3c2919cac0b1e143a155fb891a18d2984c37f261157d649b8f24abe71944a8a471b8f0a4cfa223d5290892111c38d9230abcf3e2444555db8ae6074a30bc5ad0b4a16d430b55558a525552ae4c5690ace2c4aadbc7630eb21be2ad1d5a3296d56ce66e9667296d56c6288850b02c65a9aad4c76b0eca1ab461155a3acce53fa8bec4cf22f9566e50f84a11869566686d936f1f5d54563c29514ab072c9428f8a4ea7e7323425084af140d07b60f681caa0531bcc9f943db87b640a47a44b239646125c4df4fd5a25a4dbc7ea557b98461232630c7650919152601e8c608a7f152429f8464aae72c7424a8b14aae345342759146aad74a3c2c555658b6a5a4aaadd07105d23d02a92c3270bda0b52a4bcb8b02b629d23cfc8b90f3e)))) (q (q (ReplayFast.packedGroup 6 0x35c43899604868705fc32a82872c0a1c4c6b8944482ff11941a18e530a2a0cf40bf84af1866159c0cd8c3f2ce2258c513417f82fe0a2423283432aca394c0ca827d050e4b441aa87208e5b458c8b984d5225d1c8649a81d30246145419e83c511c229c45bc9513261a2dcc03c852b16d50f168d281d3064e0f142f28219284a5be415b417f88ca0d0c729819506b60a240e981230a2a0cf40bf84af2536085c2b3882d177a2b043e9929e82ff24d437786f70512074c091956529a21454143833d25a24f6c65b82a905421c840e882031536164c44287d3261a05fc039815913e11196143827d032a394c1a194d108ca0a241aa8ae32b5511961ad94cb063258d412595aa86870a241a191a529ce23743298465032a0a241a181d320621cb411d80091ca60a1c15b824105423d2428a88dd067a1bdc1aa91f50d461c5c65e84af1b46156c2b386b90942317a65ed2931d262384538807313bd11961a18195051240c411d8009050e0d6c37b92ab0dde1bdc0e9835b028646dc11d8009235e1192633c19b0aa11cb617f94d48687394c0ca828705121cb415495ab047600247c986f70dde2b8c1aa95a5048a574c0f4801f06852b8e28a833d06b6052c1938cbd10422b8c25785690ace2bba571cc4915c615a496a825f1e091cb67298195056e319c1aa8195056e0a24143827d1ca6319cad5829f05420b841c0821f0a2a189419e94cb236e1bdc3778319024611f4a5d950f288a32ec39694bf0ad2159c0398a54aa1f1454a8784af12c615a42b389c0aa1f108c28a8343091a32ec0a98bdb2b924d7c54c54bb87020da40f8834298cf0e0446e828706b6052c37b8c672b56090415086a31e913f26a5d94d29ca75cfc0ca833d06aa394c32785151f915056a0a91b70a262122a0ad1a5054a4d0668482b69f930a1cad591b708464d02729d73f0a2a0654143833d1ca65344ad5974d196d394e37786f72e7e0d5428a8195050e0a2419e8e532b5608ec004897f028646bc7e492ab85520864ad24fc9847600248db8465856e0a841a1c465084622bc1a1497f8246415c4bf82a92c6a09124bfc77f2556258c2508a9f12fe368ca874e538dee5cfc1aa82e1032a237413e82870512014418c81d32b5646dca5d974b05520a8414f821f23ea4dcc08b94151f921dc41008c8702d6347429582730876305465d93b71ca55d2ea5d8355236e534c65b82452ba607ac2d7858b003a007c24684651f92339ab9fc6f70a2a065446e828705120d6cb9f974b0ca21d0c6d6974f048256aaba7c35b056e56ac5c48327104234240a5574b97120a1ca68833d2e965d361548c3517ce258c50f574b86b656acba4c327248a530c410573f832a0d6c28a828705120cf432a86532e7e0aa40c08b711b36368a0c0c2a92b560dfc28a88dd067a0c9c1508241104223848fa81230e2e2b3435c807303021f4c4168885253657f45fc573f8a2a0cf415b973f16e22e8497d8d0915d15cfe15b835b2e7e08640a588212e8f0c9cad5573f86b60dfc37b97430a5a5cfcad5574388465cf67c995aa832b0d640ca55a5848e4c3c12295d30bea534c2d787210026007cad2512b89a244aaa65c2ff1932319a90ccf93048e4c3cae985f503e207cc2a68512951314fc95e43c589660f140a58c6689674864aa943c583a64abc2f2419589660a9c1c682af11ba0a1c3128357151220140ca83c5263f1944811c63f267d0f16a68824720450656144838b06ae0abc1538a8909660e341bd88dd050e4c7c32887430eca36b41e28c43261e09140e9819529950f161e29731239e4f4298fd4d118c7091cad5480596c62cdc6cd8b9f13ce08f43bf880495130d5c153838b04fa0a1c1448a89263e5cf44104a8986ae12cc153838d055e0e2c13e828705122a243a18c630e1e0b64410814b03a206540a68013048a566c9e85023ab9e408c9ed44b38c82194c1c684b32e855d169c395fcae87237499f44b38caa0a9c157838b04fa0a1c14484b2ae83004cadd5219a8724862b9fcf93064e34cc4108115029605340e8819b234a004cadd8890acfb59f47d24a8986f62a24b9e882111b6534c2a593daa9a7091c98794150b15236ea1c94088a97074c35c807325aa529a259c3570a2a0dec19e94d309664c7c46d973d08ca074c633973f261e04742a5573fa7a24f6c8e78437165d236e46d836b06d2052c38c921318cd4c7e64c8c6702964abc9fd44b3a63e12cc54454d38a2a534cb9ec14b03a206540a680131fdf0914ad54f8b9bee3fbc12c8f8aacfb139c2678fe2a9a7074c4108cfb1932319c544967d25aa01cca698a38a57351f405480852089062601d82eb206a41940c4947c995f444c83682eb1f5d1dbe3b1876b0ede4ae230ac615195d4f4e9e982daae77507c8db8e36ae7338dc8db919aae6f33ec41081d5030e30742508a14a26b134489a4c999932522aa03c9010b814b9e7d88ef703623aaa8aac5d90dda59544658b68a24f128428b852513413fce9ef90d71f5633ec9e04eb1812e0d9413b4db19b6209847584fe9a80e3632773cff30c5d310e123858b0e2a08ec0048247048a4c3c2c5801d003e310a772c25b04c23fa22d9c5b325ce3d9426a8f4c9cd739ac8aa912708024532704c25704c23822750c7170aad135e75084d71dca3b9a6c5c0331b155cbe507856b13614176306860b2089) (ReplayFast.packedGroup 6 0x155a47dc28704fa05fc010802b0a2a1bdcb0a88711f2614542ac833d27a212bc5ed48718ab20cf465d8d3306d612cc03093470b165d242578b6a805710a425c837f02fe0a1c2958423005656ac150829f258647d48ee854308aa15da015c17f09720aa421186f72c2a14ac28a82a70042156446e827d050e0cf432886550e6a4bb47768f490cf25504009801f02ca05349c584b300564fcc9b445d5a68e12cc8f94599a0a20dac8f944b9850e5d0a0c3c01518dd018639a86a72dc100861ac802080b727cc4fd8a2310e22882010c17f0c4a0084030805b08aa061c25c833d056e122cae58bdd183a304450a82130cbe27c225cc17f00b6061c03080210ab218941f8896f2b962f7460e88fb1821061e2148061804205fc28a8c51067a564c2ac952480b73144010959318110086170817f11ba09f4143828906aa314425c81870b3206fc0a181451d6a175415b83810e363f74544845501323a34245802d0042018402d4a89a9a20fc47528c888bab05fc143827d06aa12e40c38599038a23740a281430512326a2ccc28704fa0d5425c818718a20b840bf82892c6a175422a8a89056e0a3c2458c152b963f542cc90d695130a1c1548fee80b70e7c3b6805a8e370e04328863f2c79175625c817f11ba1c6c2bf44b998a20d54170817f11ba09f41438289151206a425c84550a5a37dc15b8381091630547468daf0632326469084d7209e175498d92029d1b06fc0a28eb51e4a3f726fbce8d29cd12e625c86f706aa05fc13e82871f820c6464c95b50b6609646fb8f0e9f8312e4144828704fa05fc6288a8929a23acc15b838111ba3f747528f8f9c6e5c02759c8dd0432394e7468100951331441aa817f04fa0a1c1448e531d663e3c15b86f706aa58d4ad5845509160e04170824b05420a7c87292e30b5e2a2460a8e889d670d541548eb31f1f0c6464c8d212b6a097c2d94eb386aa58d47f74e5382fe15fc25cc6ef18a20d540bf88dd04fa0a1c14486551fd6394c25c8573037e051475a852d1d660adc1c08e371fba5304792c0991a393ace144912e9ca73fac72944b98e6a195432886ef0dee237414482ff225e0adc33b8f250a5a12e42bc4c5186aa108c1438c509bef09f42bb943929a20d5446e828704763a9412580091f82007cb8383188b3313849b78eb31bee3e3c7ed80f30b3144be92695e6830f0c6464c81869fbb07147ee4fc18afe3bec0e28fc09fd708ec00495e711160a8415b4fdd837e3f0675a82009ebb44c48b284d522ed3d268db824926113ad67468e65056d3a267ae90d69ca70c6464c802a99db2f7460e896314291d0e46e86511b5a1d0a623d3fb23661aa6354942493ff237432889fe97d3156c5f4436784020d9cb884ae39b0e0cea4ffc7430eca27fa49fc7132de1175649f85d50b9645324f8c499116524ceab5924491df1ed495c4465acfa1192394c25f03291c86ba3835a84e7322415b424384e6090a35aceab01e63eaa351c6a3256d0a06af586b4836b06d414046b5a27213448a644db9d26119412f83a888cb3fac7ee8fc0875346348a384d522fd06567448e5909a2398a0c4d739056d05fe13e8289032a05fc57183a909b60624259846503a6048c08986b50e420cf41ad8acd23e623aa390d1f91a051ad614481d31266044c13e872088cb09f41d481890966136c571817f032a0a1c232835b064e47cc4f895ce8b132e842ae8b9c831309f47298289235e06a426d83a915c605fc0ca88dd050e189419e835b0dbe0cec56b8ced195e161c2c491a711de194c623855d0e52062413f86b517ed1ca693a8c570d6b34142fb8eb4831322cc3a9865b0cba1ca4a9c86b50d6606246f28fa51f2222fc1ca82272509311e5fd8c5b24ba331445995d50cbe311a477c35b050e1894a689749055230d45f395551b0a287c60495d511de30a2676ca79174215745ce8ced1712243429489e700e652fa729c4db07522b8c1438cbd0296208265ecae90ad62e2432a8ba0836b06d465e84e7226932f60da917d22892e8e2ad8567174525fe15282b68e431e14b0293b10eca1d9a1d4c2e115c605fc46e827d050e0a2426d897f05fe01440e987210752194c32083551cce32640d18ced13e3560c2b5925c8347074c1d488dd2cb24ba40d18acd2ada152a390c2ff03a61c824bfc4db15c605fc0ca827d0512189419e89f112fe46941aa8e53197a09fc93a97090b0e162494d819b116620bcb388659115a0adc9d782a526161db265ec289235e05fc65e4e5d8aba306a729c28711f132f614386dd0a2231468db95aa91d723ac628929b264214624bfc28706320b8419e963506aa25fcad5824526160aa4a9c94bf177b2ab40398a1492ff25fcae744658caa119457144db82fe2b8c5de84db09ba438a5ded11309ce436a571cae302fe0654143833d177a0d6c62f88e1064e4f6a62fcb7124aa29e41b9851f0a52595c5cd95d516fd2ef6571817f050e0b84573471b8ca218fc38d4ae7a21a392c7d890dd08164f02571c17f15c50daea1c955306d50a0672e8281229213248c04ae3a21a446427090dc93e318fc328817f11ba1c6a1e2c5690ace2b9c32a8aee86d70dac1b486a724250d0eb4f8f3e82ff0a241a191af03a605fc3288e53032a09f437b86ef2c0a3c4c3b2870f257a5054b02870f11ba36b41aa83c50ed24d02390c65508cb)) (q (ReplayFast.packedGroup 6 0x18948ef8821032e0822121c0210bb6210c00b80e50cae184c98995652aba026449c827d050e0a243a18c9105ba477441091cf17120adc14782031eb10266010827d01ca24e41aa82b707020a1c14488dd0bb6026418c88eb0dee1bbc46586572bba0ecc4a9821f06d60b3c16685c10ce6090a1b5c3812b560a8414f836a91d70d5413e828701320c6464c802101ca24e498395aa8f873d6423a96ed0f85026613e802101ca24e41aa8189050e0fb446e85db067a048ca83804d013214ac67589e118ce1b9451894450ace23aa1edc25f22dd026601085db11ba4c4c3208e6705fe0134a83827d01ca24e415b8287051233ac0a191af234a02641ed89e11a464c1c6444ceb856e0e0410f814908fa0a7cad54ccd87aa19d424341a7834e33320cbc28903a60a1c41083c5032e3cfc2729118834f069c8e74243991203841214197850e32bc1e2910c8133065c04c4c7798ee0b62461c4c31ae23d6c8b9916922c639e44618fd686fb184c1be91df18ee33aa648c9130afd31de1bf832b1195039607282b693ff55345014743a84a5382201cc911dc5069e79e8cef1f5d039631f865504fa0a2446e80210bb60e043c28e671d6a100cb0287430e261c5474180e52c7a4c4c421841d03a6005400b89ff2d36087c0d3816b18ed3ad632a80210bb618fc46e8e670702222c33c8a2505420a1c9e84ccb999611d26abd505004121c66ab887117053a0674084eb09a23d5a3e1ccfb0f853a5e8db93d086e3039c8ee837118453a3e8db971481cf122c7c980e69d1b308c8ee4e899d02458c26c8f5a9d033d7c8b384d322e52786a6c819b13c1397e12f91769cbb39d47e9825f22c91b9e37388fa93e7589c24589f29c1f45a48b684d122c1381e00b8d739ae616bc90e44e789d6139a6e5c0e30919355e24d849d13d9352ea88954325d133b601680e326451cbe3978a0c999b45a4665ccfb07892da631f865111ba2da265ed0a12489133626688b3916610142038e96982f305c0e94cb9a96e58b202fc05f01d5326e74784d51d01323e2468c851e4d31be0a28d1d12dd318e732891295db26ac2508aec878b0f1465e4c5f9e764414176906898a30514a134c47ad66108a60bc14d0222074259ace5d183d2b9e60a86e4959b4dbc75546a389821a8c18c4a8992de58d2511d4d1205127ee19394b893e74d248f994a081cf122424380e72b75278695b94d90b5e337a475c51519da2b3429588ea89cf139c79b49b79e8a13a4871491383e607ac0e548fb830e05346c3811306750d9e194832b06ce244c10048f99d2e094481948df84be094c70748b39cc6104c8a6479d84a6372a397c4950942281238dcc27092a305a372d1011c8a097c7d545998942051a071c0e3218114fe666919f181913368bb9133081a39fa204ccfb0bca5512201c75d11bd0dae08b877083471d742fc40618eb6381a010c2870042100c03082a706b20d5cb488c6280c3008437a95cb0042100c37a828700c25b7421488f906b647cc3b6406183460a2401084030812190437a86ed0de6176446e8287061a461c02882e12d6a10a446e827d050e0a2403095990eda5964af092e880c309f4143836b00c2162cad541a38512008420184090c821bd421486af050e189419e81a32dba33dc29f81d30b3213348f2459997ba1cbc60f453f8de632e434d814b234a539c15b82a12b55068e37a84290dda1bcc46e82e1061a1b0c8c3853f2b3201443b684cd03462b9a29fc4292b321db4ad585f70b1614fc96744098dda1bccb358cb91195100e01086f508521bcc46e828705120cf432a863f0e62006c92d858b0812100c1578a1119964f42204c65500421b2437a86f311ba10248aa839e880719543128bd9181a2d1c10b866111662e3c6658e3314224934af9417f892a26da015c3dd0dc90086143802100561e740bf859908051ba6157835a8813352c6ab840b0812323a0bfc79d0dd200ac010817f04fa0a1c38d82af071a0a9c4f988fb2e6e278465796370ed927ce1c688dd263d27c6106893a93c3311ca4b93fa8f3b1ba4015802102fe0a1c37785990dee1e7438d838b055e564c1bd95ab11ba091c1228f932ba6534c98785a30b5e004c00f805d0a9a5984b5a970d10422df45bf8e89170612644f048fb96fe2e0c59a89e128322e12438c4a113c11e76015802128c205fc39a802b050e47d4ae995aa8e370084015835a8dd300ac01084b90b330a9c1ad42038a4a29d20fbc52503ed00ae01582032b9500ae2cc82a9054e080c015802102fe2374143871b0dd2156419e95ab064e115441093df18bd1ba60a5857f0af64f7c7f9933d0f3916662cc8203050e100ea9b8cbb1f264f442088403081e397a2ccc2030056008413e82870b321db447c445586fe0a7c196896e8407564c37b817f00561154154852d02d214541bf80210ab209f414382890c4a0cf443886e911f625bc0288f8f05420c9c11f874910423c543828b8504064c0a4b7c1c5037e080247dc29f01d25c02438c515005605fc2ac8455054e0cf4a9282a90042052c374857f0af64b1caab933d19c51ba615385590caa5c1222ac02b08aa14b2240d2452b5511561ab86e902d200ac28a837f004205fc46e827d050e0a2415b8de10dee5854438850311f6596c06f966302961204aef857b0ca6115475044818caa1cd444585790902) (q (ReplayFast.packedGroup 6 0x506cb954dff9bfe25ba263c4c709ba459a6e6c6ff2da21b3a65acdcd196a097c12c8ef11f1539665bf8b71173614746d14ddf89963962626c8dd0bc641525d1d1012022096472246eb9ae20f6a33ac6f10dd6232c6ef8ba30cea1cc427f473b8e7a1cea5d7cc4d06960d045d74f278e2a3da2792c08508693c3e05b81009ce75a049024e6f9ce613547374f09a116425426a90849bdf54f46f74eefa17a39f413091749d231774b254e09a392343a12ace091d2209548174eeda3c25492772c2a125c139ae3b7851285b31a8416c4e2385da44726f7d501280937a68c88de9229a17348a54de98b8a171c8a74b91a5662e426dccdb91c4e10147114db98826101c83b42f1a12e3ee41788e6a91ab173446a4a23a21e392412c901287fb37bc20a83fd1bd1085e10b8a2280cf155c033962e9a4f438c83282ed1e6d33de3bd85969997282c2ae8a0e997b4cdc96547418e825c9482a4c779a0a3daa5c5c37316e11cbe39784a11e112da62ae929317ed288e10a928c91b73c341768ffc918729ec2a846e79196501a33bc821070116ce3b5934706760594b5843a3ab6a0e8c2d943d78026007c1eb46538036399c33b4641883a12222a6d0b92132133c85a454b8dbe136a0cec025033a09da0d1c75b0345143e8d7850e82433b0409043c5848e574c9479128811f09dc049808f24550e065c4856717210b56b5c900c848737447a0825f1ded026604c82d51b82190414388dd0dea090c8c3837d884e17dcad5424385120b546e0864d0042116c13e82870caa190432984510766026412181d30de623746a68cf72d224a74693837d06f60a9c1c58cbd27b62cbc52885690a950df667b86a10512074c14382b70702122c6dc869b02fe28a451882a10ada4f6a121c30d19ee090c1bd838b1996052a121c8dd061a1bcc15b83810d360a84373835a81330b546e0864d004202641ac845b05120e2c1bd83b31996052c1ab8655071a0a9c228828704fa15341be882111b6090a1bec3c5239e3a3c9ed42d59b820b5451182b106fa0dec1ac965516d2109a1becdc114460ac401085db071a0b5446e902314460ac46e0838d05aa1be4ab2827d06b200842ed955d0cae0df463b95b729120e2c14382892a0a210c4108013002e109cb6092fd2e1e58349f788c294472e2c16a8dc1050e288c1558eb5ae7a109a749cd852b9d288e37686f311ba0adc74983812b2e288a5c5cdc10132191c16a88998c762374346933e85ab370416a82b10042176c4218013054e0a1c1ab8fee85ab370437a82d489732264b5f42d59716370404c868b0556191c34682870dde0d5425c95051086107418c8013048a0b54a6385ec8d47531c35143a99ae24f6a140c281075112e66e08099055612e2758cf9320612e2e6e080990d160aac346828706b60dfc36f852b2e86541420e8b8a9d5f1d942aa4ea184822442745ce8b1d4239ec12e8dea9d43098412d8fd89be34fdc7728e9104ba37c274bcea10af53a4e46e9655056e18fc39892569c6f0f54abd4dcb88463e4c7174dc78c7e46726e0c287296536f6039817c9b7343fc79d8fab20d20ba41e24ba3acd61bc437588ca8b132e8c2c44d61809a488a1edce7907b63f5a39dc63f0e764672631c8dd18c53546088966092b31dfc4ac402b8cea00aa692c6211d61348e1bd94de99df02ecb2f4773845e35420ffc77303fd0f662d383d899db0e5c692475f84561d7a635c04518d518f62b7863c99d70d34aa44be98f0a4eea402cbe917cd15363128cfb27a20f14402946f048a574c9878e890ec601742a64b2f965e529a646c65b0cba223a514cc8d094228a2665d1a50eea074a591c3d719d927864f085a7256d2be68ec91a287af0f5c6e549af935e128457c417f964612840bf8b229933020ca3e92a704d532461bd838d054e4862354cf2b211e06c476242d78226369c35482d68e53030c02844dba8820cda232c46509b61ca41404ae79d2e108a515d0591c6d23aeaa984bd09864d1c14f8118901f0844b9042d985b60b6408d92b08c2b1854b93967e8dc716bc37194da8b0b08ec004858488eb203c23a8d611ded1dbe3ad876e913300f451547c3842a277a390d089220a0bc47d54599a9f2378a23ac2ef05e23d120cac1951d250dc66dc8dbd09aa371a1b5ceef1d5e097c6e042cf822e0b5a072c0e52991069e9a98020832f498496182a483031e041c388e5105a0784b1440e5881e104472640998042026413e82870bb60ee41df845108b601344a980e5056e0a3c2458c15199503961aa818915cd026601080e512720a240cb852b030202640e9845b2bba226477d85772aca184c9fc40998302008404c80e5050e069c3908208848751142cc86b8841320841e29444834f116c2bf4181832e008420e809901ca24e414382890bb6541c026814b23b2469424482b706b61b948e78a310302159c470419781320084072893904fa0a1c144819708b608244a9824309660adc147848b034e1f0c8e78587059b3cfc7d882f52231090e0cb802108b608244a9809901ca24e413e828710420f1415b828f2afa11d2104c0210bb623740cb86410766026407289391ec20d6c98386e6832f026401080e5127209f4143828911ba176c19e86572aca4c4c42180170486074c0cb84b305ba0b6cb20938f118607cc1b88a24832f0a240e9827d050e) (ReplayFast.packedGroup 6 0xcbe3b1875b0b160cba35ec6930d79362e04c8ff89adb192c0d34d4981324d4a68dc6c90f0a371c7fc4c738d9224263c295328fe31c449d147c9a54656f4b2847778bba1e6234ec4ed18e5194e1798c3c8c131b7c77e44c986aa450a225cff127010e763268020801b00cc0798d830f661ebc3e487a5001a04da002c17509c6102c002437b88a647aa054c01b03ea02a4868837b1c7a097c1428fa086f700fc0fa801b0152428c768803d21a206a41bd88410f6e242482082791f42097c71e437b803607d401f80a921465c5c86883ab080a42f2054c01b007e421400d872301520dec1ce828504f6112c3408f9900863404306903a889718c4451883f1a323e5a1cec01b007e45721bdc01b212102a600d81f52e2e13243f8803f0e4606a41bd8ecf007a17948599059207e30b4ac581d3219a0e7441b884110761e443db92010152000c31986310016166c304844b0ca611b466e46538a2a346c91f869d28ea1ddc6bc83cd2151112e00d849f21750e766a48d29099e4314a31871309fd0dee00d81f52e2e1fc401f872306f60a342258db51d8e0e7475d444b8e4606a401e844b0c663404451840d0f6a2424708444b8352181c74a860d1c22103425c807d24da576c7e9844a86f7006c0fa97170e4606a41bd8633114620fc68b86530bca36d2329c4c90fe2006c0fa9717007e1c8c6ea8c2d0c42025cac591a503a611b43298d1b08950dee00d81f52e2e13243f8837b007e1c8c303860b1ada3754616958b234a074c23681871b16194c68d4dd59d9242ac20286812d925afa6c5c46d089642c26b6c60b0c0e13243f8801b06f607d401f87230ab2562c8d281d308da061c3298d1b089642b485584cf074d194e252869f0ca651d4afd4653a72a518c85644c98fe2006c0fa803f0e4635b4865909d2192173ca918d8b1d96194c0e993b309920e9c85b4d8b807e006c6b6909d03ea432c2e790c9050a09ec7cd903d008618346bd90b6874f173c2028681074d23c699988f09adb07d46b693ad2da135b62ba96d10dba36123f8c1f50d7703dc77e46538e4606a42f290af185a40c481e45e5810a35b49d493928663061c966401b80360dec1c88a6e80370dec0fa88dd0f0a1b7c37d86c70d820cc438a87110e6636b432982410036061c2f2926d25ba030484c46538dbe5c748d7839280374b6400d8fd686631e1436f86fb0d821b1c0fa923f2da60dfc1bd803f11ba1d1421985751bf619cc61184450ca65b8c35d82a327620cc48a194fd003e56ea198c3310fe2030405992dc8fe3237426d828d0096470235dc39302ca4bda329c52b1ce654c483b437b83ea3fe213ac7852d56581a0fac64b03ea00fc010839103fb18fc32888dd0f0a581c3988653056d07d610c80bb27ce192c01f802111ba1cea01fc03f0caa541401f90b5013207b605d8022807f00fc0f685dd214107b60fa803f0bba23747e981d3238207b411988430e721ccc1468015002e0dec0fe86bb04ea506c2e0858b0d921bd4ab846bb83da074c39c828d06f61ccc46e84ff0ce654d20fec03f03ea07b40e987391fa608cc14685dd1086005446e89132cca30b40fe95db002e56fc00987332382109c480965907d50dee350869b28360a74a9a41fd8bba47742458c232a6a1a84a0d41f5807e177446e9311009a03142ba9561077e4eb48d291af22e2506c23481f5051a1884a5b829903fa10741bd94ff126e5af21bdc5dd009a0efc98885751a361a7434c93b283fb12342fc94ff0d3a4b120fad26d007f1d1caf486bb262616940268233007e0a34aa5909b06f607e40fe91b52836044c6ff81f486f71d1c35d804d038a1fc41bd847d2c2205323f8d54b0e8e57a4119803f051a30b48ee909b0d7607140808a25056e0a649e846bbaa9600fcaf48233051a244c3a38c2d23ba426c35d802314491aeeaf482330dc900fe3a395e9046648dcaa58723035202ec0e490a126e247f42e185a524723dfcb57841d090e289467d852b097a39746c586bb1baa00fc73f46bb806a480c3f888970d76397a6c5cfdb1bd6362c77f50b58caa4d4a647cc8f248525fe13d897e81ef1d6c07b41f5853646d4b6182b683db07d40f6427384f209ca850c0c50182210a1e8c79107a1427e24e8a1e8037237484d954b0cd219ac00d509b8f0e1a3a84cc1d3051a061c13b509787720eec2d1939aa1173a8c100507787c634ca818d03112114166a3e9031a75233a2817c14500a10d9e1b393d298db169c2d18c6c9af71a042028ee6928b0754a26940885170e6c14548778a5225120f1c18f25bd05be3bd88771af607840ee81e302dd408e1a88386a02714ac80846398df61a3c36c86db0c7140461ab917aa01b12bc5f04ff3abde49127f7d55518113fae159937f06a254b27eec34f285d207e40f8d3e9a6f1b7469b4fd9868e0d345b044c9a136427c86184c9218d3f5eb4a82b68c2b121c24681f90c293f5628380629fa715d40e94fcd8c9600827e0d39d05bd0cbe19782469e7f0ff479f8df29abf10cc1978d5e83a308640e88143028a37fa311c62306753cf679e8edb03624432587cb0f1a162c327c7cae516d65b3c5c04f6b89362c727acc45f08ba1d1a7a4cb8707b53d1605e80229d131c9460f40238432008a740c5db004105ae7408e8880c7018c0b54f3f87fe3f32751c5051d451d06aa587409de3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139468f88a3117652448348d6720cd004630580850bce00443f440a19da6437c14390e11c7e0014036c42321ae09648078f93051e3834007c27920850036185800f21c60c2c44f8287001a003c6f48285000a0fb425d88410f6e3b8c029cfa12209003e143830b223e0a14185911d0b8a003c44f800d00663b8c0d89119089e441420190f90d0232c2007c30b050a3b8c44f800d00660bf483a8105000a0fb417084030f8a05d4889841d21de0e5c02c8d111f3500361858e50800b57b41708309113e014c002800f05fa419415680a121ae1a041ca8f45020a564c019927f04f2360c00680f320861eb403688ed2ced0e56ac9800521ae014c588927f056603cc4d942ad800a57b471f40a1800a0a1caf690e0801f0014af690de800b014c44f82fd014247fc42087cd10f641c444f80a100a647fc42087cd10f60b84276804123ee20dc143830b23220e941ca82fd0612564c710907320d6001412c906d055a003c13c85b1161a031470840a1850e0c2c8c8889f074a014c17e830905c241d4266810509763324274883710821e443db9557223a39441a193df2216096480d82790b624134877927d18d23b8c22b90f880a757b405082e106120c2c17e889f050e0a147cc80531e963ce20f7c1ef0c593d2e6f48405097620f444b8f4b1dc63afc276946a9e97101425d88410f6e3d2c7d0d27d1f3709e48264f4b880a13b425d883d112e21043db927d28d63d2a79cc4052779014e7228041072a345c20688410f6e3b648349105044e04140298f3904f22e9c8234f999c9a440420393c49efb43a41cb80591a2209e4824413f9dc206c488b4137820a52a2050c0a124fd03c6340822701e10286143830b1bd2227c17e82e121ae564c71f906521c2438c86f80f3044e041434a868104b2403c05090d501e3179c13c9043072e371a050d1b72c4e0c7423780f080231f343db813701420042007c89f09da47fc42087cd05c2010409f800f0f6e4e4a7a5c27920693ce604e806900213c8688a81b11dbd3c362bd84689e1751fc8854f01856e09e415241cb8436072a2e9c5cd0ba643824c4c5c513113b9e2e78a2c9d9758844d94d638566008244fc2870b1a0c247a1400b81e600c43d587b700f6002c44f4bd1880e22fa465d1c904d5163614283091d3e37442c680f31e7516361848e9f04f23c746e8830b1bba0bf47908f4100621a5412c8f0d0b1a1eb45d3458da3aa343c1478f931e720e5c2f3858c90fb113cad947e3865a4c3a3e3cbd117a51e96330829688e7567474591b7035b4a5421141ab86aa0e4a0c9c5c11b5a232c3a24055894a06c40d681ab00620a1c13c904b2236356c88a80830f8e08cc22795ed220243d41f680f3113e4aa4b0587ad0f5e11cc23891db0f4a43ac21a885f0326015488747c78106437c2e78c7f2201015643e81750fc6015403d47c5806204dc3e387c50f621e946b1807a9a1b45444218015002e343275dc5d12405024604880e3089104f6082869502790b6eb6391f305b53a8e0e38ea31b410f662da83d898d73aec6354eb587363b2a740c5cf2419158e107902283c7158c0f14e318ace38c213ac65504e9352e02e94a480370cf400d45ef8c8e3a020ffc5ef03fd0dfe1bf8f4a91d70dfc47544dba96a136a47dd6491a9500a601488fa88130b8420445bd8b9e3b9a2cec8dd0b390f662de83d899373df464d4e3b91ba4152338c1f30ce12e5e383855d0a6d241e2b8890696fb0d548bd404796fa2e5c24b80469c630844292831e9adb19b4159809912c12f4624a8bd087f30fe485483fb1c750fe61fc84131c61302e2688dd689a7570c6058f0b09a63f8a605c4d109d63c025d6c495175909d63258c0b004208cc13a80991ada0aa475a4d6d8c960084328884300264c4c119809903ea107415495ab04861b94add964d2b8255cc097937e981709d404c82af12ce0a1ca084967a9ee4bcc912471b8a2a4ed213acd6d050e192c4b386510c7e09d46f1467b85620abc5088625181a069c29f867b0512156438d8b0907221fdc607855d18151c6e2b48c088cf71dfc10a9551110e22b4a2e82a7168d1846308867a8923124438d4c4f86a22f6a248c4910936313a7bdc5a100413de604c963a8f8303e43e0913e9ebf15642348b1a9ea30d6415b4f35933212845594f1f8eda573a342c21526da1a1277fc4a117c13b463c682b69d4f3a9c3c0877d187d3a9e5f5877917d937767688f7b1e6a3d447af85cf1dfe377445f88410f6e3de478582851d4e49f478f4f799bba097c7bc4deba96247b46f549898d0226246b34f359bba3de47cc82611e693e6619e825f1e16478c94a4f97a752482a78fc2791e3d3b466ee8f7904be3b427bfc0f3199d3bfe2028f789313179c4c44ed1850e3c2a3c9c0590f2651e2230c46105a93b3e383855d26050f3624e956683f7476c3c8805908e207ec1e64ecb844e5332764c40d1ce90cd696183349d8f07243a34ebda0e61c9483742e7a10a419417390e29d770a14a634e9584f64e5c15382769cbf42548478725212533961819516945b00f451644e989d20104672813e9cbb31dc2604e3da466281a16bc19905ae0da2708ced51dc63b7c75f96a11d7917b662893ec86cf17b41b34deb80762e9a6ead5bd2a29371e3069215241536d627984c08ec71a04430475b85665a12165c2cb0dc5) (ReplayFast.packedGroup 6 0x1a6c2bb8cf91cce40bc18686451c5e150c26d930e8c5b0a1c37245d980e62a6a085c10b171d12fe2e3814b097d0306004821b018236fa19fca75067e2a122e9cfd91755171e0d485c715725b6c53a45c7825a04bc5c4458d82b61e0c28f85328afb002492344e98c8e2262270c0090a06249225dd6bd1d1910162418466863313842718ddc862b0014636823884870c64002831483df090c7a084bb1e8607bc79b84051e5609846e844058b1a4a520f7c4bb1e863cec7a084e91d3e07bc41d920110721e5434084050b9e58c2274cf4109763d0c79d8681080a173c1428ef71a3220ec900920b04f63c720cec8dd0b8209dc38c819c897f090c7a08dd1097e0a1474f44bf89763d0c25f8f370b9e03b420687a104f2020c78e44bf9e82374412f8ef704c24a540028f2a89770a1c12144b79ac60262201c04d008a11b21d6cff725164072185d29505190c2633c82b685fb086c1ad42c5ac96169ca3a42bd858a3292156c44f1a19089e69c82bd1a2107be2e48968801331e46ae8259001104fe30685bc827b08ac6fd866f0dc6546209bc5d91ab237ec27f40f18f0253c2051c6ab19050286295842680db1e2c9aa405598122aa4292970480a7001494a404181c61222008c6a12d510036b0f807700f2266a002c00506160034007c2851dc5003618580050142438c020911d1a2e21043db8052800b0014170889f001a07bc05082870ba60ab402a806d21ad0016170889f001a07bc05082870ba60ab402a90df001e0b8444f8005001a01040f780a1050e174c15680550d2a0c2c09b90db21ae1a0412c900f01e2089c86a90dd1f26028c14784d91c1a436482185030022382a007c0a105c2227c006804103de0a1c2e982ad00aa1a5417e813d025e1afc45d87b521ae49f4007413d85fa0284170889f000a003402081ef050e174c156805503624374019830b061204f49ef8f0b21be174c86b80f30d024eac09f82592086108c80780111f26140c62342fd8e460284170889f000a00340f782870ba60ab402a81b121ba06a42bf42ad814201040068287113e0b8487086952206101cac742278b9a00cc2ac84eb0e4a1d1c09e8c3f00e60acc51341ef800a08cc006889f05c249fcac98d968147227c0208033001a0b8493c831d236e400a036c041000a0fb420983bd21bd0156276806d1a5101060028041077a38fc1858e51113e0b8400684ed050e174c03691fe80830014119830b07da0bf418482e12779004629e8cdc801b0bf41859075000a0a1c44f82e1001a41cc051801120e213b402085cd075a20f444b90691d7a015209fcc0f181a0416aa5909a801b0bf40068005014708cc83240a1809e00148eb4011874a36e4008907a801b003417e830b20ea227c276800501423024008c3a50021028683d8e27080e3022008c40d1b723892006c2fd061641d444f84ed050e4644020800505c20fb434e8837108220f443387cd112e004400640558d0207ba008c1072b5e12dc2be91f6801b227c17e830b20ea0fb434e88370f220e942118429000a0a1c00690811c5241f402a80111c1609647ff4011897e0094b23400d913e0bf41859075074a108c276800520e23884834868104b230d4b8f8ffc800b0bf4170889f000a0fb40068011050e0c2c8c880a30142388483883a5084641a412c8ffd1f2609e414790351c1a0a1475f40a385c20c2c17e889f050e0044006800507da41cc8c880a1897613b4036c83d112e51aa02ac4f30a0651e483c4011850a227c02a82871c9e0bf48398105001a0044275855905c204fc770910301e633fa02ac287061600442ac8747001a227c27582fd06120b84392828503a62cac0d88f211d7e1a5446b88b72402486c76c4011850a0034143889f05c200440368e4d1e42437c76f911b089e173488090f5292a01543d993c7221101b600880a1000a028c71f806d1da5028e00685c7000a227c17e82e1044e3afc6db8edd1db2041422786811dae028c9064227801a0014143889f05fa0c241708227055a392c2278e42855b0ab407982590806113c13c905d208a35fc262d3a924f9100e01c906f202a0414201841d1ef9100e2138f3d236e0c7426242ada1fe113c87842278072171c113841d055a100c1ca813720d1100e7108e45292222846b342278c160e642e384031c42391472082270d2a485a201c0850c160e6401c85c7072a41a48738227020a1a5493843958d020e52156d0fd08063922050c00d000a0fb4143889f05fa04fc83990e11dc2393c2278039220643dc0798085014a1eb43d981fb112e43b4a48841d22210046050800d000a0a1c44f82fd05c2004475f8db71dc23b7c76e8105089e3b6476b8d670147226c45187910f9631a48dc8ed5083a3b6a008c00d000a0fb4143889f05fa0b84008911720e6393c2278105220643dc0798cff0006021427287ad03f6444420e90ec8023003400283ed0b9a00442278e4b222a43fc6c186810f5e1edc3ca88a50c0a166c6bf4011913e00e400283ed05fa0b84008910120e2393487a80f3020a02143e280a302ea1eb488781fb083a43aa008c00d0b9a227c01c800505fa0b8415684e9083a3eec31686811c8a41a487890e7044e041434a80108c5b09e482e862f11de228a274c00d0b9a227c01c82871c9243f48798403a52e0e560798cb0855b003444f82fd05c2)) (q (ReplayFast.packedGroup 6 0x11ec5a74185863e2b845a7863302a62d0405c89d114ca08343358595110a1f4c385835906ae2cdc59d812d03091c2e532815316821e3485b851f12f22d5a335c31f15c22d3c0a98b410ab215ac2af847b96ba247c5ac431f969e054c5a0831f07bf086c3c693a7120e0f7a18fc0b913a229941068b4f0c66165444387bd110a1f4c0a98b412cd22cec0ac8073063e026c3f08b5702f648bc091847a8c6723743bf877b16b62d743248632863f299405c89d102a62d04039870b063d11ee5aa83efa38248d20a9c1530e3a2d5a0a9c153166e299405c89d119422d2c36e852b07de48cc23d8b55246a0f4c0fc866b2b2e2d72335c55d169e55bc5ac447b8f0602e44e88a6501a223921f7c0b913a2128424b8b5b16aa0dce336894c85f302e44e884a1092e2d6cb1d8b5482a7299405c89d119422d2c46e809905f22cf4335871d16ae1b740a98b5d0f0a3a0c7b484330e8a38ccab08559169a0dca0a9ca65017227446508b4b0e3a2d5c29586dd013208341c2883110ba20b43e98709169e03140a98d5328522d6c35783ee82a702e44e88a650ab215745ac847b02a633d409188c68e3b02e453289d102b65bca23dcd410172274446e852b19e657e491a869907862d54235842b08f519ae170866b14c90be61708a6505f219ae570851982961f8a17cc0b914ca27446508b4b01320b84106838510622174444882d10221f4c3358b5d169e031417c86af0a3215646a9907f16b61454929451994ca02e44e881d3235e048c28c8b572c7214acafc923516b60f0c5ca8b5485f353945ac96670ae20ae40e9812305f119ae0cc871d0f061e14a0d871501523da491f939f0d42554c5f486f510f6156416d866b1aa649d42c94633926e51b2239c6bf08490f7e5ae855d16b10c7e1588b5a81730acc31982a914ca2d6c1a88dd31062222405c8877169502e6154831f166e18cc1598b5b0f0229941a880b9167605641ef8da30a6612545708cc9169d0f7e15480b90c660e0c18f835b14ca0d441598b5b11ba145428f8b572c460f7c5aa849508e50f7e91a83df2ada058c05b40b98552238c7c98633056629941a88b5b1ba620c44448781041e02e4b7596a50b2d238e18f863305660aa4532835116b6374c418885d11121e0410780b90b2e0dcc28a851f0ab22d5caea93472dd641448f98b550786554c32f847908564cea05cc2a9063e2cdc1598b5b14ca18cc46e8495169e2d5405c923512ea2d5c2c68ae0863f18cc15982a914ca0d445ad8dd3105e22b4418885d111221dc5a58b4f017e55b418f85150a3e2d5cafc81db07862d5432f849508f2238c1b9842b0c4a1564234431f855218cc1598a6506a22d6c6e988311112083c67c8b5d169e02fc6f092fb063e2b842ac967099f30aa431982b314ca0d445ad8dd31062222443b8b4b11ba1b244578b570a3e12bc2ac82750e8d33a61418bd699c70d2cb4c402d843253ac8538243022e00b266ec5c7162d33264ba8b54994b1f9c4454633855e0aa45a040f18f4a494407845f98c6633a4305905283274eb42fc819286bf06341af4c87a45a0d7c0c68b2698174a446ee8c0b1bb11f8e09681ee8cf719ecad0400980121f8a0c9c009032504de0048136990700247514c7980125c4a2f6c0090bd931be00493ec98b300246ea4c3b801230ea3e4c0090f91074600481d08c2b002430a436780120d9a628c0091f81311e0048f84965f00246af4a89801237fa33ac0090ce925be0048ee4859f002416746e780121b9a1e2c0090789023e004808e92d30024b8d4925801231ba480c00918a123be0048a8891db00244b748d780124f5a45dc0091b4122de0048fca91670024b8846198012186208bc009022d22be00496ee8c3b002430e461f8012187a223c009088d2286004965091230024448489f801240a244cc00926e5225e00490ce91170024971487b801248c241ec00923e920e6004930e8fd300246ba47e78012321a3a8c0090ea118f6004863c8003002400047cb8012240227fc00909fd1f16004888a8f6700243f3477580121dd23b8c0090ee11d9e00487668ec300243b0469b80121a6a381c0090e051a9600486a48233002408c45818012160223ec00908f910ce004843284030024100472d853654821fcc4a12aed0a061fc90a4832b0a04266819508261034895872c8f5f002484547a18f423d4c67147a1893a338a38cc009037a53ac0e180008d7f109c3cc46ab98ae316c5fc8d1316511a76597855f0ad215ac62c469185721abc09182428c8f15ac1058d3d24964e32322c20d26f913a67c995bb2c99136e00494c301d61dd2232c28908ca244c31682870d160aac15980990c9a5cf4246810a88cb0024316868b05560a2413e82b30132191c31d864d11ba0ac491484db1cce1914085964f091a3e4c717846506b646b40c380292cfe5ab400b9439281646bc6a1446580120acc04c86470c9a48a415584db0d1618ec144868d050e18b4085848d1f2638bcb2788dd1cce0b840a1830d06aa22bc2748fd512de5cc42e086910d3a22cc6f38d2d08ca51a234ec46518111a5619695aa89b70acc04c86470c9a48a431682870d160aac144827d0c9618ec0f591a50216136c004864b0c9a15dc15980990c8e18ec46e8e6709d2191429695030e2e0f74b2944f781ce56aa26dc009037e1a3434588dd09ee) (q (ReplayFast.packedGroup 6 0x237477e813701ed162e0fa93ac8ac71ccc39c84328a37159c55c42b5a906292c28d85b70ac60cf42dd8afd1b4655cc58e8d9f161212bc2c589b5056a2c64aea894d06b63e2458f42b58b6e158c19e85bb15fa368cab9858b136a2c7415a8b168a37162c4da8563067a16dc58e85bb15fa367c5848da30a3655ca2ddc5d50b17158c19e85b7163a1dfc25089630b162bf22b1c5630b6e2c742dd84a10ba916ee52582112906158c2db8b1d0efe4aec15782a7136a4e1c56f4563a906292c57e867329ea2bf452585b7163a55cc2508f6b161226d428dc52b162e2c6415ac15b0efe158c1a8882d095e0ad428d8b1f0b760f0c7c4964c8ce7520c2db86731ed62c24373c42904662d7a339cafd290653d452545b7856219cc58486e715fa0acc4da82ab15be01dc2db46738ce617e458a41379cd218dc32185af026e581a373c673162a0acc3738f7916111b9e2948a4a8ce70acc4da80d1092e2bf43c188e51495181e73387c48bf30acc7bc45d5855e26d22c5c33d06ae292c5788073257d154e04c83b8835f06bc6b3450f8f1a4ab2259c12f026a29ca239c12f02662b92222c099051905462a981512d221c5a1e6c01d2a110eb66d5869f259d0eae92c8a7a875310942ee8472873f070c63543638df637e436f946e86571dc4121431f95c60d6a117c31f0b2107ce78184ed1fcd06864de856b0abe28fa0c9c04502261614abc4047879a011a08dd24f103a500c3d2402f855e00ba028d20728ad00be0c982b306021b1c010835b065201440178017023608e43a8828c805f0c0402884b30d421b1c376835b064e1bd42ea832903260acc010878501820cf4117872329fa0d7438a836f287210cc3a281e703e60684611855906c6181c01780bf0e8500be0a582b3051a08e4009802f085255041cf876d2dea3d3c6808e5b065640821b1cc2319ae15642ea87232bb210941cf8def005e1db41cf842502960accb7a8f4f2b2217e444d88a323aa20fc1d58e5b075a0cae12c914080a30c0435086c706b60c9c15480c102961e140c9822f04f2187c13d85c100a20b44a7e87151c021f2ca9742d1804a0b4413b419386021e1437a835b03260c9c194832b06024a542ee86a1045e0efc009801729fa1c542198c23112e31dc72e95cf05662b149e84193864e0c0494a85dd0d4203040c981e703e622cc1b3836328720ea4ac591fb05190ea639e86550751064e193832906560c0494a85dd0d4208bc3a881930866111432a86e72c7d11161468f9f11c5064e2ee86a1045e1d9439987130e2a1cc46d6819305ba0f5400b802519ce11a48e343e18b164912060c1f501810bf646e8dfa85b7471c00b8c708333237433940c181821bd405440c181824ec413d8785247e0304a0d95530d921b0416d939f0aea156438a88dd0d8e06648d894c3262659a49768e3300365504214839f00a906663c2923f0182506caa986c90d820b6c9cf8575276230b40cc871511ba1b1c39181a91b3202a443d88e31c6637ec3e5963f0852572c17e40c1818202a217ec76d07c1030637688dd0d821b1c364878505fa030433982a7086616041ad87330482143a060c2fd0d9203049368187051a187c13b40c185fa00fc06086f50f0a48fc46e86c10d8e1c8c0d481d31fa61ccc43d8e331bf6111401183e1944a45ac77491590bca44b217ec03f018a02ec06086f51c9210a4ae5961e81831bd437688dd0d8e1b2406082fd0e6636b41f082a706b6090428780c5050a3a4a287c1d3235e549c19d43e185fa1e1406083e104364e9c6c243e18e661b241f082b7100e074c93681870fe10f8639986c904324b6405d833127490bf63c280c10e8a15d46c240c18dea1bb43c2923f11ba1b040608e33259e334401f842881831bd43608785247e1bb496786c90d8e237448f82fd06b610cc2c0873307ba0f8415782a7066203ac44880c10a1d247e967816920a247cc33995530866328c19d48e38c3e2fa2463c2852349080e9da82031711139e27389b690ef427c60448159bf22282403c2892e6904de39881368fab0c9ca3747cf86ce20823c0c41d27091d3608a858526b51cee8f69492858b1074162471d9a6a472c740470b854e351a335c24306360d5463c4663a28629ba322c97b1b0918ce36f8806866f086405d88dd066e0abc7298a6e866f0abc32294f70c8a1b7c31982a91f2602ec10c833d121a008c080956d030e530c6a58e73066e1dcc2d185af009a21246e6464581763aca319c33d0176535a28ec5290a3a2b2a25ecab506a22f8a23dc5df11650f7e15995d105660d441a28a8a80c31cec364806111e507ee04281fa85870b0c25e4323abca487a17cc7652d5a47720c2c0990caa069a0a9ca6502a606140a98a6505f258641a48b3725e62cea17cc78d02a60cf44098b5d14ca2b84b0c8349166e2cec1638b3d10460ae48df418586a22d020a9c0b913a2054c24e8b4b01320be20a9c0b913a229940c28b4b00ea14a473b818501722d2c4e88a6500ea05bc5ae8153168214a418f95fd16b625b43a6820d1b020f7c59d81591aee1f3c3ea88150f7a0c8c9178b550cda198c59e960305762cda1efc3571c690c7e03a820d110a221c3e987bd03060784322418582a62d0405c89d114ca08340c285150a562d5c18f8591110a1f4c0399350863f2d3c18f83df15c10c7e2ac856b0abe) (ReplayFast.packedGroup 6 0x18e60a5861181825a72304c14b04321dd22fac78b0c71177e2ee86a105f9170e2e381ee8b57005400e81871e2915e68e38d4d002a54a474d4095a8a20254100454187ce14ac1f544d385661454ae082af2e4654b2261cc2b25e1120629f96f712c111ee337866d26f10e263be8389125d11ce2d785a7248a350a225c18d27f910e67c995d3091910c62438041022656a21f9c17f025e5562177c4392e1908ae0f7906305de0b947c84185ae5a0abc153822b0f12194431f8185048e18446d69308830b17c42fa83f3030a3bf21f9c7310c110fa6118949e87b72e7c1f989e713e22d8a1cfc2a704ee1112184c1e903f246bc63742df81320a2416f839d11ba014c159893905be0ecc6f082a9289e052cb1a954328921a741aa824527b50b7e1598d56859b0fb413a42c9872629ba161c14b0c5607062399692833f052c624862a82d728ac14c973a82cb10c4423411d8356059416480b7816e55b208bc39f0519031e972808b829607ba044c11305fe5072033c0890466022c04680672df64c4c2d18ea52b55019e03382332b55019e0338117011608cc0448049238e094ca43948d02d6168c2d28d4b2472122406381c32016091c0368a250dc9031e10085df037a031a08bc0bb0111031e6c78242811708cc7458049291a471c22588dd0092521c2d280672472094c11991c702d6022418d81430082289404480ad01fe23741198049238e05ac18d81bd29d61f9c6f140898466022402491c7033d022608e804904f624f4063828901124dc4a4391c70c82169c033808d0e8e022c58d83db144a0ac410f408b8e8e031c044808b12d231bc08b836f2bca289458d90fe823b023403386eb00ce094c49480ff01fa0acc024808d2ae64dfc8e3811d1ae2311cae084d3181604bc12f8f7282d70124a4385a3033e05ac0e1815f0ee905ae033937104a605ac05082c282d702340b58067290e169491c9371011a067c7a38641291a1d1c2d381c10b1251120e0cf472df611d4410847b01fe09ec51295e5284a0794ad5419f82960234a468067023a05ac0cf8c0b0382134c01a948d0e8e521c2d292390b862c6c90187ef24020b340f784d9220d0b368c7915f1ace46320e0c7470381067e0b587470136067c0e0cb1b0599067e5748ba1173a344c5b882af0562366a0b5ccfb02d62e2208ed4870b4e0b0c261850519c204743a8408d80ce02342bc409185c21f3c23a408d80ce00fc2bb406780ce02ec04891fb0b4608cc046815f9a9656aa08cc29f27a1038e2508c3e811b0234048823300ce072402491c723fa071c13d94391176045c64191fb0b5636340718118822f0c6c121811706520b7a08cc0b31b0e0d6c6fc408d823202448fd85a504a602342249269232d046604880671176012413d94390382071c0e491fb0b5616942d191fd238e08cc12980e3011a11246c382b1054e123463c875f24f62084b0693d081c702448fe8067190601240e081c723f6168c9f0823326e219046c695e5144a02cc153875f27a1019e04891fb0b5647f49f08049238e019ca4e80c7127a3c8c04480e30f5e057a071c57f2a9603dc691821e80cf012404880e323f616ac2d285a323fa471c1198253056604640cf81f10ce22c842a08547034a0aa41578067048e54ac805883d0e7a50420cfc091046601248e391fb0b46038c08c80ff0b56067c3f380b6833f02448fe87510092038c13d91fb0b56471c11980ff01fa02bc15794391b0e31e4184411981fe03f400f8119033e045c65382af04960c26121835b1bc5038e0a48d512abe043c3a8409180920c240488149021e04443a88ce081230c2498985ab0b4e16942d1823304a64dc4a8280490336070c1f480b309021d3408a87af01c602449a695e5144a4f42240c19b1a06230c3b2941f07ae12021f4c19b01fa03fc05687af1a0631844614309851209ec1429439061203f407f8049290e471c2d387470cd622cc33b9444861309eca1c88dd050a0a24024825306124fac1f4949d018e3c8ca24926501124c9c35395e5238e1ebc10f8a25071610249118b9107b50fa69b8825306124fac13d9439050a0a240248c67272a4d343ac87650d4e57948e38a25081202841ed86a307010c26129808d127a32147a381cf043646542d28449191e49a418443b9a7b63a946f84253883a4d4c20e83b904a60fa48c18e87077a097c7f043e9883a0eda1dcc41d0a06425a129c41d04a60edc1dc85a30776004c1f4850321f5094e20e83bd2cda4dc41dc83bb076e538c6d785a300260fa4281874304a63ab46f68fdf01e61a0460682b314211d0e20e83bb00260ee42d183e90a060ef4a7193711b5e0edcb36874304a71dc412f868104a6375c7948e052c8a31d470c47719dd63d94742918501e60bd412880fb204e020cb22905e8e8737b42098fde8e7b0b743314739a0123e741288e388997550c2608242898f131c8b184cb22e51c5ea0f8cb88df7440c39290fe821b21ac0864673842a1f02315cf2d0be7373c79886730c563ccc12f85c51dea09e42f98f971e3519ce3408f330c570a1c31545d78106175c63f462b84be3bd2218c60b10a64804218855d0c55182639b84328be70a1413c8e9d24fa3c6a2eac21b27e112ce35b8ddc864b08f44648755064911ce23984b3149116ee154893c866b48141f585f3066916de3048a6e826f)))) (q (q (ReplayFast.packedGroup 6 0x407e800111ba02b40e481bd289e019c24080450c121c644244001837a070c37a8289050a031403385e301663b1c37b804508ee120446e81c90a5a19dc38c800128e21dd42f695411186150426d883d11a64a3a2f6c8dd07aa120cad480e90b3a17b43254677890214b4062865780ce108a325c9332b55141614f8f92890314ac05d80c50a0a011405988dd090234dc38c814d0dee418414481c3037a080423d868e890323740599061051202ec0628285038606f41008045022a51c43a680e10dee3d447de84808a0b14fc14286e48903141428196df09024f42322cc9b0ced17d67b785f485db0a342328020801f003c17681ee8c2707bc2f9ce2320e117b64f08c668bb752dc23545c7a002424412c8e2c87f723743c582892e6506061a88180811b117404641fb87f607ea2e1c4a10da100260f880088af31b6c38043d78b460f5a1ecc6e107b10f3600983cc88f70acc23d454f854e3e4a28dc5ed0ee9142e1128dc689a723743a044c3872e1e4a0b7c49d02dd12fe2e48d7a885b0e2c6484181841e0602207c40f131107460e88d988817145479f43d78b5e38da1b9c43701cd0c5e7d28c931f6509d663c8242849b093413a82db021509d612682b3056a56042b49674849b042c29f866d049a21dc2b482b503ea426a133c7870c961cfa126c24d093a303c2b38c08849b289c2b38a1e82cf5894b1541638ef647ba030c06104ea50ac1338a9b15820ad496388fd049a2afc9b2899b24664dfc28a849b155202de6c280df0d12058c0b380b684eb09d41338a9b049a2afc6a9923313364dfc16dc21901be02ec080427580c20b6a133c2af00c22b04126899b157e0a9c5309419157102d618b82b480c302d403094f704ea07d413382cc84eb02d403094f704ea02a4166c2b50296184a13ac061049a2afc13a8aa90c060b3406086f52cca0ad40a585c71e9a3db42058dda859b02d403094f7049a2afc13a8aa90f0a2a6c7b487472a963dc438a8559157a2a4c8c98831105220bc413881d115a4d5c9ac91230856021ca58860f156e215c401826b12ae24844cd406184ea2aa43c280b50d9201847bb95e32a963dc438a8559157a2a4c166833d06aa2a6c1268abf232620c4414882f104e2074456935726b2448c2158269156e24840c442cd80c2578c2ac80b515361bf428a92c680c323f403082678aa63f3205ac24d157e02d43018275155102d605a833d049a2afc13a8357055e0034542899b054e29840678266816b0e4415a824d157e2ae4ae2899b282e0a9c530402d8432037c93583d7016a02b4760802c84eb0b3413a837315250b36216837315260b3413ac71507da030413a8f6886e712fc1b98ab9097e03043c284c3055e2a6c963855b1e262af2261c0c10f0a1454b1b8d84897f093455f877f11fa0ad40c682cd0d921b043638a750b8e2ae441a8569249224b4441961726fe4b6caeb83d31b090b361668908891b12fc15a442d856a1b2418b437393361e141f68275049a23f491f80c12c2e2af47b482151d062ae42168aba862f052c2e1424d85620c5c19e824d15362ae432283731582159c963437392ce0c5e1268a9b0f060acc4cd929b1062222418b94e9156e19b41b9809921350dce54d831705b612ba18bc51515364a6c41888891b0a093454d87830566266c10988fd062e0b6c2ca849706e62ada18bc6dd2c721e2c74189370d8e37ec21942db8a362b02126c24d0566266c5548a9b02a20cf4aaa8c9e849b0aac55482b31976572c0068f931c5e1e2c37a84cd049a1a3c9319531143a39d472b84d51571093655485531d6232ea10ec04d18dd07b62ca84c326fd054612683bb02a208cc2a9821d0dfe56f4b73968b2c7e4c448e3896500320b6c15781ed2c8615fc58f811d244a1ce216dd5bd144a1b9c4a68d84843b0eec295825300ce09340a882330aa6378c46e821d0bba4c448e386c30de20b6c00980150b520c5cab68de12bae123427f82a90d9209149228947251e577c461448d833256ea18bca251846507c24682b703d6490210ec2330776094c46e8de3049a154c7b78df912ca087451283d7283e3b44450421d9ede08cc1298de300ce0934b2683170b46352c0808219043a0ad47f584d2862f154c7b78965049a0eec0a882532c9a57046fc82331bc614ac421931300260c5c45084c10f0a1e340f68feb0afe2c7c797424d84663a2a0a8c23307763a2c285806704a614ac2a78de1049a15e4b26953f2cb61dac3ae8f6f0bba471c16d801500321864719857f02a115e61598b8726fe5704099834f0be50936033956d009a4c4c8ec94c30c12168c8a180dd049a378a2a7ce8b0a9e58342bc804d26222be22bcce8b0a9e566cb0b960d0266176c315454f8776142c29585531fe21e2cb1d89652bca4e0493b91c705b615e400a8fbd0a9e30cc6f845db9d16585c1a7960c8a171bfc1dd85db0dce378c2858d848c27171c31545db9a9a548c16d43bbacca0ef4a7183bb0026176c3c2878d08ea0c6c1c094f70405176e7b788151bc5154e2a982b31a91154e2ed855305120a1c15493530bb60fb413a8de129a2195c49c86132a0a210c6cc8013248a15fc36a8b1b27b50b7ea8382de8cef396c6ef8e628ba712745f0433f9756174c19f4671a64a2442320c3b1083d160624288dd0d36160436744dd89ba3a22020c8dd0081) (ReplayFast.packedGroup 6 0x15543b28921286607bc79092d504be4b9a0a3c2b301da511452893b7028e180c03c84931ce2370c6f98deb1c39069e00c82b3034d07ae53e834916c9061648b80990d75046646e81fd0caa18fc328960718b219d40c240b383ea02b60598119015a03043c2923f2a963da43a3968f0e1e56dc6fc800504060adc13c81eb067a1454296825d06b507ae002833d0ab207ac0e282a5062a317c38d425d866223acb568d33200e00346c98cbf1cfa39fc73d8e6d1cea180c2fe8cda840704640608f691bf20014142968f077a1d1c05681a90e460e2c2d596ad001a39f46dd8e570bca39b208cc0c1023203dc7638785239a02cc05688dd15ae3bf47b487470e1e14b420482031ea2318c49282710519080e060968f0e8e1564aa585150036048c3c291cd11ae080c8df806127722d82101c01b0ab215d410141198232071e06096ae823302b408c839106ae14b421693d08233046419e80c10d75046612e8559015a030408c831b1a2a2e2c01f90be823303040568cfb04ba15d42ac81190e361bbc12e8573016615d40608785239a02b49798f51048614b48e0816b2916144c14694ff200e4f4208cc0ad016609742ba855901821e148e691bb038e31342d7871b1ea20464335425d81821d1a059c8dd0166030424f868b020902ce23280b2815b030424680ad0aea0972056c8dd021619b42ea80b30512190c31b80ad234a1fa4b31852c8bab042c33688dd093f426c32186370c0d1236af4853e84bb192405941ed829634ec31541818cae109a05bce8301825802016c02d016e2f9c03083511fde368c12684ae816f0abc50f82a702a6033c0168c09056230d424f860300ee1984339402d80c200b4b0c8211016e060450f807305620a9c61a959b02a61dfc9b587e1176e404c6184181855e02de016961900c22f9c05b82b3017206040f682e1017612320f6d65b2ada0ad491a858d1861060661a929b1062217461495c119024d9c6d18bb7078614546828d84816f00b4b0c8be7253620c43df806104220b8450f80b700e615642ea81ed186a566c4b1818111e236140918cdd013633d491a41ed80c20844016961917ce4a6c41887bf143e01cc2f6402d80c22e2401682af05620a9c50f8c350bc6054c06780731fda584458f402d971201845f3820f06a24a6c41887bf005a287c03985d5016e15640f68b1f0bf230d4acd89630302361409196fb246907b61ec95e2816f01845f3820f06a24a6c41887bf143e01cc2ea88890f0616542fc959a805b01845f38351253620c44448783041e0f645c48977056602dc36495e31f1231cc4578559005a07b205bcbe7016e09749b440b7856625dcae0825d095e145405b425d8ab2097458f460987b225222f6c5f90ba9178e2f191bd143d178e0769611098e31ca2eaca1f18523e3491745b9977a01e403b899e88733914880841529910176122805d0871162e180811e8b0353dc166451b98721284510450f87160d9a265c21b0baa000495744c786b21b2404c850f2d1912063c4821b090112ee44188a70e5512de2ae907e89030a9c9d3412b82564844658447b8db21ab223bc65f0efe35e2169c5b505a609da1f0d47b1b050f6600c8098878b127424d89a486fb1e34a1140198032370216fc3b307b21a62104d1b71bc5006625b8553096e0df416f805304fa3d1422d801928721a74a224019856612dc1f084270032014c1be82df055e24e405f8f4508b656ac29586f7055237841d9820906b60f14265855084130d54193820887c312dc02996432b550df615984b700320aa40fa865500a617bca82884300261e14ad583e1048a13a439a871325e60c9c6b888211e91006600c86f5084d006600c84b711ba1cc439b841d0f9657d200cc019000a237437a837d113d006615980210dea353449c82af260e00641ad425d8176342212dcdb104ba096c6e14443991626e21f5c11328390ed635786fe862b001418a80131c0d0ce625d957a864723e47c5431f965a054a0e7c21b03361fdc00081ce845334fc7159344836b10dcb4b41a3894224ac0f08fec823b078449540b381820c8a00cc429003202be02995aa803310a400c8229015e047494a40afac86109a00cc429084e590c05994d7003202bc3194019803201241da956d067102ce154917b084e10a42d685a50b6a16e40d180b3002601241f591c30c4259e20d1c5ad088502ce21396430c6502b62c580c115ad018e37d9104800300040e1804508ee018cb0891bf0f1a51c43ba814d29860a14b6380ad01825a44376824b016610a4ae58f1e81673a442ee83a90b020faa056c1c3008a018c3c68001050a06f423b91bf2b6e3294ad5406388f6011423b800111ba06f40e180ad0b4616b436d926f267e02cc031876103461c642fb831e834716bc95b85a3038606f446e81c9084e068c35f95cb0fce06d43b694eb195e2dfa031c1f9021e1dd41aa851b00c61f9c0d140b391ba418446e81c3008a02ca056c00111ba070c02280ad20c202ceafc87612cb21c64a3840ad817602b415b8285000211ec1f881c3037a02b4022847711ba072419e848101d249842138c152a8a02ca240c2011d4a25fa059c0e11cca04540598e5888f7070c022830d01825a44376877506b6352c01440b3898e383a056c045038602b43ba814d08f60a244b240ad80020c3414492528003)) (q (ReplayFast.packedGroup 6 0x4b45cd851f2bfa12843bf9387030902de05584a10efe0e0c54f80b7067a0d5c61b8bbf13e2061205bc383153e18ac05b851f2c322e6a05bc4a107062a7cafe8885110e1f4c3de93cb03c236f2053c0a107062a7c04c82110156029c0c284a10f1a02dc4b58979161902de1ab893b15e5029e04c814b07062a7c3f182a702a6028405584a10efe0e0c54f821107b64e1c05390108143026405080b7147202ac3bf809913720e0c54f82a702a619840b78a330a3e33044428881102e071c4fe82c713ea0d24a7d41c7903a1c24a2d835f0dae0ae48df89f482df02ac1c18a9f054e054c4b58a150f1a0d644bc40b7830a02641c18a9f015602841ac8d8b12d62852050c14b1a7607ba04cc383153e1e3405596110132279c3bf82a72d2a59a40a99619004227d4330896b142a02840e380c1239a3da429589fd0e0a4fd451940a1813202ac1c18a9f04360a9c0a9896b142a59a44fa823d0cc258444f3961904221dfc51c802d120e031435c8a350e0e206c51980b713fa4c0416b82690526202c444859514520f4c05040b785760c849ff409987062a7c055816f11ba0a9c04c8153019e5a5419e966909421dfc106807313e24e1c3f08fed177e156405b81cf178a510c5e0416f81560e0c54f816f09420a9cb34815313e22eca0b7c383153e1dfc106816e836716e407c416fabee0612055c0ab02de06ca0c2c2a702a502ae0558a3702de2ca410381db17f20d640ee8c5b0d92061456792f3098e30745e18747093a14a41a48559045d077656780ab146e081424e8c1d14521dec0ed8bf906b21e34170816f165226044c182a72482054c0f48379019e48d4629927502b60f940ee91f117ae234462b420583b62fe40558a3702de2ca41038d3d110e0a9c3de815308062b3a0b7cacf040a2b3c3c682df18b60a0c60e80ab146e01d40b7833d10250b7e14180ab01650a0e567802d015628dc10682df03b62fe41418c5b120e315ca2188870f7a0a9c0a98403819e4f22141c0ab05050b7e05582df091a2fe216fc0ab146e0b7c24e8c1c85bf0a9c0a982df18b602ac514802d018a241c62b8acf0806145493a969506b21b7491a83d3297a47047b08420880702ac51b84b71102493c4428817015628dcb34969517860cf40ac832485bf02ac51b802d093a3074141c575018a026401f846c840b2fe4055843883bb16fc016843718ad076e055848c836f15c424f4177a81a2542055c0ab005905560a593170c5502e604d935c81570abc5678bf9041e055462b80ab18b61e0c05c812b165224144468833204504ae06095e881732fe40558c5b0f0619540aa8c57017e2b3c28a80b924ea1824ab69659038e2e7c6f0955316524c5c1a692b50abe33a2055cbf9159e0d4405540b9959e14a460e40ab97f202ac0768acf02aa315c3be820f070e20c43ed88271056229c0958b2902ae2e7c414924f1066145438380b906f2260c93a855d29ca14a467592110d6630740ed8c450cce05dc3ab412b8e0e1df4107818f0aca08a46898289025606da055c15518ae1c1c5fc877d0e462b3c10780ed08ca0e1c418882b104e229c055815716521aac2b28229051204ac8f3415791ba37da055cbf90efa1194567820f070e20a440e88310fb6055462b8b9f12362ca4055812319de2f5ca1b94e481572b3c10783871052493c416881101724f6415e853502b2314c4ba8bc3188a4c6411d825101564d1a0aacbf908b624340aa815720ad06d6002828c82ab05545cf856f0c9d05560ab890d16522fe456787830b1a48ec629815500f230720bbd399263217ac2854157959e49d42948c1d02ab0abc5fc81dd087a10fc0da8c45159e006446e80bf2ada0d44102815702ee11b416f87830a2a0552102c5710ade14f482b85152cb1077605c81b5188a035c333828f159e00641578bf9017e37842348351128215c482b851503662df448e823d178506ce5cf8acf0a322ca20bbc01911ba127c0ab8c45055e2fe40d988dd02ae127c62282af02ee2fe459492f109ee220462d9057103a124a0bbcbf9159e2ca410280b901ae199c00c85150f061b740d9817703ba100c47d417797f205dc0ba83871c7220a41aa924f27ba2f0a0eecbf91bb205e431580051e0a094448e41b38f062ca456780b9173e052c98b8f63069a37647ad8f7529e20a0c41492a92b09055e00c821929ce02f48908d41016207e406d846d05be53ac7b083b1083a39aa0aacbf9159e084405c80ed13062ca42b58c5b09ee2e7c98b853324760d341c381dd02aa055c41481b3249e00c4688939889ef2374457449f87a610dc9f54493867a499c902934f0572511c5eb448d959e10e651b807306a2084c1c18439253620c43df848d092658241a88a370872084c039929b10621efc246838302b6314caff82b689270adcaff9274891b28dc6228a29245d11965fc845b86a22b3a228c74b0ea61a1a21ccca118390ef617f88d6873b039421c428984522094298938284bb04bc0f74203864e3f220fec38b043d008631683d90041051e000814a8043051c010839d0c9a014c22884f71829051e010853f1ada0ac423282ab0d1a0a1c31d810b0bde237410f95ab01ce0174b8f93090c2a150c126944480430acc0108147034f014c37241478032069c159802108b63dec6f0944f0caa11442f7827d1bc2014c159964b028e) (q (ReplayFast.packedGroup 6 0x5d4887407f80321682028c0fd209601447d983e12236174472680ed1ab652ccad582512c8a0a64875919900b203fc0f7810301f64bd47c3807f01021fcc0b681710fca1ed44048003052204bc0a9410385c2556c13a94d481ff02247d940fd80a23ecc1f0911b1c9a00c488080ed010618346178e0d01f652ccad5835d051e0b847c989fb21d641c41cb8059044d014601b8e4d006203b4029909100a2520413c9643209643ac8cc8ba700b2386a028c0371c9a014c848817303de17840bc910f2c9610748758059072e013c01880ed066e09e40a4904b0206344201bce4d00a2437c8808407006e008400c867b212100de86f80372202101c028911b250221043db83cb1f66094480b94b30a264dbc21f904b24fa3b7c37480fd01fe0c9c196955b0ea201140de8702887f591421182af087d0f2e86f91c52202021e2038037250221043db84e080a3437c8808051202e3934ac9803704a23ecc143911b250221043db85ba80a33934880805121ea0f2c22c90df080e21b488d827d2096183c043884f08c5116623784712c4e43aa028c05107970f2c7264051a1be440422c8edf00a2446c13e904b1c9a175c231c2871f6501460288e4c88b31164726805122350f2e86f80372202101c00c842322364a0442087b7017e440476f927d2c8a412a028d0df0b9e44045e888410f6e0f2c0289645222a412c22b927d1dbd0f2eac990df1c9a00dc94088410f6e20dc3c880ed21d601644be85bf08c611bc1e5851f09e614b488745bf9c9a4404ad585bb850a3b7c270d27d095309e482544639c9a437c8809593006e4a0442087b70c4a02fc76f846724fa412c13c82991f6652ccad182af0a265352028d6270c4a156423680fd01fe02f423195932202437c7268037086e161c8878cb3276e1d1c270828509523ecc028827b20950f8601094b280a3014446040899c9a56aca59911b220216ec026808907c23e4cb22911d051e412c9c2830d26221e047068f61260e114c76f45bb9c9a00d488d91012b26437c94088410f6e144c0a581a90002360c76f451385c24dba1f0ce4d006a56aca59911b220202247c9964524be0a3c82590711c1a0bac76f83e11d7616ec3f58da521e902260268e4d006a56aca59910121d6022428988430b463a946a588ef11da092c1aa814a8a27446c22e844f1dbe3dfc87a4089a966008488d9199074a0a0c02694450112443c21393850e8e137488e4089a88a39348758059006a52cc010911b067a56ac02681230a2a1bd40448747223a41c439282eb07c258d4aa181491f06442408784d10a262cac6788ad118aa22d445e815b1d6a1fd40c592f50fa10f8601a8021223606a40008edf07c23aea2c6d4b300020084ad5804d074a23746a591a5053e168c2fb85f10782131c4b28283056e03b42c685bf04be00d488d90f51dbe333c87545bf9ca2393c7108db71c860baca42458d9f663ed47558fa7035e3ea22bac57512a5160e27b8ea88ae708549e6922e8aab13dc931452389ee259228ec5230a3a1db22a1c10b05b9119623296e48a7b000442a42dd8dca0a1416e45338b7a166c64942dd8a8614cc155867d1db214f494a90d71c5e09e401e8f93197616f430682dc8a8714cc27b8eee8a7b14cc29ac4f72e5114ce27b910300a6435c76c803d0cfa09e4823860d2b2616f2036c4f700d914c627b828c89b7061c26d4519942635ac4e544ff99520a0a1e2c3c51e6913de0108dc089db185c49144c78dda1bcc2ee85630d365a74b4885c0896721c4141448da83e01720e3c025002a071a232c4ed09aa3d5a117cf0b03dd07ce11781f31f7d009e372848d2bda009c143827901da435c22d959308c9009e1428fab017e3914246828304be0e9415482af0966590c6558026896708c4aca448d891a0a14259448d891a12ce0d382a929f24f42258c5dd029618e40c383af04ed123614182790919124e02592a502262a22246c01908b60fb40768465a08e152476c445b8b9e17248ba443f80c2564c5ec843f2b262f6403093e52aed10fe9f2824d258d10f624d8bba838307040f742058a4a081221cd13d16d510d62928aa686f315fc1bc440b8a4a40321feced31b222b321f2d29317f50f6e292802c875b1b741d64379963e4f6a013c2b300c22d1c5ec8c0d0cc2009a1afc3fd08163f921a9d22302950c8622e81c90afd064630585e7072e17144478059072e476c3c784b1032210d218cc35b2ada0cea0d3c1a705ad0b7618c903a85a70b4cb6c82dc85070a0c16b4319a0b6098470b42dfa51e13fa16bce452202098484442bba00a567470182571cf50a0e0d390d684eb0c9c1c5838d1f9109be996885b2505096e1a88e5e845f0c6477c84e51f8d081e17088d4840b159c35b93891c61077612d866483b704cc25941cf84de3f420e3c271191106ce030834f06922d820b0c1e903f20584787418581a2125c34240b791ba3472053c35304e90286062802c8133029c1ac80a107062a7c3c680ab013202dc0c2416fac26325205bc6dd0422160c06784a12bfa221c3de89790365026605380a107062a7c04c821111ba02ac1538153016e12843bf95832e8902de1ac84a10efe4e1c69e95fd1a364972053c0a107062a7c04c80ab014e02dc5748b252b06056cafe88850fa601cc7ee40b781320e0c54f82110142029c055814b016e) (ReplayFast.packedGroup 6 0xefc21386f518a2090a0b8c56308d105b6ad594b30552168c65b416598764e44aa3883c82c3358418d40fb8b5e0aa40b081651bc2526c2d385b50b5e0aa4ab681d101da0b8446e8021051a52dc13b8cdf00fa47a47af8edd1f6203ec88b41658b5e0aa42da8de129360594010828d04ee55b4a5b85a703a223748f486c32a22090ca2c8e9682cb16bc15481618596091c6f14139804e0604085411f804e1d6c1ef83491759041e01382b3092a301207fc36f06d20c146fc40fd8a8249cc05a40a383221eb2044ccbb010f1b7c1e694b52c8605841c9407f80ca17dc2a0407b984a2cd201ac03509ee3ed201ac07b1f5e379404480351f5a021c00580a3076e3eac3408035010e01ec6f2845d089e3aac35a8fa904b221847c089f31f4d00d6043807b1f5e379401a807f03de0134a71964b022a3a442d38a830016142420a80fd19a623ea07ecfb70c4a03fc7d8408988223eaa03fc07b1f5e021c03f8fb709ca37940ba8fab08222ab203fc07b1f5e37940ba88dd0bba1a7c3cc807f1f620ab47d586b50822266415991c32b8d01fe2ee8799024601ec7d78de50ab201fa01ac087020e07bc07e8049270a3e9c005807b1f5e379408381ef02ea00d47d883ff010e18947db87470111041e7d3800b006a3ec403d8faf1bca0ffc04386251d223edc07fc74709b903f67558fa7001600d47d8807b1f5e37941ff80870246137c0d881d3161902263928ab4806b01ec7d78de507fe0ab47d4803508ba3aac7d586b50ec500d6043807b1f5e538cb3281ef006a3eda043c07b084e52cc00580891d5637947d582591f02028c01885c50c4a0e547d4844f2e3e590c04340898c4a0224051c07b1f5e3eac2c38fb0811301ec213948f08ba02240e48909064102267db800b00f63ebc6f281ef0dfe0964a558f8124be3e4203dcde500f63aac0338fab08be11742298fb51f62028c20e80890015028e005807b1d56019c22e8fb1014607bc3bb8fb709d6117c7da87251eb23eac6f28413183d028e03d8eab00ce11747d8845f1f6a114c7d580491bca002c2098089058a10743c08fad1f6e3d642688e8881131a042e28fa91f4e35a40b28c6880f7026c03d80891f6901ee051800b0136379431282591f0203f47d4844f00f60a3207ec00b1f56379412c8f810d02104c04d86b510c23e9c20e962708de128a051c2530aa6026c6f286b51f56002c7d384011f6a09643408f8110c252cc7d4828d053218d4ad9832700b9022613e853080ff4b9c0e981ef1f62137c0ba8a4e80f70a6475594b71f561ad403d96451f4d01ee2098681296601eca7f846f10c501ee7d8944d2cce162c051811f1f6e081c0f74069807a0e94005825f081a3e9c2f3831680b300f41d2800b2b2614ca01ac4e50059002e03480572b560164312800b00ae3ecc7268035220200dca59807f03de01ec76f80f301124454146803705320adc13a955b10fa3362044c5d10c4a236414687b505321fcc15b920304ea556a043c28d05320adc13a95b280f701fc0f780571f6652cc02c85d10016393401a910104f6412c04392030fd647548ed807b1c9a52c487a845301f9021e0f780571f660b84aad82f5064e31b488e82d929e501fe312807e80f700dc237807b21ea22e4238828f1f2643aa03dc4531449016602b8fb30ba2393488090df2b2622fc42094b32b561fd4695851300b2412c2eb807b1dbd01fe02b80fe80f701ec193835b054e09d203dc057028e556a02cc0572b26437c8808e4d1f6656ac28985d1117e21043fa8d2b0f6e52cc005803704f60a6476f82b701e6000c13a81a90296556a005c0571f66393401a91010cfa13dc88d85d100b2437cac988bf106e210441d83e92b561e443db87f5240234ac2de86312416166c825827b2c8a3b7c87580f30016000c995947680b3015c7d984f722361744af28e4d006a440402c807b055613dc88d867d006e09ec76f80f3196243d47ca887d1b3a599c88a951d034101ee02c84f7223619f402b8fb31c9a00d48258c750112556a02cc2ab00ae13dcaf294a3212256ac3c587d480af021c08184f700ae5ca494a40579c9a44041428edf01e600dc083807f03de015c88e8059221e0e744d289992ab2109c1e99127133d01660818e4d220203cc018804f238e1e04875919900b201ec3d187a703f61ec487a88d9089e445202bc07f03de041c04381031c9a44041428edf01e600c401b84f722364244179805711aa442488a82ad21ea582c237955880ff021c0819101050a01fc93683b5223901fe2f0807e820f0a1488081031c9a1784043909102f205cc88781ef00ff08ccb25841d21d649b488e807f0952393476f80f3006213dc88d927d27561eb439281fb222a113c87a410382060a1c88d4103a1be12a42e791011c9a2f4442087b724fa4712043d1c50042446c8808e4d00a6021c86f405780fe015c726407f8b9a01a627b911a80af01fc86f8033020e0e6c8ff88370206015c8e2813900d259dc2544139a122008488d800509b200dc09c9227095104e60d48d3a80af041c86f8103212247fc41b88410f561f3401984d907361abc61e81390be60c5480b822300ae1e3c0b6959300f505b604e91c4820705cc329407f80a63a64848405182ea07ba01bc03700a2471201bc03700a23b7c03f80ff03de02fc0288edf006e393407ec06700c2))))) (q (q (q (ReplayFast.packedGroup 6 0xfac011411f810e5bac1548de100321304083956908d200442bd8df90aad041eb7594b729fe44dc227842281bf021c11682a90032037c16d83d709d2341c00f82d3076249ca07dc279055201240a88598806f00dc08f81710176041c07d8037020e05c4024815108420a14b2194ac82e3047c01b810700923acc07d8151085103ee28a8027056655cc07d952c806f02fc01b806984f201a201bc049020e00da09dc019051900de05f8019004e00dc8499037000e3b14262813a823f041c09a8049023e0b6c06f8019055201740d580bf02e106ae58f857f028f38e480482592199041e09a8049020e06ac08fc903028e021c08f41ab820e037c00c9225017e25d40b8d2730762237419c86c30dfe3dbc20e964c823f575cb2686cb1edd041e0138feb017e55b4154833702e2047c4a391430572041a0b8c171128e450c15c81aa82e30d441a28171004d06ae1a88337004e07440d7823b092a06ac1ef4107804e1d6c0838aff17e6208c5e64107804e0acc24a8107160a208c5e741d186a206bc01382b3266220a49278495263229aa0d7ca4d1592207c54a4171950e0f7a0a3c2a9059504d60248019026a3fe400c82b3028e14aca7b80bf2ada378453780870cc60b2436f94b509825b2c2db84230d821b1c94a95d7051a0a8ca7f8170828f1e14b438a6e826b02a4a9d8049056606bc0a3819f02aa55fc414924f0f0a07444bc813483a302a400c80bf029618ac159815505520c7c3308515095e156499492951bc608ec0e0c521052504d60a5862b056605540138495211a23740e08c4114ee293409a8ac28383037c37f86c10d8e0ce20d7c0a9059a051e02480191ff103eeb91802c8093009c02480bf01f604fe126805481f7009c159959f2b0d01261598179004e0124054965b2a1612445ed94212b4d012607d804900d20b0a07dc04900d235ba072c02705665934627404991ba3784ab68049115235bca18808703a208dcaeb80fa80930a1c159804902f1020e02b800700b3096480c4049a342009a021c6f502a100ee84992271d89001e0058059000e3794722803b1c9e171402480531c5a0a1413c8db71c2604ec44d889d23aa1e54687828f008652047c991990c09012601d8e4f001638fc72280070092379202cc0071bca39140058681050e393a024c2851b6e00f425f860d04f2384a021c00b0bd237f42f38e410b3617147c9828504f20a3c3178db71c12384a01dc007050e3792003c00704f60164024800b1c8a001c021827d1c9e1a041188db7007605d48cc96452b550166024800b1c8a001c021827d1c9e1a0411882ab04f636dc02c95ab038259147209199035e390c2278e4b0106161c72440838b96088c11392f480b3002c01d82312b5609f4727964526f6390419381af2b66390a024c2312965010e11880491c8a38fc0058681000e09ec02c8db6800f002c7228e13000e38fcac980430106393c340813e810708c41f040078462001c024c3e11c9d001e709800b0b9608c472286810c1a18bc103889b114a47543fa800729661bd42ee800b1c8a39240248e41084e020c2078db706f6390a024c00b0b963e4c92f81fb051e38846db8869028e480c17481ee800f002c2e58e130462391434082070c1a18bc44d889d0f2a394407285e71c822034a5981fb236e497c6db831d1c4201240038c7481cb002c72286810c0a0a2c1f680e5233216c47234207846256aa041c083072e179c10340498092394417082eb05ea388429e81ee838356ac2f3971f1c8100ee1f6803b0b9608c40e0825f0d0252ccad581fb084e39042f382232406089e63e87ec8447088c37a8e5084470b8417a82eb03de0fac71042078d02097c01d85cb0c1a04ec63a850b11360b848ea826b04da0a3c1ae82bf13f638820fdcf932c8a0a3c70980830c1a232c09d41c189ee097c727414783820c340a341c1850a52ca0dec4f72bc9041627b81048363083454c41a1829607020bcc17902ea02ac5598525211a36040d081b102aa06f44798c26837b05e455981a103622c44a8680aa836305d4b4a41a182f205d40558ab30a4a42345f0840b2e46159c5888c270f0a03049564179956605e455981750f1a0684613834f17061b2448541a1956602ac0d08b11025e15a41088e31110649249758bd303622e0c1638349176906c61a78ab2834305d4b4a8ab302f30d445f0417582f2309c559817500420cf405583590d9206f20bccab302ea0cf405585250ace0d64806417582f22acc37a81b102ea2c445c18021067a02ac1578ab3015a309cb348bb502b2533a0bccab302f206840d8cbe103f606c461341fb80420cf405581bd8e8e156420541b1a84202aa0d0c17901562e0c5598175162200841578a190342530cadb83f10f1a228421995ab00e61b6436e95ed256e19120d0c0ab03b602b46134179956605e45f082af02ea2c440558b83026600840f794c3015a5a44b34824b24da56aa0bcc20f0d5e02ac5c18133067a002c1c2882d10220bec292878304be4f620bac0ab170604d40d4808a82e710dc757898482db11b420e941e81f7009c1599433122e1324979894717b60ae42489199103e1f1a034c2e1296656ac07d80212c8632ec013800b297e56341fe868104be01a47d240fba9660aa4ad5964300420a3407d816d2ada37840e88355048a574c009801f2c6a) (ReplayFast.packedGroup 6 0x8b600888e6844f00444f3422380222772110c01113dd086600889de841f00444ed4207802227a2101c011132107ee00889f883ef00444ca41d191ba17020e6c01113a906ee00889a8836b00444e241af8022270a0d5c01113b1063600889cc831700444e441758022273a0b9c011145d05c6008899c82bf004450241578022269a09fc011140104ee0088a1a827300444cc41358022272a095c011142d04a600889b882430044503411f802228ea083c0111419040600889e481fb00444f640fb8022274a078c011131d03b600889e281cb00444d540df8022268206ec0111325036e00889b081b300444df40bf8022263205ec011135902ee00889b2816300444fb40af80222902045c01113ad02260088996810700445044069802226ea033c011138101960088a0280af0044507402f8022289a013c01113d5008e00889a28033282c008c0e5004600444ba80bd043202c400c8021004e248c233861d00ad009e0118011004e0ecc00c802f043202c405e94e701b614acab6806512e61bdc06e8067040656e4597806906ae014c2c64069aada00440e689430241019e01183b30022019401394e700525002032c019004e1ba2017c023076600640088027017a3784a6e901f089e51c498386e900531b7c014402782ae0042011c02700220864017956d1bc2040435288dd01b2019402b8023002253ac7b093132cb2168ca8d406580220864017810101b2037446e956d1bc21a9401380190dde0194a75806700a6231c24994f9055e0c62033c0110432040403393130b46057a033c0190dee1bbc00882190202036406e956d1bc21a9401094f925ee20f403294eb055e0c641468365077901960118010805f02ec008402785b60046008828505525cf400880bf027203c40c0964d00ce51541f84011803201a400c802f0042009c04480110106014c07884290bee019407e4083804e590c0058007020e03c2013c0270106125404540838032008401380ed000e002c02c86811eaa02bc80140578852572c008402f8f0a03ec15782a90032008401380df06b6047c01783272a963da43b3871105a20a3402b808b0d02020a08fc019055e037c1ad86df2ada0cecb21801901e20436029810b800e002c083c25f006903ee6f0801900420432078ccbb08460042072c08900230064159801102e9022e15993170115022601380070826002a008c019055e0cf401382b30022571c5ed820f2afe20c44448495004e042c15988650112124409582af17b6571c0728c131a163042072cb0b00320cf42b7863d1822052c555972281130acc01395c71c62569a008c0892cb60064157833d0efe03940088afb153210e45ee8569295d00460448de12cb6006419e929b1062222400882b5149203c45898d31161d03c6b2d8a4928422c32052c42b172d004600c833d0112039415480fb25f6004428a8019055e0d6c8bc876c8023006419e929b10621f6c15780892cb654ec07280fb0ad6041c09492fb0a2a1c8c154846f00420ae40528aa9023e10dc07880112ad1047e3918019067a4a6c41888270fb60abc0768ab126c208a41e38971051103c61f88984814b15ac00c833d253620c43ed882d10221f4c3bf80ed0376503c8c4812d03be062c01882f7014a088412887ad01e2249c632410780320cf4539950d16fd03ee00c833d253620c43ed8de1004203ec08f8107170a04345b3411f8032008455a8a91021b4ad40178f26820f1f7c4c38c1f183634c401640fbacb637840838b8501f62ad2083c18d00320cf494d8829103a20c441382af06b60c74b2d8de1020e2dec5398d3125de2e047c7855f0e1a14e4916851f0219041e00c833d253620c43ed965b1bc220d455680fb80320cf494d88310fb620d40c682af004e503c2ac824d0b0e05cc77640e58112037e00c8069804201a40da408980320abc19e8027017e04fa043c04506a501260058261000d00de7d1825f21a500661578019006e0124b2183ed2bda378a024c049055e0a0400c4049806e012405f82a92ada0abc00c83ed01be0e4c04380891ede5d049c24089804e0acc072964d2b8d00de1578019006e022406fc02709360f7a01bc2af006e0062024c2af00320fb415980272b0e01841dd808900920d1c21e4049855e00641f683bb006f3f3c0134019803202ec05f80370b0100660248135006e55b46f082a901f6041c06f8019051a4a54a7c85c6820f009c5378feb0cc60b2491a86df010e0b6c07384e92c9a00743ae87652d06186207dc0df055255b401b804901f60b24a7c8019061503ee06f803700920064185810700920064ab480fb006e047c10c8023121a0cc4af893be823f012400c846d0ab200dc2148515095e067a07dc0df006e04d407d8048820f037c09d804881f70b6c00c830b24e5037e1548037026a0124159826904f203ec06f810705b654ec0a5819f02aa18acabf831f10521984927931d0525041e13c81072c8a378a083c049026a00dc07d80df04f20aa46f0956d00325b7c083811f2b4611a42ac8171043220e46f14171804e0acc0a5819f045612bc0fb9656823f55b401382b30982047c0cf8ac5095e15644a2869c823f0864011833107d613b2083c2a91bc255b400c9143023e041c10c86a500460cc4ab4804d0ee5037e154956d003229bc33182c9010e037c083811f2ad2)) (q (ReplayFast.packedGroup 6 0x2c1201fc0ad0f0a4492015c3f90155003e056800f005604dc08c8ff88057003c056802101ee00acacb85150f0a001401f8c4d0e8e1564aa5835506b20cf44c5842307aa2b9c257837a805700840568f69005656da006c00d000d00ae05680212a96262c00780ad0042016c2968785000a00fc62680b303fa3da43878fc3074201f4015828927a101f63d4829f018631bc335405b816602b40108747001e3f0caa587851ee200141aa898b074205ac5c7805b05160b54195405b8f524f4201fc00f015a00fc1cd80b32bda058201fc00f015a00847b487471f861c3c388803f2b6e0014010808d03fa0a348da821d0cd5003e02d803f020a02b41ec80f715ae016c3a3808d083a3da46fc8053001e30841c5878512120ec426987a91885016e08283d9015a37a40078c21056202647b48df907160adc49f80f715ae14543a385590e2a1e147b88723045e052c0fa94c3030e06fc3d995e92d5a0a9c030805b01d611bc03983711cc234bc7378e54801f041405683d91ed206f4056810507b23da46fc80f715ae0d6c15b893f0e8e552c391819f2bd200fc0e38213084609e414285a31bd206a413e833d0a2a15641f69261032e0ef417c8c6d08aa01f40f28c5f1a4e12e400741e5a4aa0c7420941c7833e00fc05695e904fa04141ec8f691bf203dc56b835b056e24fc19e85150e8e156438787152a961e1471d82eb2e62090416d90d7038e1da413c93d0838f1d9c46b801708ca08e42049254833f09f4056810507b23da46fc80f715ae0d6c3878909033e10741d882ea833f02b408283d91ed237e40fe827d056e1c3c38a954b0f0a108c0cf83670ece079493080172bde56aa0cfc10507b202b407b89091ed237e40a5827d06b6552c0cf81c706760e740fc83bd0829067e08280ad07b23da46fc80f715ae108c484814b056e24fc19e85150e8e15643918ca31c16084c22b819f045e49520cfcc5f001e067c003400f9a4e135c6d4800f074e3b0a0cfc0f3088904160828785015a13dc7b480b31bf207f40a587110e2a552c0cf83a52bda1164200828d236a02420cfd593034104160568104825b1ea4ad540c188da0182056c6c10d8e04b405686c90182052c0f796d5033e0a0c27190fd0dea0b5a0cfc14b03de1284165419988860062094c77f2741023e30d808e815b06642ac80ad0f0a04a4364828110f61d240608baf033e07b46a9898b0155066605684f71ecd04a627b80ad0f0a0b9414086c10d8e066417e80ab02a60ab406081292a760b4c1db877f270e44ea1c3c14b088904a614086c10d8e0bf405580c10252354c58042e58ab21d1215cc6c10d8e04b617e898a815b0a0436480ad16e203045748713173a089c3b2855f1aa602ac23182b8815b04b440e882905021b2406081bd2a7602b499a80aa825b04b4140c2b1013104b606087150d9202b43c1953b029607bc3828713025a321c17283871062222416586c705021cc43998765131602ac1f884a104822e8a056c14b015904b654b812d15ed0fc61c1953b0efe002c1f885950d02445a1f8c77f07e21284254844b1782157c57944a995ee50b45ea444b88964ffc59342b98d920ae45bf96fd2aed128e01a96cc892713dca3344919aca1082102c13304090afe27b82be8427008477941b1842606c2246c2dd04f90bbe2d282ee83eb07d4763400983d20022239c02121c111c627b935488c70f644b2446189ee4a220cec4f70d1d0096012819c87c313dca9940e38b6a0f82017c0e3005d117e19e866288bb176403242ef8b6a0bba22cd1bb0eee1d1a226d0d7099a3d7426a8ec88873126c21c4445859607ba221c4a701050d461a8862a8687139c1a14241848209f221fd73b051110f6250895f2bf910e624e80d888673bfc09f4431a36e1232210c0351f4910561d987288827119486b42cd8cd20b32208c5d3020d103e55a807302750256233809508991036150827c881725bc44540ad989207ba008c01101590f1600883c4880f004428c4401802212ca1f9c01107e50ffe46e84c687fb004426d42d580220b5202fc01100bd059e00881668133004404c43f78022146a0fec01103f907b600881ec8233004408c40b3802202ca1f8c01108850fa646e843085df237417743e191ba11ca1cfc011073d0f7e0088444808f004402343d780221cb21e6c0110b710f2e46e94ea877f00443d043bd80223c021ddc0111d950ede0088e3c876b004423043a180223d421cec8dd15c509ce0088272873700446c5439791ba188a1c2c0111995085e008821686ff00444d7437b80221cba1b2c0110f850d7600891d086a72374591434791ba152a1a2c8dd2c5d0ce600889fe866f00445764331802221c2190c0110a7d0c76008960c80b7004402d431991ba240218bc0112ab10c560089126861723743b741898022062217bc011101d0bd600896d685e70044b97400d80220032175c8dd06fd0ba60088a3085b7004451242d98022473a0bfc01102fd0b4e0088a2885a32374a3942cd91ba4be2165c0111a750b2600886b8858b00441fb42bf91ba16a215cc01107410ade46e8e828567237473242af91ba504a156c8dd18450aa60088c9c85470044663428b80223382144c01118290a0646e8dac81d70044075427d80220ada10fc011043d09b6008899e84d700444d2424d8022271a121c01111d1) (q (ReplayFast.packedGroup 6 0x541f941eb802a07aa16dc01507ed02ae00a80aa82ab00540aa42d9802a104216ac015262d00be00a802e818f005406342d3802a15f2168c01507790b3600a8ea6857f00541d04273802a09ca15cc01506fd0ade00a837a8563005419c42af802a0cda156c01506610aae00a8438854b0054190428b802a0c72144c015062d062600a818884fb0054b81426b802a0ba2133c01505b5092e00a82d882ff00540bf4249802a0b4a120c015126908e600a9274845f00545e3421f802a0a2210ec01525ad086600a826a83ff00545b241f5802a2d0a0f8c01514d507b600a8bf083cb00545634173802a05ca08fc015023d041e00a810681fb005407e40d9802a03620e3c015160906f600a8a7c833f00545d8419d802a2f3a0c0c01515a505ae00a8a8a82a30054529413d802a3002058c015016102be00a80ae811700540454127802a2eea08cc0151749045600a8af4821b005456a4103802a2f22071c015154902d600a8bfc812b00545a84093802a2b62046c015180901b600a8c5c808f00545e54041802a09f2012c04105de507c6668024803b010408a83e8802b003c158801509ee049c023806d08da119c00e85f908c615ec10f854503fe108a036c01d008e0054046857b089e087c04a85f52c72014c02384630cd21e2c03681bd024e0f7c4688093116e56aa04ac015008e118c1d983b1057e1b0c2ef8239012a0462046c015008e0ec41d985f9024e13dc23480b508c60afc36185df0472023205ac015024e011c27b8469076217d415f8053016a512cb5d40b5802a011c2fa812700a613dc23485f9011900760718015008e06f405a801d07620ecc3c5806d0a6a51bc11c8de281c702d400a8047003a0ec403684630bea0afc2ef86e2812b011c0de86f5012a109a05ac10d003902560c0835b0bbe09242d9401d802a13dc093804708da15c423385f90f16118c249801d25ed023609384f70556568c14640478562148c02382d10eca19bc0e380052b5501667c588df0645011e337865902d60b741df80470696016494a81032b26001c12c813c80b31d943c58059011a0db4337876529661f54ad5408d802a049c27b828d1f2a042c233405983e205ac334801509ee049c0f3810b012900563c585550a860054046835506b21e2c05a8515037a109c0ce87cb05990056158806d001a067c046835b0dbe1e2c00a84f9016a1454b5380ad02a201646a69363015a15dcb488c33077217740e886a11086004c0714015816a1454046835b0f165a9c0a8812709ee0a3430f8277002a00348e3819f816a14542144151811a014c05a85150852003205ac2b1016a0ad4030808d067a01640328007095e156403981bd269a0d740568266816b023405a80050f1606a40de84710d8a071c1bc40b5835202d2046c00d02a2023421485f922a501660b58058832f01e404441818f16587202cc1270c6a14c40c0800500b20aac0cb8449002a00747f941978b5a16941714059856206040028059002a11241ad878b088e1874b53405983020014029863509ee19f464b82390b461694224801d05620d6c3c596a70a82001c0058cbb00b209647fa859f201d06061198e2f2e3e108c2a140cd819a03e2053c899014d05be20582a4824f049c0b78181001905beb8f8196824f065c09381bd02de0314155971f0846067c0e3c78b06aa51ba0cfccbb0341065e14295aa82df0434093416b8cda148a0b0d5ab021636220a7c4910293001c12f800a827b101c6568b48824f160c3c5806d037a0fec13d81271c5e372c7c9946f0a5a558ca1c8e72824f0a143c5819d1ede177c2ee8119827a378a088c28924da044418686f50232109cb3d81272b9d04460a4926d1bc60b6c27b8111030e053ca884149a4da049c5af4111a4da378c14482db09ee04440a58639029250740848922829318e4a618113021e058421185dd066602b4b48824a822349b46f1828905b60c1c0a4801f022a043c08881610846058c12582450be20a641b483df015a0b7ca4784530aa1058e18384c882c30cd48db4149a4da378c14482db02c20524a4c804d07be0a64a7c4161a4da13dc0a7d611026f09f414c80c50519049e1698525062d04667b08428820b0b840a740f786160aba027c5e1009e3b1407b83c1210d03de2e2800700620e5484440eb8a9e108a061c073000d02663dd87b9102e493c192408d82a238ba032c09908ba01840328215011a030c5f2922f0f7a221c1ed8065011a085495d8cf70b222fac5f685590572099c38988048187019403085f917d6023422e821501864aec21e8885110e078406680cb0fa61ef40be80f500720194046894b129e00b4093892b0f2d030e1ed8060813311740308065042a2f6424e8529001e2fb43bd81630fae221c5f287bd01f2033c59f82dd17b205bc5f5408da53217e419c407d96e229c410c807d16ee023424c80d10efe21fc44387bd2795023603e8b77043212845b7848d06ca023403e8b770cf229c45b6894d267a507c5b98b750786056c28f92bb110a21cc27e84a716e102365b5807d16ee180c10c8b6b14e201f45bb800f16f21de4046884d115a514c599821900ea507c1e18b710a4e1062046c21916d601f45bb800f16f21de444391ee80fb01f45b582dd0432125c2508b6f0bf22dda03ec2f505b9016e06d849d092e128457d8aff0bf2) (ReplayFast.packedGroup 6 0x49410b8243045a041c02b8cd503f60dd43848065267a000c15b815f0f5a165c32f89150f22476c4409589112618a43138f2510b217ec44786d308f104960d480310a5e090403980e3024a04a605c8a9c824b085432f8d79122a1cec7924119848204943eb8041023202e40f6411982320494020812904821f5c10a95fd087a22140f087d300ca15c499e8a9d063a05f2094c2410fae02e457f41258232015c06d804100ca15c499e82b70242159c73c411980ca046402b8cc1110e22b4083820b00824cf415b815f0cbe245489f81118242041c2fd80570c520a3c121811119aa07ea088c36118320444323411982320adc17582b0823309043eb820b0b2e221c03287bd01f2033c08c8bf3267a2d1208cc48d048201943eb933d03da15ac5f781a315390446358920882030334ad540fd8a2e2462078c2e509360b62076c077032d03963e48de281bf4d1421582fc81bb0f4c18540cd8f52010205fc38d0a1d02e699e8064815b0a946c940a78626468c013409d98420c148df4091862208ac013408980ba0e341c58091014e009a03ec0ad0afd017623a831b004d008e03080cd011201f4011805d017e027427b87230452344c2bd80b881af0b7c91940cd80fa008c136800f02ae1c1c10c877900ba02fc0c782f7279e1f7406f8027054e08640788661019a017405f878d057e25e409c86030a19033603e802300ba02fc2b2809c80fb01741c3821900fa033427b835900924682066c07d001e055c02e80bf0432022414482df0ad64b1c030843704da0abc18a407d8432003c0ab877900fa03c4330805d017e0bdc69e8881110e493c45680c703ee069438f836f04d248f41498259000d031e69e8883114e4924440881d0ad61c243ec944725d64a84348802680fb027403e8289267a018203ec05d017e23fc153808880bb003c0ab805d00fa09b202ec05d120e018202ec05d013b003c0ab405d8046027402e8707018e009c13680cd042e12eca2140cd8046027402e8707019a08643bf878d054e5a54b3480f1067a0374330823d1036037c36e852b0df20eb41e183d302e24f7406b814108fd017610c80610e46033427b80c7004e0a24340826d0d6e0394153969501da59a407880dd047a03f402e903281fb5a4412386ed0dea40ac18a82af07a656c2072c0c7004e1adc2ae8089042e0e2204ec023013a09b4144855d0e0e033410c877f018e009c35b961b119e209c05280df062a129c36681d72629027601180c7004e027435b826c813b157438380cd04321dfc3938c4b119e23340eb8889104e22b42c793150a2a129407280df2cba0272072c51704d9033606680b302ad033606688b111120b7c10c877f0546163c2b3826c819b033409c8219054e256407840cd85be02241519576818f018406381572bd204442ba40c784da584403e409da87605c203ec2190112159c9199331258e0a2416f883100c20c540db8827014a008a01fd57510f1009e01f8227004e010401f8280804f0a9c03e80c7013a00fc013800f19c629e4039857304462e4a04ec0c7054e039201cc6270c524a0c44188a72492220443a8859078e06e43838825268a00e4092809d25421af434988b523b6219c447878f286a12d41e48b94807f033403e803f018e009c91940e59aa601f2066c0e5019a03f41538ada81fb0a9c01f80e5018e06bc52b92830a4a221c3de80c70efe009c03993cb03c25a5419e937681db031410d93e312a6305c025804d054e176c146403f81da156c2b380cd09ee03f45778aeb056a1c4c01f40fd818e13dc00783810442162406281e3085610dc23b8b9881cb033407285590ab60bd407e84610e262e342408aea81fb0bd40728567019a0e0457789070b1103b62928567001e29fa072c28f0082031c066877f004e03f40729695040659a419e887f0a4a083c95f8885110203b411e93b902ce205c92780c5287a4c64091820707de040207ec0c70efe009c10a93a0819b06a41c38569019a031c105802702510336066800f054e01f410580c7004e15a4aa8888d1066354c03e8d3f044103360d780cd00e6295a066c0c70ad206bc0d18a5680d701ac06640c7855a01f40de80fd2cd2031a07ec1bd01fa01cc0078119042a07fc0f5815901560be6718852526e90ab60078119015650840de409982b20262145c0ab0a4a53d2125c4a709f5088e1c0933d0b11078e2b8819b03a615447b0846a804f12841138027001e0882013c1e3004e0ab4145824b086e088c157d23503f24ce2111c28b03c6009c12584370446078c013828b0ace081c28b82f9120e0abc1058cc11106492416592ea85f34b1c03e422391a2088a0f1c24b0e0e0ab417c8e310a4a2214440887310ea0c84052820703c624641579669041d029629592352cba0f4c0fc84a5014a1222190c2f91c62223441983f500f90c76091895283d70d3c0f543178f120e441f0430ba83e123217ec48b00810926142810a82ff05fc12442dd85ba092217cc203094206f217ac28f008104ee20782f5156a05e409d84a1042a331495d843d110a07843e9817d183e04bc0998b132c222e1217ac4bd027605e42508be3198a368a0bfc17f0ada09aa175d33d0081044618680a8802b00540884137802a04da174c01508190b9600a84328057005401542e3802a10fa0bcc01502f10b7e00a83c485bb)))) (q (q (ReplayFast.packedGroup 6 0x13dc020806b051901660e480a500b2028e27b828d2d2a01ac020405981460724052802105da004402c88ed05360104b51835703a9016609d94c3022635cc013832906b60a0435b8058814702940518017016a029c296816906b610b4ad540b5814a072405382ed037e0714476829b001a5a8c0b28cd30d4e0db2051d471014502960259471035a028e0a6809f821e5a8a01dc1a905ce3c2401d9036811b01148ec80a681071e340204081880a547a01bc037000d01de187802680d709e414c8de280b7087c745405780ee01e4011403f8046147c08f403989ee11b200cc4f70006003c1208039007e006402b8bfb0aba1c1c035805b00ca2c0406284a1042a0fb4040406b8072000c007803f0032128410a805717f6510c440887510b2145441284a500d62fd46d5805b07860f4c5ca96e880d700e4001800f007e0064250821500ae2feca21888110ea4d14215882510b213d45ca80cb17dd015e02b80390006003c01f80190ab64a0c440887510b21494250851504fe2a9c02d8a4701ba2094b7484a5172a0f0c6d540578072000c007803f0032156c9418887115a1ef4440887510b214942508215048206a413f8aa700b623dc06e96e9172a09bc3cd93c3245e020cb07403f8006006401c800f000613dc250806500d600fc0468bf7018a15c413f805b00ae127c3dc96e910b203bc996408d8006003c01f8039094208541208567011a1652035c00f000600fc01c806b011b221c3de80578006015c02d406b89424a0c69e85671601016e96494ec80af000c13f803909420374b7480d10cbe4f2c54f85672e1600e410a84a1001e09042ca888110b201ac001827f09e60fb406e96e9265a4f0c3cd8b951e4a17ec8e983ce807f10d45fd40398072000a01ec3770dae225201cc1210a4a008a00cc0ab0a4a038a001c00f003200f412080032a7602e465e8593110e1ef401c8b0717f600fc5534039800602e4120953b197a164c44387bd007a006401c8b0317ee00fc5514039803200f412080032a7602e465e8593110e22b43de888110ea216401c81c7121e016c215805715fe4f0c3eb960f0f362e54041c42f00de028a02dc7070a76077c9e58a4680af54ec2c981c7270e122c56e40398482000ca9d80b9197a164c4408875268a0e6400c88832492015c0558a9f12aa246c01c8ece80af0904001953b017232f42c9888110ea4d142158825003200f444387bd10b2353c256803f01c623dc9c3805715422a7452e919b07860f4c54c80ed2609015e9e187d70f362e54217809f098500fe039811d2791006612080032a7602e465e85931106492402b801901b6063c090874f004500f612080032a7602e465e8593110221d415b805b007a128402b80df003100f615b800300b60904a9d80b9197a164c4408875011a037c09e40038172000c01e82b7007e0854250808d027a09f407184b70e0e01cc055888511021f4c439886f10ea029405a821d09f603f42b093510a6e13bc1e1819f033a0cf421580272a9e121a01fc46f0482041c02b8019070a1c1c090803f0316198410b85931102493c43a80a5010606642b08537262a20040ef8294807f0064383848b283e57fc21583c3010606646aa853703b200fa01ec003035202e412084f7007a015c00c83850b1e220443a8065018a0324077c42b287e0a0a065c48b0919032638383ed2686075c040403d81720324601803d2bfa000c1f280cb17e60c2c06e8bfb0786092c5ff40cbabfa221c3de80d127962a9a064c0b916d200f4afe8887115a03bc00183ed035202e40648065018a03c4065828309723b62078d5fd110e1ef49e58aa281930904001806509ee0314383821507da06a404040a38146524a01ec00307da06a405c824109ee041c046813d04fa0854088400380ca046407881a90172000c13e8385252657f43018077110a221c21e884b0f7a22b4065841b01923b9c9d74003823203c40d480b90482163c4428887109621cc3de88ad000604f4601801912b6257430180ef042a01dc5d4806b0192562421e930508361d5432e80cb007a28b49c987970f5a05741e84003842e03c408c81a9000603140788ed8819301dc07a40038482163c44387bd110221d4442884b0006041c04680770e0e48bc07c81ed0192077c06780cb0a7614e40fa842b0cf2123c1e18419082e180438e8a2d09aa312a001c2410b1e221c456888110ea180c9d795890cbe0494121822d00ae000c07787ad23b6323469a8b9709560482092c6032b12196c32f858f110e22b42288885109601dc21e841b03be032c29d939323da0b0208cc0f1035202e412084f7027e06c409d96ff17be04463838065018a0202077c5ff0c521a0a040c2831db2116c25c8081010a14ea05cc11901de02e4088812501b6010410b806519aa07ec0838571018a4cf415b815f0cbe562413081210ace4b041b58ecd000a009a092c041023201cc0778241030a04a2088c111023102e608c80b90223015c0398aa68173010407781110ad602e412082b71156077c997411183520194020933d022103be02080b9024a54ec14781190a5e090415b859711022164088807301de291c55380e3153a4d2c2b58915172a10ac3cf8f250f360d844288a8f108a073c9b18db528f1044615b953b020e036c179815f0cbe245408894ee824b046429782410352) (ReplayFast.packedGroup 6 0x299c1d2842307863e4c28082bb06ae2962031c1530a2e4b24533805b14bd017e061801a805b006c061801d0082006c0f88029094200b452189071afa29a2016c01b03e21284014856b20721d4c969401b8082003c0d5801d003615ac2ae81bb120e073200dc023008200a4016801d01161dfc031849b00be04d400d8593110a1f4c02d80fb02b601d49a8405b8a560abc21d805a80c7008c014802d01161dfc2ca88850fa6018c8128603026a006c04580410efe019407d815b0fc201d67ee833d0692009c0da809d29650196045877f0f1a14ac4bc9689067a4afc0da4063805a018c045867f1cf5018e27b8e7c808b0d64013402d803a015c09a80410052008c007803700c60734483802d0ad6054c718812f0a4a220c92492eb049a50e413c804480c7006c020855d01161dfc3c68593110a1f4c03180fb0a5625e4b44833d06b206d40138159180e054a031c153279e129c0dd82052c22009a02fc495094205d202dc3d3083e0bbc32083b301ed0116020804506b252ca022c04500b6017c013822b0d42003cb54859880bf00345af405b804e3adc006805c808b01040228f9300b60034213405b84ea009c46280598dea2082022c041071613dc00e95cf001a01140628aaf2382500437a828d2a8e0222022c4f71bea0c7cae7800d008a3c1c78b82511bb5011602c80450f3a372202cc6811e21012e0298428808b022c03981f0806f06ac0398a6c805b06ec0398a42805308541088022803b02540c6806100e6007415a800f16a615ac0d18152803b0634020806100e6083400796112cd22d4c0d98b3902b20be40a9401b8a4a054a00ac28905ba0d42008c26b05120f0412d40038006092400e8423058a07241da8045050a0034a4c9579021e004418681fd2e3211f4282827b072e0582008c003039252640878249003a108c142800d0022058c10440038052005419e8003005a006c03e8316805b000c00a833d00525a542bf40038ab214549638002802b003400a8005003a0f641ac8100802b00a42ac8515001e15fcb4a8014805300dc00e83df24da012c01680292c6a550c007857b1bf20d142278437084601fc01dc0490b8d00de0148037001e15ea01bc02d00d6010413c8de3001a00dc16381a50e3e51bc1c78838806f00b413c8de300d600a4a88963519fa09da017c29127320a4c067866102e500b6014800d06b258d40fe800d000a008400e8041051a0a6c14e800f0a560d5441e857b0a8e1eca014c00d09ee00a40168005020100b600681430052010400e8059005200742b881bf038a003411b8ce524da09e40a18145008203842958f6f1bf25364168847b0fce0c641e58ea1068e11040e84029ac22003200ec02d008200a4006801d028a0acc476852d016e05a4283827119520b8c141401d805a0104014800f003a15fc2bd933d043e13fcb1382ba805b0034007801d005a14b2014c01d001a00a4296800f005b0df4b4a830f060e15fc2bd920500b6378c21b8e8e8053010400e84f70ab2003428a852d0052483c90282990606064c1464029800622a4257401d8ab2003428a833d06b20056257800280230a14043400d802a00340a581c5002223b43ba847d1faa012c34a80150296003400888ed039207143ba804b08fa3f54b3480b48023004400a814b0392061c27b801d001a009c09181f9005a017c153829f05360a34025926d19ca51c4014845f007500b627b85590a2a120c1e9846700c2003c01b96952cd20cf45dc802d05b6544c017402da6be0182008c01502960034296850711da140c0e481872986007401380110dea018c016821f07ce2cc4aa2402d89ee37a40d48483090a03a4233883d1de20a94016939121ae3b6422694c5209d018e27b801502961bdc006852d0a0e23b40e481bf038a007467291d9051a084c1eb829b02ca12141ee859c802300540a5800d0a5a141c476850309ee00440e4801d2d2a018c1f186710906044c2338fe90aed018e0e484f7004e018c67291b11b4e1c842d780810549018e0138063090658cc10f96912355018e27b8467054a0cfc84440158296003400a852d0a0613dc00e80272cde0a94016801100ca1bd403181950275019627b966f005a018415296950a9a0d34032401587da007427b966f035200340c38015005a01d41e9850304ce0eac86b8ed908b612e4042915b099e455a03ac18709ee1454091800f006e0a9c10d9695099659a460b91a5235e023c0258116806f018403282cd29ee0af40ad82db1b4500560068027050a011413d81c3000204248ec8775011a46a408780152d2a450c2418188803b0e94141801d001a107442f825309ee0fac02687810492009c10f8469086e052c16f95e9000e238403d807505910076006885f083a094c22790072b5500360a58037003a003400083d9014a04b200ec03700021bd400683d9014a0104146821b012e01341f583fd182e1c5c43e8ef10762007204bc4230019023e9c8808f107900de0068037084501660358de30b0a0f7a01bc00d07b2029412483eb051a029c03584b0801b052c0068f61013e5072014c02906b500360528059006e008400082ed000e002c006846b0c42025c74a825f019a56b201bc0a90146029401382f1027602e400380370d6e0f3205cd6951add028e05286f52965016665d81c9014a016437a80a2816b)) (q (ReplayFast.packedGroup 6 0x16c142824905c20034015852b196a130469080a080b70a14170805a80a300141708035001a1454015833d03a600642ac84ae8057019437a805100a6019c00282e100ca0034015805f06ae0a040ea83a280cf00141708065001a145419e81ef05960b544b18c4880cb012c028405f8c26001c12c88db20350146ad5802b800a0b840158051001a019403086f500be2082032c1fd05c20ba4020835b053e0a64196823f0402003c37b857b0a8e05ba028c005147a012c028802b000a0b8417494d510420ffc214402b8056018e02c805f80a603aa015c05900a600141708035001a145400c86f5068600ac1c34059800a0b8401a800d00be0164030c275053e0a8405f405f800a0b8401a805b801a0d6c1938058806b012c01a405186ae4f5201ac10b085100160138359000900a60a496c50015001601380052b5605240288041005214540138005067a1ea41248035026e0d548db8fb9015900d60a4823b0032001419e82a906aa003c8db8fb902f255fc41687f90069014601380052b56010401380050f5209241aa8d88806b052400c8515067a098c02b83bb25f6103a014c027000a56ac0a48029004e001418682ff06aa46dc1af84211f5e001c7db8d951f2100a60a48027000a014418080351f8a420c0a484211f5e128c0f78f9100523c62028c0070292009c01a800503e610a41e640358292009c0028034808f015c003403fa96e3494163946e807b1e341b1402980a2001a011c00f29e5007606b8a988013006c00e802312d613dc01480390ab2011c01e80090476002c2ff868104b200fc13c84731c3e15246e2403f8d0237d2004c03d0072156419e801d0efe00a4004805b0a6208c4132803f0ff9016e01c85590052006c00e86610efe09a4149880b007f22242c985150052006c00e80390ab2011c21482a2801300a400d801d008e008c4b580410cc21dfc27b85ff0d0200fc13482790526202c44485930a2a147c6fa8f9300120cbc20f8511025500fe27b828d08e600fc75c85491ff500fe00283570e1500f6014801b003a00e42ac80230082198427b9551204a221444087d3249e00fc0e0833d003613dc12c828d04d20a540f0803d030500fe01f827900b500fe01c855900520074aa88881249e006c3309025008e4c6401f8ed880b7001401380390ab200a400e95511102493c44287d30036198481285ff2072011c011896b067a096476c805b00be0a5470a80d327d1017e2a4828280b7149491040478efe12849d0403f80360074330924f052609a414b81e1004625ac19e877f09ee00a42ff85fb051a08c40028549004e11cc01f80710262098c3fd817a807f006c330924f05261834112829701aa4eac617870928b6046ca3286971f2633b486a4023803a008c250801b007e202c3df85c300c2026c0d3801d0046128400d80290efe4e1c9418559007100fe00e80230942006c3bf8029270e4a0c2ac80cf09ee4a1c6a28269007e0a3402980c0807f010400e80230942006c014877f270e003c1ab8a8d1a7a01840628a44803b010401f801d0036016c19e800f06b21bd41ab8027001a017c11780ab03b6301c0368177008d016eb4a804902aa00b4a59403f803a010401f806300b6009c1a0968902d5016e19e878d00b5018e020801d00c6009c1ac82392119018e01f80410f1a007400d805f000e5a24951946f2b99017e007809303020d5c0b589511032222411c802925fe02aa01fc041003a030c01f811f001e018c0ad80af211a0d6402f802680c71e3419e834f004e016e2bc9689005a091c11c824e803b016c00e806305160062031c065003a016c00d8029001e4044034806706b2009c03184030f7a221c04c8047288634f40818115120e049a034c78d0dba0cf4380406580b614ac0bc8079000d007602d80650a5602ac152821f02f21274020800f015e38c444287d3198602c40b4835707263e4c00e406580ca019c19e805b00820afc0079011004e018e05780630161019e36e80830e010196061805a80c7056402fd4cf0155016e02f82df0512016c030405f891a01940bc806303ca14ac00d8029001e4044049816b27ba202c44494431a7a043402f806080cb006c01180cf0052015c07c87bd110e01041c1800f01264b2467b40638dba14ac91a83d32cba07a4020800f0f1a490437c83591a9a109202fc90702a100f62928280806f0a9c00d402d85020a140079695054e09e43c6924103ce03fc16b801b013a00f402f825d00460b7c144802d006e10c46fe82571c99017e18786ff06c6000c2b48255028d00f602f82b90556030c06c80bd00ce02ec718877b0cc21c244bc8889007a01a202fc15114aa5064011403781e6098476f402d8f1a001c07982a71b660d8c03981dd1f2649b4144842708461aa40738043076659ca00ec3731ce5006e007801b006e001a00dc04100be07c400e800f0f1a006c1c181530ace4a0c4408859000e015c52f802d0a2a145c0318a6714c61b744bc8b950df20d641e18a8105a500b602f800700ae006c03781f102a6159c9418887115a1ef4440887510b200a4016862909421de447a801d001e13dc0328a63278611dc3cd8b951262026c215808503221eb441b9493117e06a40638a5b084209e4a1c8f0c80cb017c003805714be07c400d804102a6159c941888510e6128400e805b0506) (q (ReplayFast.packedGroup 5 0x2417a8279050a0a1caf6800a80130014001802c800b52cc001c02100090006001800100125a52000c00f00220034001878d07b2000437f926d020a0392008c0030f1a003c0228037248258d40f4802d1bc600f401c8016801f000c0049695001e002401d400f800600dcb5b8423002200240078c7b0bba0244350803e8023000c00480372d6e003c02e8c7b0845003e0048003001e00b46f1400f800600dcb5b842300221abc00180372d6e08ec1ec83a50bba004cb44851504920a0c02183b30f1a003c8df804105020a341348027004a00bc16e817f09e1004e00885dd074a000c01b8033002e004c00f884306a60a0c16e81ee8023000c004803d006d00261ec800080070f64023828504f2000c004800505ea00540264009800631ec0234003808e0a141ec800f000a00ac011801905ea007403b80310dfe3dbc0018309228600240148273236e108c001823305ae006c00884688013011c17a83d9003a001403b86ff04f20a141f6804b00920022026c3ed0016001a00ec04705ea0f640028279050a0fb400e804b800e0124005401d808e0bd41ec827900920072023c3d9000a52ca01fc2e100a1009e147803f004d00f6147803c805b00b4013401b82da006a006c2e10019010604e80268073058c013403585c20b0a019c28f2ba500c61818026805708dc01340298286009a011c235004d005e1478244801300140208019074a107400b941f0011002e76280311d8a40dc0059093210a343c2e287fe803b002c00280070c5600cc1428ec5206e424c027860d0d52326200bc0050082000c00b941f24da397c3a3826b0505005e002804100d60f7a00ac34b003100261d2801505050016023800f000a0b84000801d004600a40298285071a0a9c1ab870b002e00340e981cb00123bea00bc2e1027600aca2f926d002e072c8e0819b2b7e596428e8a2280571be436e82810a3a1adc724918b04b240b2014c00102f200a4ac6401d803a053c0299592803b05240158001000a0cf40bc80b3027600d414280192326001c4168811079a1adc17d81230266074c2ac801c806b0004015833d006a156402a80c5020100d6000803502920a947d540358056042c06280388057011c011c001000a0b840d0400180021bd4025802b000a0b84000800d006a008c142838b12262abc02f9669059d012e031803480470164ad54001806a008c00082850752153cad540018056008c0008285006a0014170882100c256aa011c04b085200d4015800505c20e2c2d5804d0c22177401183af073d014600786ce809b56ac1c582e100c2208402687750a0a109a01ac0350dea0524002803500a2) (ReplayFast.packedGroup 1 0xa000c024800704f20a14143800100ae002400596950069002e63d800705ea002a004c001000a000c024800700ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34659 : (runProg 6 (evenMask 217) (s34659,get4 s34659 0) p34659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h48 h68 h76 h84 h86 h88 h94 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R (R Z7332 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4849,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,Z5744,Z1828,Z1828⟩,⟨(R u20 Z2663 20),(R Z6770 u68 68),(R u20 Z2663 20),(R u20 Z2663 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3758,(R Z7630 u116 116),(R u1 Z199 1)⟩,⟨(R u86 Z1109 86),(R Z4980 u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2015,(R Z5994 u68 68),Z2015,Z2015⟩,⟨Z2871,(R Z6869 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4096 u76 76) u106 106),(R (R (R (R Z7715 u30 30) u94 94) u104 104) u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨Z1318,(R Z5141 u106 106),Z1318,Z1318⟩,⟨(R Z2214 u47 47),Z6248,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 (R Z3122 u116 116) 124),Z7047,(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨Z589,(R Z4661 u106 106),Z7839,Z589⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5546,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6590 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7177 u30 30) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,Z7357,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4870 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5774,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2745 113),(R (R (R Z6807 u30 30) u68 68) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3814,(R Z7649 u116 116),(R Z268 u22 22)⟩,⟨(R u88 Z1162 88),(R Z5006 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 Z2050 48),(R (R Z6060 u30 30) u94 94),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2947 113),Z6891,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,Z4320,(R Z7734 u104 104),Z455⟩,⟨Z1362,(R Z5165 u106 106),Z1362,Z1362⟩,⟨Z2251,(R Z6338 u116 116),Z2251,Z2251⟩,⟨Z3175,(R (R Z7096 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R Z4745 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6672,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7236,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7432,(R u1 Z44 1)⟩,⟨Z961,Z4902,Z961,Z961⟩,⟨Z1907,(R Z5817 u106 106),Z1907,Z1907⟩,⟨(R u86 Z2789 86),(R (R (R Z6830 u30 30) u68 68) u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3861,Z7673,(R u86 Z290 86)⟩,⟨Z1251,(R (R Z5028 u38 38) u76 76),Z1251,Z1251⟩,⟨(R Z2133 u106 106),Z6132,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z2992 124),(R Z6968 u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z485,Z4448,(R Z7760 u116 116),Z485⟩,⟨(R u20 Z1396 20),(R Z5457 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2328,(R Z6468 u104 104),Z2328,Z2328⟩,⟨(R Z3225 u94 94),(R (R (R Z7125 u30 30) u94 94) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z706,Z4767,Z706,Z706⟩,⟨(R Z1763 u106 106),(R Z5633 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2540 113),(R Z6727 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,Z7253,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z7480 u116 116),(R u65 Z128 65)⟩,⟨(R u20 Z990 20),(R (R Z4957 u38 38) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1970,Z5922,Z1970,Z1970⟩,⟨(R u63 Z2815 63),(R Z6846 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3992,(R (R Z7695 u30 30) u94 94),(R u79 Z340 79)⟩,⟨Z1288,(R Z5095 u106 106),Z1288,Z1288⟩,⟨Z2150,Z6194,Z2150,Z2150⟩,⟨(R u127 Z3056 127),(R (R Z6990 u30 30) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4544,(R Z7818 u104 104),(R u79 Z550 79)⟩,⟨(R Z1471 u30 30),(R Z5512 u38 38),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2354,(R (R Z6528 u30 30) u94 94),Z2354,Z2354⟩,⟨(R u127 Z3252 127),Z7158,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4816,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1811,Z5714,Z1811,Z1811⟩,⟨(R u113 Z2577 113),(R Z6751 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3462,Z7281,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z7339,(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4853,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,(R (R Z5754 u38 38) u106 106),Z1832,Z1832⟩,⟨(R u49 Z2701 49),(R Z6775 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R (R (R Z7636 u30 30) u94 94) u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4984 u76 76) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2025 u104 104),(R Z6008 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2885 u24 24),(R Z6873 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z421 1),Z4132,(R (R (R Z7720 u30 30) u94 94) u116 116),(R u1 Z421 1)⟩,⟨Z1328,(R Z5148 u38 38),Z1328,Z1328⟩,⟨Z2229,Z6264,Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z7051,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4684,(R Z7846 u116 116),(R u15 Z619 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5552 u38 38) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u48 Z2467 48),Z6612,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3294 127),Z7186,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7387,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4876 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5789 u38 38) u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2764,(R Z6816 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3826,(R Z7657 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5012 u38 38) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2087,Z6084,Z2087,Z2087⟩,⟨(R u113 Z2956 113),Z6905,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z465,Z4332,Z7743,Z465⟩,⟨Z1370,(R Z5175 u106 106),Z1370,Z1370⟩,⟨(R u48 Z2260 48),Z6412,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3199 u30 30),Z7106,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z671,Z4753,Z671,Z671⟩,⟨(R Z1734 u38 38),Z5598,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2528 113),Z6700,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R (R Z7240 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R (R Z7440 u30 30) u94 94),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4911 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,Z5825,Z1920,Z1920⟩,⟨Z2793,(R (R (R Z6834 u30 30) u68 68) u94 94),Z2793,Z2793⟩⟩,⟨⟨Z300,Z3874,(R Z7679 u116 116),Z300⟩,⟨Z1264,(R Z5035 u76 76),Z1264,Z1264⟩,⟨Z2138,Z6148,Z2138,Z2138⟩,⟨(R u124 Z3004 124),Z6974,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4516,Z7765,(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1402 20),Z5465,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2338,(R Z6482 u116 116),Z2338,Z2338⟩,⟨(R Z3229 u94 94),Z7132,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z715,Z4802,Z715,Z715⟩,⟨Z1785,Z5644,Z1785,Z1785⟩,⟨(R u49 Z2544 49),(R Z6731 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z7258 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3703,(R (R (R Z7581 u30 30) u94 94) u104 104),Z146⟩,⟨Z1023,(R Z4961 u76 76),Z1023,Z1023⟩,⟨(R Z1974 u104 104),(R Z5962 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6853 u68 68) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4007,(R (R Z7701 u30 30) u94 94),(R u79 Z346 79)⟩,⟨Z1296,(R Z5108 u106 106),Z1296,Z1296⟩,⟨Z2154,Z6202,Z2154,Z2154⟩,⟨(R u127 Z3063 127),(R Z7017 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4558,(R Z7823 u104 104),(R u79 Z557 79)⟩,⟨(R Z1494 u94 94),(R Z5525 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2361 48),Z6540,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3256 127),Z7162,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4820,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R Z5720 u38 38),Z1815,Z1815⟩,⟨(R u49 Z2598 49),(R Z6755 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7287 u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R (R Z7346 u30 30) u94 94) u104 104),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4859 u38 38),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1836,(R Z5761 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2727 113),(R Z6781 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R (R (R Z7640 u30 30) u94 94) u116 116),(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),(R Z4992 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 Z2035 48),(R Z6024 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2912,(R (R Z6878 u68 68) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z4148,(R (R Z7725 u30 30) u94 94),(R u65 Z437 65)⟩,⟨(R Z1335 u94 94),Z5154,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2240,Z6292,Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R Z7061 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4737 u76 76),(R Z7852 u116 116),(R u15 Z631 15)⟩,⟨(R Z1655 u94 94),(R Z5558 u38 38),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6628,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3318,(R (R Z7216 u30 30) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7395 u116 116),(R u1 Z36 1)⟩,⟨Z864,Z4882,Z864,Z864⟩,⟨(R Z1892 u38 38),(R (R Z5796 u38 38) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6820 u68 68),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z277,Z3831,Z7663,Z277⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5016 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2099,Z6102,Z2099,Z2099⟩,⟨Z2971,(R Z6914 u116 116),Z2971,Z2971⟩⟩,⟨⟨Z473,Z4384,(R (R Z7751 u104 104) u116 116),Z473⟩,⟨Z1381,Z5191,Z1381,Z1381⟩,⟨Z2300,Z6432,Z2300,Z2300⟩,⟨Z3208,(R Z7115 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z689,Z4757,Z689,Z689⟩,⟨Z1750,Z5605,Z1750,Z1750⟩,⟨(R u113 Z2532 113),(R Z6714 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R (R Z7244 u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3663,Z7448,(R Z87 u68 68)⟩,⟨(R u20 Z973 20),(R Z4916 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1956,(R Z5838 u106 106),Z1956,Z1956⟩,⟨(R u86 Z2797 86),(R (R (R Z6838 u30 30) u68 68) u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7685 u116 116),(R u15 Z309 15)⟩,⟨Z1273,(R (R Z5041 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2142,Z6168,Z2142,Z2142⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4520 u38 38),(R (R Z7779 u104 104) u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),(R Z5478 u38 38),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2343,(R (R Z6504 u30 30) u94 94),Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z7136,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4806 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1791,Z5664,Z1791,Z1791⟩,⟨(R u49 Z2548 49),(R (R (R Z6737 u30 30) u68 68) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3433,Z7271,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3718,(R (R (R Z7585 u30 30) u94 94) u116 116),(R u20 Z155 20)⟩,⟨(R u86 Z1052 86),(R Z4968 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1978,(R Z5978 u68 68),Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R (R Z6860 u68 68) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z364,Z4040,(R (R (R Z7705 u30 30) u94 94) u104 104),Z364⟩,⟨Z1303,(R Z5118 u38 38),Z1303,Z1303⟩,⟨Z2162,Z6212,Z2162,Z2162⟩,⟨(R u124 Z3109 124),(R Z7035 u116 116),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z576,Z4578,(R Z7828 u104 104),Z576⟩,⟨Z1499,(R Z5535 u106 106),Z1499,Z1499⟩,⟨Z2383,Z6556,Z2383,Z2383⟩,⟨(R u127 Z3260 127),Z7166,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4827,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,Z5729,Z1820,Z1820⟩,⟨(R u113 Z2633 113),(R Z6760 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,Z7292,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R (R Z7351 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4865,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1843,(R Z5768 u106 106),Z1843,Z1843⟩,⟨(R u113 Z2738 113),(R Z6787 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3794,(R Z7645 u104 104),Z244⟩,⟨(R u88 Z1156 88),(R Z5002 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2040,Z6034,Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R Z6883 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,(R (R Z7729 u30 30) u94 94),(R u65 Z447 65)⟩,⟨(R Z1339 u94 94),(R Z5159 u38 38),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2244,Z6320,Z2244,Z2244⟩,⟨(R u127 Z3163 127),Z7067,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4741 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5565,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6652 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,(R Z7231 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,Z7426,(R u1 Z40 1)⟩,⟨(R Z914 u84 84),(R Z4888 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1900,(R Z5804 u38 38),Z1900,Z1900⟩,⟨Z2782,(R Z6825 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z286,Z3847,(R Z7669 u104 104),Z286⟩,⟨Z1235,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1235,Z1235⟩,⟨Z2121,Z6118,Z2121,Z2121⟩,⟨(R Z2986 u60 60),Z6930,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z481,Z4424,(R Z7756 u116 116),Z481⟩,⟨Z1392,(R Z5434 u38 38),Z1392,Z1392⟩,⟨(R Z2318 u47 47),(R (R Z6450 u30 30) u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3215,(R (R Z7119 u30 30) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z695 u30 30),(R Z4761 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1759 u106 106),(R Z5619 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2536 113),(R Z6721 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,Z7248,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7470 u104 104),(R u1 Z92 1)⟩,⟨(R u20 Z980 20),(R Z4953 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1960,(R Z5846 u106 106),Z1960,Z1960⟩,⟨Z2806,(R Z6842 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R (R Z7691 u30 30) u94 94),(R u79 Z328 79)⟩,⟨Z1283,(R Z5055 u76 76),Z1283,Z1283⟩,⟨Z2146,Z6184,Z2146,Z2146⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z6985 u30 30) u94 94) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4532,(R Z7798 u104 104),(R u15 Z518 15)⟩,⟨(R u124 Z1433 124),(R Z5489 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2348,(R (R Z6520 u30 30) u94 94),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7153 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4812,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,(R Z5708 u38 38),Z1799,Z1799⟩,⟨(R u113 Z2572 113),(R Z6744 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R Z7275 u104 104) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3737,Z7603,(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z4972 u76 76) u106 106),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z1998 u47 47),(R (R (R Z5986 u30 30) u68 68) u94 94),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u127 Z2852 127),(R (R Z6865 u68 68) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4080 u76 76),(R (R Z7711 u30 30) u94 94),(R Z378 u24 24)⟩,⟨(R Z1311 u30 30),Z5135,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2204,Z6226,Z2204,Z2204⟩,⟨(R u124 (R Z3118 u116 116) 124),Z7043,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨Z585,(R Z4617 u38 38),Z7833,Z585⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5541,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6576 u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7171 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4838,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1824,(R Z5735 u106 106),Z1824,Z1824⟩,⟨(R Z2645 u116 116),(R Z6766 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3510,(R Z7300 u104 104),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7333,(R u1 Z4 1)⟩,⟨Z758,(R Z4850 u38 38),Z758,Z758⟩,⟨Z1829,Z5746,Z1829,Z1829⟩,⟨(R u20 Z2666 20),(R (R Z6772 u68 68) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R Z7631 u116 116),(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),(R Z4981 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2016,(R Z5996 u68 68),Z2016,Z2016⟩,⟨(R Z2882 u24 24),(R Z6870 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z406,(R Z4098 u76 76),(R (R (R Z7716 u30 30) u94 94) u104 104),Z406⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨Z2217,(R (R Z6250 u30 30) u94 94),Z2217,Z2217⟩,⟨(R u124 (R Z3123 u116 116) 124),Z7048,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨Z590,(R Z4663 u106 106),(R Z7840 u116 116),Z590⟩,⟨Z1606,Z5548,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6600,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7181 u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7361,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4871 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5780,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2750,(R Z6808 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R Z269 u38 38),Z3816,Z7650,(R Z269 u38 38)⟩,⟨Z1168,(R Z5007 u76 76),Z1168,Z1168⟩,⟨(R Z2053 u38 38),Z6072,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2952 113),Z6895,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z4324,Z7736,Z459⟩,⟨Z1364,Z5169,Z1364,Z1364⟩,⟨(R u48 Z2253 48),Z6348,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4746 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5580,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6676,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z7237,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R Z7434 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z962,(R Z4906 u76 76),Z962,Z962⟩,⟨Z1913,(R Z5818 u106 106),Z1913,Z1913⟩,⟨Z2790,(R (R (R Z6831 u30 30) u68 68) u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u86 Z292 86),Z3866,Z7674,(R u86 Z292 86)⟩,⟨Z1254,(R (R Z5029 u76 76) u106 106),Z1254,Z1254⟩,⟨(R Z2134 u106 106),Z6136,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z2995 124),Z6969,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z491,Z4460,Z7761,Z491⟩,⟨Z1397,Z5461,Z1397,Z1397⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨(R Z3226 u94 94),(R (R Z7126 u30 30) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z708,Z4799,Z708,Z708⟩,⟨Z1765,(R Z5635 u106 106),Z1765,Z1765⟩,⟨Z2541,(R (R Z6728 u68 68) u116 116),Z2541,Z2541⟩,⟨Z3412,(R Z7254 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R (R Z7567 u30 30) u94 94),(R u65 Z129 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4958 u76 76),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z1971 u104 104),(R Z5956 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2820 63),(R Z6847 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3996,(R (R Z7696 u30 30) u94 94),(R u79 Z341 79)⟩,⟨Z1290,Z5104,Z1290,Z1290⟩,⟨Z2151,Z6196,Z2151,Z2151⟩,⟨(R u127 Z3057 127),(R (R Z6991 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4552,(R Z7819 u104 104),(R u79 Z551 79)⟩,⟨Z1490,(R Z5514 u106 106),Z1490,Z1490⟩,⟨Z2355,(R (R Z6530 u30 30) u94 94),Z2355,Z2355⟩,⟨(R u127 Z3253 127),Z7159,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4817 u38 38),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1812,Z5716,Z1812,Z1812⟩,⟨(R Z2593 u116 116),(R Z6752 u68 68),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3463,Z7282,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R Z7340 u116 116),(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4854,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1833,(R Z5756 u38 38),Z1833,Z1833⟩,⟨(R u49 Z2706 49),(R (R Z6776 u68 68) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R (R Z7637 u30 30) u94 94),(R u65 Z225 65)⟩,⟨(R u86 Z1121 86),(R Z4988 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2027 u104 104),(R Z6012 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2889 88),(R (R Z6875 u68 68) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z424 1),Z4136,(R (R Z7722 u30 30) u94 94),(R u1 Z424 1)⟩,⟨Z1329,Z5149,Z1329,Z1329⟩,⟨Z2236,(R Z6268 u104 104),Z2236,Z2236⟩,⟨(R u63 Z3138 63),Z7052,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4700,(R Z7847 u116 116),(R u15 Z620 15)⟩,⟨(R u88 Z1649 88),(R Z5553 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 Z2468 48),Z6616,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7187,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z7389 u116 116),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4877,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z5790 u38 38),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R Z6817 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3827,(R Z7660 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5013 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2089,Z6088,Z2089,Z2089⟩,⟨(R u113 Z2958 113),(R (R Z6906 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z470,Z4360,(R Z7748 u104 104),Z470⟩,⟨Z1371,(R Z5177 u106 106),Z1371,Z1371⟩,⟨(R u124 Z2276 124),Z6414,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3200 u30 30),(R (R Z7107 u30 30) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z676,Z4754,Z676,Z676⟩,⟨(R Z1735 u38 38),(R Z5599 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2529 113),(R Z6702 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R (R (R Z7241 u30 30) u94 94) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R (R (R Z7441 u30 30) u94 94) u116 116),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R Z4912 u38 38) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,Z5829,Z1922,Z1922⟩,⟨(R u86 Z2794 86),(R (R (R Z6835 u30 30) u68 68) u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3875,Z7680,(R u15 Z302 15)⟩,⟨Z1265,(R (R Z5036 u76 76) u106 106),Z1265,Z1265⟩,⟨Z2139,Z6152,Z2139,Z2139⟩,⟨(R u124 Z3006 124),Z6977,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4517 u38 38),(R Z7766 u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1405 20),(R Z5466 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2339,(R (R Z6494 u30 30) u94 94),Z2339,Z2339⟩,⟨(R u63 Z3232 63),Z7133,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4803,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1787,Z5651,Z1787,Z1787⟩,⟨(R u49 Z2545 49),(R Z6732 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,Z7260,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3704,(R (R Z7582 u30 30) u94 94),(R u20 Z147 20)⟩,⟨(R Z1046 u22 22),(R Z4963 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1975,(R Z5964 u68 68),Z1975,Z1975⟩,⟨(R u127 Z2837 127),(R Z6855 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z4008,(R (R (R Z7702 u30 30) u94 94) u116 116),Z349⟩,⟨Z1297,Z5110,Z1297,Z1297⟩,⟨Z2155,Z6204,Z2155,Z2155⟩,⟨(R u124 Z3100 124),(R Z7024 u116 116),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4560,(R Z7825 u104 104),(R Z562 u76 76)⟩,⟨(R Z1495 u94 94),Z5532,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2364 48),(R Z6544 u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3257 127),Z7163,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4821,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5722 u38 38),Z1817,Z1817⟩,⟨(R u49 Z2609 49),(R (R Z6757 u68 68) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,Z7289,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R (R Z7348 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4860,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1837,Z5763,Z1837,Z1837⟩,⟨(R u113 Z2731 113),(R (R (R Z6782 u30 30) u68 68) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R (R Z7641 u30 30) u94 94),(R u65 Z237 65)⟩,⟨(R Z1151 u24 24),(R (R Z4993 u38 38) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2036,(R Z6026 u68 68),Z2036,Z2036⟩,⟨(R u49 Z2920 49),(R Z6880 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4152,(R (R Z7726 u30 30) u94 94),(R u65 Z440 65)⟩,⟨(R Z1336 u94 94),Z5156,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,Z6298,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7062,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4738 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,(R Z5559 u106 106),Z1659,Z1659⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6632 u104 104),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3319,(R Z7220 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7396 u116 116),(R u1 Z37 1)⟩,⟨(R Z889 u22 22),(R Z4883 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1894 u38 38),(R (R Z5797 u38 38) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6821 u68 68),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3832,(R Z7664 u116 116),(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5018 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2104,Z6104,Z2104,Z2104⟩,⟨Z2972,Z6916,Z2972,Z2972⟩⟩,⟨⟨Z475,Z4400,(R Z7753 u104 104),Z475⟩,⟨Z1388,Z5420,Z1388,Z1388⟩,⟨Z2301,(R Z6438 u116 116),Z2301,Z2301⟩,⟨Z3209,Z7116,Z3209,Z3209⟩⟩,⟨⟨(R Z692 u30 30),Z4758,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1751,(R Z5610 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2533 113),(R Z6715 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3376,(R (R (R Z7245 u30 30) u94 94) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7463,Z88⟩,⟨(R u20 Z974 20),(R Z4918 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1957,(R Z5840 u106 106),Z1957,Z1957⟩,⟨(R u86 Z2798 86),(R Z6839 u68 68),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3880,(R Z7686 u116 116),(R u15 Z314 15)⟩,⟨Z1274,(R Z5044 u76 76),Z1274,Z1274⟩,⟨Z2143,Z6172,Z2143,Z2143⟩,⟨(R u63 Z3030 63),(R (R Z6982 u30 30) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z512,Z4524,(R Z7788 u116 116),Z512⟩,⟨Z1421,(R Z5480 u38 38),Z1421,Z1421⟩,⟨Z2344,(R (R (R Z6508 u30 30) u94 94) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z7141,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4807,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1796,Z5669,Z1796,Z1796⟩,⟨(R u49 Z2549 49),(R Z6738 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R Z7272 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3719,(R (R Z7586 u30 30) u94 94),(R u20 Z158 20)⟩,⟨(R u86 Z1057 86),(R Z4969 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1981,(R Z5980 u68 68),Z1981,Z1981⟩,⟨(R u127 Z2847 127),(R Z6862 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,(R Z4052 u76 76),(R (R Z7707 u30 30) u94 94),Z366⟩,⟨Z1304,(R Z5120 u106 106),Z1304,Z1304⟩,⟨Z2189,Z6216,Z2189,Z2189⟩,⟨(R u124 Z3110 124),Z7037,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z579,Z4580,(R Z7829 u104 104),Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5536,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2384,(R Z6558 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R Z7167 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4829 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z5731,Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R (R Z6761 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,Z7295,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R (R Z7352 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4867,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1844,(R Z5769 u106 106),Z1844,Z1844⟩,⟨(R u113 Z2739 113),(R Z6788 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3810,Z7646,Z247⟩,⟨(R u88 Z1158 88),(R (R Z5003 u38 38) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2047 48),Z6036,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2940 113),Z6884,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4180,(R (R (R Z7730 u30 30) u94 94) u116 116),(R u65 Z449 65)⟩,⟨(R Z1340 u94 94),(R Z5160 u38 38),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2246,Z6328,Z2246,Z2246⟩,⟨(R u127 Z3164 127),Z7070,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4742 u38 38) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z6656,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7233,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7427 u104 104),(R u1 Z41 1)⟩,⟨Z917,Z4891,Z917,Z917⟩,⟨Z1901,(R Z5808 u38 38),Z1901,Z1901⟩,⟨(R u86 Z2783 86),(R (R Z6826 u68 68) u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3848,(R (R Z7670 u104 104) u116 116),(R u86 Z287 86)⟩,⟨Z1236,(R (R Z5023 u38 38) u76 76),Z1236,Z1236⟩,⟨Z2125,Z6120,Z2125,Z2125⟩,⟨(R Z2987 u60 60),Z6934,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z482,Z4428,Z7757,Z482⟩,⟨Z1393,(R Z5436 u106 106),Z1393,Z1393⟩,⟨(R Z2319 u47 47),(R (R Z6452 u30 30) u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3217,(R (R (R Z7121 u30 30) u94 94) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R Z697 u30 30),Z4762,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1760 u106 106),(R Z5622 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2537 113),(R (R Z6724 u68 68) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,(R Z7250 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R (R Z7471 u104 104) u116 116),(R u1 Z104 1)⟩,⟨(R u20 Z984 20),(R Z4954 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1967,(R Z5851 u106 106),Z1967,Z1967⟩,⟨(R u63 Z2808 63),(R Z6843 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3934,(R (R Z7692 u30 30) u94 94),(R u79 Z331 79)⟩,⟨Z1285,Z5088,Z1285,Z1285⟩,⟨Z2147,Z6188,Z2147,Z2147⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6987 u30 30) u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4533,(R Z7799 u104 104),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5491 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u48 Z2349 48),(R (R (R Z6521 u30 30) u94 94) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3249 127),(R Z7154 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4813,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,Z5709,Z1800,Z1800⟩,⟨(R u113 Z2573 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R Z7277 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z163,Z3739,(R (R Z7615 u104 104) u116 116),Z163⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4973 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1999 u47 47),(R (R (R Z5988 u30 30) u68 68) u94 94),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2855,(R (R (R Z6866 u68 68) u104 104) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z379 u24 24),(R Z4084 u76 76),(R (R (R Z7712 u30 30) u94 94) u104 104),(R Z379 u24 24)⟩,⟨(R Z1314 u30 30),Z5138,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2210 u47 47),Z6228,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7044,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨Z586,Z4640,Z7835,Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5542 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6580,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7172,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4840 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1825,(R Z5737 u106 106),Z1825,Z1825⟩,⟨(R u20 Z2654 20),(R Z6767 u68 68),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3512,Z7305,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z7336 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),Z4851,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1830,Z5751,Z1830,Z1830⟩,⟨(R Z2668 u60 60),(R Z6773 u68 68),(R Z2668 u60 60),(R Z2668 u60 60)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R (R Z7633 u30 30) u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4982 u38 38) u76 76),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2022,(R Z6000 u68 68),Z2022,Z2022⟩,⟨(R Z2883 u24 24),(R (R Z6871 u68 68) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4100 u76 76),(R (R (R Z7717 u30 30) u94 94) u104 104),(R u1 Z414 1)⟩,⟨Z1323,Z5145,Z1323,Z1323⟩,⟨Z2219,(R (R Z6252 u30 30) u94 94),Z2219,Z2219⟩,⟨Z3124,Z7049,Z3124,Z3124⟩⟩,⟨⟨Z591,(R Z4664 u106 106),(R Z7841 u116 116),Z591⟩,⟨(R (R Z1627 u24 24) u30 30),Z5550,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6604 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7183,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7380 u104 104) u116 116),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4873 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5782,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2753,(R (R Z6811 u68 68) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3817,(R Z7653 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1181,(R Z5009 u76 76),Z1181,Z1181⟩,⟨Z2083,(R Z6076 u104 104),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6898 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z460,Z4328,(R Z7738 u116 116),Z460⟩,⟨Z1366,(R Z5172 u106 106),Z1366,Z1366⟩,⟨(R u48 Z2255 48),Z6402,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3194,Z7101,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4748 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z5585,Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6684,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R (R Z7238 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R (R Z7436 u30 30) u94 94),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R Z4908 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1918,(R Z5820 u106 106),Z1918,Z1918⟩,⟨Z2791,(R (R (R (R Z6832 u30 30) u68 68) u94 94) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u86 Z293 86),Z3868,(R Z7675 u116 116),(R u86 Z293 86)⟩,⟨Z1259,(R Z5030 u76 76),Z1259,Z1259⟩,⟨Z2135,Z6140,Z2135,Z2135⟩,⟨Z2998,(R (R Z6971 u30 30) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z502,Z4468,Z7762,Z502⟩,⟨(R u20 Z1399 20),Z5463,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2330,Z6476,Z2330,Z2330⟩,⟨(R Z3227 u94 94),(R (R Z7127 u30 30) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z710,Z4800,Z710,Z710⟩,⟨Z1770,(R Z5637 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2542 49),(R Z6729 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,Z7255,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R (R Z7578 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4959 u76 76) u106 106),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z1972 u104 104),(R Z5958 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z6849 u68 68) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4000,(R (R Z7697 u30 30) u94 94),(R u79 Z343 79)⟩,⟨Z1291,Z5105,Z1291,Z1291⟩,⟨Z2152,Z6198,Z2152,Z2152⟩,⟨(R u127 Z3061 127),Z6995,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4553 u38 38),(R (R Z7820 u104 104) u116 116),(R u79 Z555 79)⟩,⟨Z1491,Z5518,Z1491,Z1491⟩,⟨Z2358,(R (R Z6532 u30 30) u94 94),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7160 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4818,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1813,(R Z5717 u38 38),Z1813,Z1813⟩,⟨Z2594,(R (R (R Z6753 u30 30) u68 68) u94 94),Z2594,Z2594⟩,⟨Z3464,(R Z7284 u116 116),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z7341,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4856,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,(R Z5758 u38 38),Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R Z6777 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R (R Z7638 u30 30) u94 94),(R u65 Z227 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4990 u76 76),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2028 u104 104),(R Z6016 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2900 88),(R Z6876 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R (R Z7723 u30 30) u94 94),(R u1 Z426 1)⟩,⟨Z1330,(R Z5150 u106 106),Z1330,Z1330⟩,⟨Z2237,Z6276,Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R (R Z7057 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4733 u76 76),(R Z7850 u116 116),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),(R Z5554 u38 38),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 Z2469 48),(R Z6618 u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7197,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7391,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4878,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R Z5791 u38 38),Z1885,Z1885⟩,⟨(R Z2775 u22 22),(R (R (R Z6818 u30 30) u68 68) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z275,Z3829,Z7661,Z275⟩,⟨(R u88 Z1218 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2090,(R Z6092 u116 116),Z2090,Z2090⟩,⟨Z2961,Z6911,Z2961,Z2961⟩⟩,⟨⟨Z471,Z4372,(R Z7749 u104 104),Z471⟩,⟨Z1375,Z5184,Z1375,Z1375⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6418,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3201 u30 30),(R Z7111 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z682,Z4755,Z682,Z682⟩,⟨Z1736,Z5600,Z1736,Z1736⟩,⟨(R u113 Z2530 113),Z6712,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R (R Z7242 u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R (R Z7443 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z969,(R Z4913 u76 76),Z969,Z969⟩,⟨Z1923,Z5831,Z1923,Z1923⟩,⟨(R u86 Z2795 86),(R (R (R (R Z6836 u30 30) u68 68) u94 94) u116 116),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u15 Z305 15),Z3877,(R Z7682 u116 116),(R u15 Z305 15)⟩,⟨Z1267,(R (R Z5037 u76 76) u106 106),Z1267,Z1267⟩,⟨Z2140,Z6156,Z2140,Z2140⟩,⟨Z3009,Z6978,Z3009,Z3009⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4518 u38 38),(R Z7767 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1406,(R Z5473 u38 38),Z1406,Z1406⟩,⟨Z2340,(R (R Z6496 u30 30) u94 94),Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R Z7134 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z719,(R Z4804 u38 38),Z719,Z719⟩,⟨Z1788,Z5655,Z1788,Z1788⟩,⟨(R u49 Z2546 49),(R Z6735 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z7262 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3708,(R (R Z7583 u30 30) u94 94),(R u20 Z149 20)⟩,⟨(R Z1048 u22 22),(R Z4965 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1976 u104 104),(R Z5968 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6856 u68 68) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z4011,(R (R Z7703 u30 30) u94 94),Z353⟩,⟨Z1298,Z5112,Z1298,Z1298⟩,⟨Z2156,(R Z6206 u104 104),Z2156,Z2156⟩,⟨(R u124 Z3101 124),Z7026,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z567,(R Z4564 u106 106),(R Z7826 u104 104),Z567⟩,⟨(R Z1496 u94 94),(R Z5533 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2367,Z6548,Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R Z7164 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4823,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,(R Z5724 u38 38),Z1818,Z1818⟩,⟨(R u49 Z2610 49),(R Z6758 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R Z7290 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R (R Z7349 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4861 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1838,Z5765,Z1838,Z1838⟩,⟨(R u113 Z2732 113),(R Z6783 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R (R Z7642 u30 30) u94 94),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z4994 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 Z2038 48),(R Z6028 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2921 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4164 u106 106),(R (R (R Z7727 u30 30) u94 94) u116 116),(R u65 Z441 65)⟩,⟨(R Z1337 u94 94),(R Z5157 u38 38),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,(R (R Z6308 u30 30) u94 94),Z2242,Z2242⟩,⟨(R u127 Z3154 127),Z7064,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4739 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5561,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6636 u104 104),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3320,(R Z7224 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R (R Z7412 u30 30) u94 94),(R u1 Z38 1)⟩,⟨(R u86 Z907 86),(R Z4884 u106 106),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z1896 u38 38),(R (R Z5799 u38 38) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6822 u68 68) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z284,Z3842,(R Z7667 u104 104),Z284⟩,⟨(R u88 Z1228 88),(R Z5020 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2107,Z6108,Z2107,Z2107⟩,⟨Z2983,Z6920,Z2983,Z2983⟩⟩,⟨⟨Z478,Z4404,Z7754,Z478⟩,⟨Z1389,Z5421,Z1389,Z1389⟩,⟨Z2302,Z6446,Z2302,Z2302⟩,⟨Z3211,Z7117,Z3211,Z3211⟩⟩,⟨⟨Z693,(R Z4759 u38 38),Z693,Z693⟩,⟨Z1754,Z5614,Z1754,Z1754⟩,⟨(R u113 Z2534 113),(R Z6719 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R (R Z7246 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R Z7468 u104 104),(R u1 Z90 1)⟩,⟨(R u20 Z978 20),(R Z4920 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1958,(R Z5842 u106 106),Z1958,Z1958⟩,⟨(R u86 Z2799 86),(R Z6840 u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,(R (R Z7688 u30 30) u94 94),(R u15 Z317 15)⟩,⟨Z1280,(R Z5048 u76 76),Z1280,Z1280⟩,⟨Z2144,Z6174,Z2144,Z2144⟩,⟨(R u63 Z3036 63),(R (R Z6983 u30 30) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4525 u106 106),(R Z7795 u116 116),(R u15 Z513 15)⟩,⟨(R u124 Z1424 124),(R Z5481 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2345,(R (R Z6512 u30 30) u94 94),Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z7147,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4808,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1797,(R Z5688 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2550 49),(R (R Z6741 u68 68) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3436,(R Z7273 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3733,(R (R Z7587 u30 30) u94 94),Z159⟩,⟨(R u86 Z1058 86),(R (R Z4970 u38 38) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1983,(R Z5982 u68 68),Z1983,Z1983⟩,⟨(R u127 Z2849 127),(R (R Z6863 u68 68) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4061 u76 76),(R (R (R Z7709 u30 30) u94 94) u116 116),(R Z376 u24 24)⟩,⟨Z1308,Z5124,Z1308,Z1308⟩,⟨Z2191,Z6220,Z2191,Z2191⟩,⟨(R u124 Z3113 124),Z7041,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z580,(R (R Z4593 u38 38) u106 106),(R (R Z7830 u104 104) u116 116),Z580⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5537,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2394,Z6568,Z2394,Z2394⟩,⟨(R u127 Z3263 127),Z7168,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4831 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R Z5732 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2635 113),(R Z6762 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R (R Z7296 u30 30) u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7354,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R Z4868 u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1846,(R Z5771 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2743 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z249,Z3811,Z7647,Z249⟩,⟨(R u88 Z1159 88),(R Z5004 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2048 48),Z6052,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2943 113),Z6889,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R (R (R Z7731 u30 30) u94 94) u116 116),(R u65 Z450 65)⟩,⟨Z1341,(R Z5162 u38 38),Z1341,Z1341⟩,⟨(R u48 Z2247 48),Z6332,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3165 127),(R (R Z7071 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4743 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z6660,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7234,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,Z7429,(R u1 Z42 1)⟩,⟨(R u20 Z922 20),Z4895,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1905,(R Z5810 u38 38),Z1905,Z1905⟩,⟨Z2787,(R Z6827 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z288,Z3849,(R Z7671 u104 104),Z288⟩,⟨Z1241,(R (R Z5024 u38 38) u76 76),Z1241,Z1241⟩,⟨(R Z2130 u106 106),(R (R Z6126 u30 30) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2989 u60 60),(R (R Z6935 u30 30) u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z483,Z4432,Z7758,Z483⟩,⟨Z1394,(R Z5447 u106 106),Z1394,Z1394⟩,⟨Z2326,Z6460,Z2326,Z2326⟩,⟨Z3220,(R (R Z7123 u30 30) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z702,Z4763,Z702,Z702⟩,⟨Z1761,(R Z5624 u38 38),Z1761,Z1761⟩,⟨(R u113 Z2538 113),(R Z6725 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7251,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7473 u104 104),(R u65 Z126 65)⟩,⟨(R u20 Z985 20),(R Z4955 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1968,Z5861,Z1968,Z1968⟩,⟨(R u63 Z2811 63),(R Z6844 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3976 u76 76),(R (R Z7693 u30 30) u94 94),(R u79 Z334 79)⟩,⟨Z1286,Z5091,Z1286,Z1286⟩,⟨Z2148,(R (R Z6190 u30 30) u94 94),Z2148,Z2148⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6988 u30 30) u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4535,(R Z7809 u116 116),(R u15 Z525 15)⟩,⟨Z1447,(R Z5493 u106 106),Z1447,Z1447⟩,⟨(R u48 Z2351 48),(R (R (R Z6522 u30 30) u94 94) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3250 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4814,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,(R Z5710 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2575 113),(R Z6747 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,Z7279,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3741,Z7621,Z194⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4976 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2001 u47 47),(R Z5990 u68 68),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,(R (R Z6867 u68 68) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4086 u38 38) u76 76),(R (R (R Z7713 u30 30) u94 94) u104 104),(R u88 Z382 88)⟩,⟨Z1316,(R Z5139 u38 38),Z1316,Z1316⟩,⟨(R Z2211 u47 47),Z6230,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3120 124),Z7045,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z587,(R Z4652 u106 106),Z7836,Z587⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5543,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2399 u106 106),Z6584,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3268 63),Z7175,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4842 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1826,Z5740,Z1826,Z1826⟩,⟨(R u20 Z2657 20),(R (R (R Z6768 u30 30) u68 68) u94 94),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3514,(R (R Z7321 u30 30) u94 94),Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3538,Z7338,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4852 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1831,(R Z5753 u38 38),Z1831,Z1831⟩,⟨Z2700,(R Z6774 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R (R Z7635 u30 30) u94 94),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4983 u76 76),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2024 u104 104),(R (R Z6004 u68 68) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2884 u24 24),(R Z6872 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4112 u76 76),(R (R Z7719 u30 30) u94 94),(R u1 Z415 1)⟩,⟨Z1324,Z5147,Z1324,Z1324⟩,⟨Z2224,Z6256,Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R Z7050 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R Z4672 u106 106),Z7845,Z618⟩,⟨(R Z1629 u30 30),(R Z5551 u38 38),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u48 Z2465 48),Z6608,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 Z3292 127),(R Z7185 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7385 u116 116),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4875 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5787,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2755,(R (R Z6815 u68 68) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3823,Z7655,(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5011 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2084,Z6080,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6900,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z463,Z4331,Z7740,Z463⟩,⟨Z1369,(R Z5173 u106 106),Z1369,Z1369⟩,⟨Z2257,(R (R Z6408 u30 30) u94 94),Z2257,Z2257⟩,⟨Z3198,(R Z7104 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z669,(R Z4750 u76 76),Z669,Z669⟩,⟨(R Z1733 u38 38),(R Z5589 u38 38),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2527 113),Z6696,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,(R (R Z7239 u30 30) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R (R (R Z7437 u30 30) u94 94) u104 104),(R u65 Z67 65)⟩,⟨(R Z965 u84 84),(R Z4910 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1919,(R Z5822 u106 106),Z1919,Z1919⟩,⟨(R u86 Z2792 86),(R (R (R Z6833 u30 30) u68 68) u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z295,Z3873,Z7678,Z295⟩,⟨Z1262,(R Z5033 u76 76),Z1262,Z1262⟩,⟨Z2137,(R Z6144 u104 104),Z2137,Z2137⟩,⟨(R u124 Z3002 124),Z6972,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4472,(R Z7763 u116 116),(R Z506 u76 76)⟩,⟨Z1400,(R Z5464 u38 38),Z1400,Z1400⟩,⟨Z2331,Z6480,Z2331,Z2331⟩,⟨(R Z3228 u94 94),Z7131,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z712,Z4801,Z712,Z712⟩,⟨Z1783,Z5640,Z1783,Z1783⟩,⟨(R u49 Z2543 49),(R Z6730 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3415,Z7256,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3697,(R (R Z7580 u30 30) u94 94),(R Z139 u68 68)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4960 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1973 u104 104),(R Z5960 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2826 63),(R Z6851 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4005,(R (R (R Z7698 u30 30) u94 94) u104 104),(R u79 Z344 79)⟩,⟨Z1292,(R Z5106 u38 38),Z1292,Z1292⟩,⟨Z2153,Z6200,Z2153,Z2153⟩,⟨(R u127 Z3062 127),Z7000,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4554 u38 38),(R Z7822 u104 104),(R u79 Z556 79)⟩,⟨Z1492,Z5522,Z1492,Z1492⟩,⟨(R u48 Z2360 48),Z6536,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3255 127),Z7161,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4819 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,(R (R Z5718 u38 38) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2597 49),(R Z6754 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,Z7286,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,(R (R Z7343 u30 30) u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4858,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1835,(R Z5760 u38 38),Z1835,Z1835⟩,⟨(R u49 Z2719 49),(R Z6778 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R (R Z7639 u30 30) u94 94),(R u65 Z232 65)⟩,⟨Z1129,(R Z4991 u76 76),Z1129,Z1129⟩,⟨Z2029,(R (R Z6018 u68 68) u116 116),Z2029,Z2029⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6877 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4145,(R (R (R Z7724 u30 30) u94 94) u116 116),(R u65 Z434 65)⟩,⟨Z1334,Z5152,Z1334,Z1334⟩,⟨Z2238,Z6280,Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z7058,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4736 u76 76),Z7851,(R u15 Z622 15)⟩,⟨(R u88 Z1652 88),(R Z5556 u38 38),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6624,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3317,Z7201,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R Z7392 u116 116),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4880,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z5793 u38 38),Z1886,Z1886⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6819 u68 68),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z276 86),Z3830,Z7662,(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5015 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2096,Z6100,Z2096,Z2096⟩,⟨Z2965,Z6913,Z2965,Z2965⟩⟩,⟨⟨Z472,Z4380,(R Z7750 u104 104),Z472⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨Z2295,Z6426,Z2295,Z2295⟩,⟨(R Z3203 u30 30),Z7114,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z686,Z4756,Z686,Z686⟩,⟨(R Z1737 u38 38),(R Z5601 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2531 113),(R Z6713 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,(R (R Z7243 u30 30) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R Z7446 u104 104),(R u65 Z71 65)⟩,⟨(R u20 Z972 20),(R (R Z4914 u76 76) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1955,Z5836,Z1955,Z1955⟩,⟨Z2796,(R (R (R Z6837 u30 30) u68 68) u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7684,(R u15 Z308 15)⟩,⟨Z1268,(R (R Z5039 u76 76) u106 106),Z1268,Z1268⟩,⟨Z2141,Z6164,Z2141,Z2141⟩,⟨(R Z3016 u106 106),(R Z6979 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4519 u38 38),Z7768,(R Z510 u106 106)⟩,⟨(R u20 Z1408 20),(R (R Z5474 u38 38) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2342,(R (R Z6500 u30 30) u94 94),Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z7135,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4805,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1789,Z5660,Z1789,Z1789⟩,⟨(R u49 Z2547 49),(R Z6736 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,Z7267,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3710,(R (R Z7584 u30 30) u94 94),(R u20 Z153 20)⟩,⟨(R u86 Z1051 86),(R Z4966 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1977,(R Z5972 u68 68),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6857 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z354,Z4012,(R (R Z7704 u30 30) u94 94),Z354⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨Z2159,(R Z6208 u104 104),Z2159,Z2159⟩,⟨(R u124 Z3107 124),(R Z7031 u116 116),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z569,Z4568,(R (R Z7827 u104 104) u116 116),Z569⟩,⟨(R Z1497 u94 94),Z5534,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2382,Z6552,Z2382,Z2382⟩,⟨(R u127 Z3259 127),Z7165,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4825,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1819,(R Z5725 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2632 113),(R Z6759 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7291 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R (R (R Z7350 u30 30) u94 94) u116 116),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4862,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1840,Z5767,Z1840,Z1840⟩,⟨(R u113 Z2733 113),(R (R Z6786 u68 68) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7643,(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R (R Z4995 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2039 48),Z6032,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2927 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R (R Z7728 u30 30) u94 94),(R u65 Z446 65)⟩,⟨Z1338,(R (R Z5158 u38 38) u106 106),Z1338,Z1338⟩,⟨(R u48 Z2243 48),Z6312,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3162 127),(R Z7065 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4740 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5563,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6640 u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3321,(R (R Z7227 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R Z7423 u30 30) u94 94),(R u1 Z39 1)⟩,⟨(R u86 Z908 86),(R Z4886 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1899,(R (R Z5801 u38 38) u106 106),Z1899,Z1899⟩,⟨Z2781,(R Z6824 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u86 Z285 86),Z3845,(R Z7668 u104 104),(R u86 Z285 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5021 u38 38) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2108,Z6112,Z2108,Z2108⟩,⟨Z2984,(R Z6929 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z480,Z4420,Z7755,Z480⟩,⟨Z1390,(R Z5424 u106 106),Z1390,Z1390⟩,⟨(R Z2316 u47 47),Z6448,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3214,(R (R Z7118 u30 30) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R Z694 u30 30),Z4760,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1757,(R (R Z5618 u38 38) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2535 113),(R (R (R Z6720 u30 30) u68 68) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R (R Z7247 u30 30) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R Z7469 u104 104),(R u1 Z91 1)⟩,⟨(R u20 Z979 20),(R Z4952 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1959,(R Z5844 u106 106),Z1959,Z1959⟩,⟨Z2800,(R (R Z6841 u68 68) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R (R (R Z7690 u30 30) u94 94) u104 104),(R u15 Z320 15)⟩,⟨Z1282,(R Z5050 u76 76),Z1282,Z1282⟩,⟨Z2145,Z6176,Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R (R Z6984 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4528 u106 106),(R Z7797 u104 104),(R u15 Z517 15)⟩,⟨(R u124 Z1427 124),(R Z5488 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2347,(R (R Z6514 u30 30) u94 94),Z2347,Z2347⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7152 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4810,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1798,(R Z5690 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2551 49),(R Z6742 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R Z7274 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3735,(R Z7594 u116 116),(R u20 Z160 20)⟩,⟨Z1075,(R Z4971 u76 76),Z1075,Z1075⟩,⟨Z1984,(R Z5984 u68 68),Z1984,Z1984⟩,⟨(R u127 Z2850 127),(R (R Z6864 u68 68) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4077 u76 76),(R (R Z7710 u30 30) u94 94),(R Z377 u24 24)⟩,⟨(R Z1309 u30 30),(R Z5131 u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2203,(R Z6222 u116 116),Z2203,Z2203⟩,⟨(R u124 Z3116 124),(R (R Z7042 u30 30) u94 94),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z581,(R (R Z4594 u38 38) u106 106),(R (R Z7831 u104 104) u116 116),Z581⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5539,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6572,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3264,Z7169,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),Z4835,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1823,(R Z5733 u106 106),Z1823,Z1823⟩,⟨(R u113 Z2636 113),(R Z6763 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3508,Z7297,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7356,(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4869 u38 38) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5773 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6791 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z258,Z3813,Z7648,Z258⟩,⟨(R u88 Z1161 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2049,Z6056,Z2049,Z2049⟩,⟨(R u113 Z2946 113),(R (R Z6890 u30 30) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4316,(R (R Z7732 u30 30) u94 94),(R u65 Z452 65)⟩,⟨Z1343,(R Z5164 u38 38),Z1343,Z1343⟩,⟨(R u48 Z2249 48),Z6336,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3166 127),Z7081,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4744 u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5569 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2522 49),Z6668,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,(R Z7235 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7431 u116 116),(R u1 Z43 1)⟩,⟨Z960,Z4897,Z960,Z960⟩,⟨Z1906,(R Z5815 u38 38),Z1906,Z1906⟩,⟨(R u86 Z2788 86),(R (R (R Z6829 u30 30) u68 68) u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z289 86),Z3854,(R Z7672 u104 104),(R u86 Z289 86)⟩,⟨Z1242,(R (R Z5026 u38 38) u76 76),Z1242,Z1242⟩,⟨(R Z2131 u106 106),(R (R Z6128 u30 30) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2990,(R (R Z6960 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z484,(R Z4444 u106 106),Z7759,Z484⟩,⟨Z1395,(R Z5455 u38 38),Z1395,Z1395⟩,⟨Z2327,Z6464,Z2327,Z2327⟩,⟨Z3224,(R (R Z7124 u30 30) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z704,Z4765,Z704,Z704⟩,⟨(R Z1762 u106 106),(R Z5632 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2539 113),(R Z6726 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3397,Z7252,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7476 u116 116),(R u65 Z127 65)⟩,⟨(R u20 Z986 20),(R Z4956 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1969,Z5867,Z1969,Z1969⟩,⟨(R u63 Z2814 63),(R (R Z6845 u68 68) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3980,(R (R (R Z7694 u30 30) u94 94) u116 116),(R u79 Z335 79)⟩,⟨Z1287,(R Z5093 u38 38),Z1287,Z1287⟩,⟨Z2149,(R (R Z6192 u30 30) u94 94),Z2149,Z2149⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z6989 u30 30) u94 94) u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4536,Z7814,(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),Z5510,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2352 48),(R (R (R Z6524 u30 30) u94 94) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3251 127),(R Z7157 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4815,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,Z5712,Z1809,Z1809⟩,⟨(R u113 Z2576 113),(R Z6748 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,(R Z7280 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3756,Z7622,(R u1 Z195 1)⟩,⟨(R u86 Z1108 86),(R Z4978 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2002 u47 47),(R Z5992 u68 68),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2860,(R (R Z6868 u68 68) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u88 Z393 88),(R Z4092 u76 76),(R (R (R Z7714 u30 30) u94 94) u104 104),(R u88 Z393 88)⟩,⟨Z1317,Z5140,Z1317,Z1317⟩,⟨(R Z2212 u47 47),Z6232,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7046 u104 104),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z588,(R Z4656 u106 106),(R Z7837 u116 116),Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5544 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6588,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7176,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4846,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1827,Z5742,Z1827,Z1827⟩,⟨(R u20 Z2660 20),(R Z6769 u68 68),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3517,Z7330,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34659 ok34659)
