import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s34633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 101160975794212) (lf 57349)) (node (lf 57727112241189) (lf 954870335063883822) (lf 1098986069003206724) (lf 57727112241189)) (node (lf 44535120453641) (lf 7084369471799921393704) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 12819300408) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957189) (lf 3424585) (lf 7453313359374526644262) (lf 1140957189)) (node (lf 131403384971431) (lf 981890282822516800) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322785372643846045710) (lf 7896107278036934131756) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8389501035) (lf 1099008064269221996) (lf 8389501035) (lf 8389501035))) (node (node (lf 1286277) (lf 3441021) (lf 13288210502) (lf 1286277)) (node (lf 106115288719529) (lf 7895963147455695224848) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510330785989) (lf 954876376337989684) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306159701) (lf 127550328799240) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 221207) (lf 981874339434151964) (lf 8707746009480191049784) (lf 221207)) (node (lf 516155) (lf 8855211860285916020764) (lf 516155) (lf 516155)) (node (lf 761941) (lf 1080973870054113352) (lf 761941) (lf 761941)) (node (lf 8389615675) (lf 882782498684698636) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 1044942872669356068) (lf 7158066364012550996100)) (node (lf 15570763945) (lf 116559171977268) (lf 990900775847329862) (lf 15570763945)) (node (lf 127556839325892) (lf 7896107275837910876200) (lf 127556839325892) (lf 127556839325892)) (node (lf 66528037642281) (lf 860290894866645042) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774704907278172292) (lf 3293523) (lf 111062083518506) (lf 774704907278172292)) (node (lf 133602945163411) (lf 109962102538312) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523123217) (lf 963864886579478572) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211023) (lf 11140382728) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642887) (lf 774708755769425936) (lf 16375513168) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 963849490866274320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12618104419557713690646) (lf 9150449851752004452406) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1117027414004498644) (lf 76971182948364) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1826959) (lf 837761900606865448) (lf 7305793462074738245692) (lf 1826959)) (node (lf 1153027620231151800) (lf 837755300919853084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827023) (lf 105015708942344) (lf 1827023) (lf 1827023)) (node (lf 68726792364093) (lf 945832893065330700) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 127550328799268) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 954870335600754742) (lf 9003074068540780544074) (lf 6862972516324592599178)) (node (lf 1053962173196812426) (lf 9150666016837537234984) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789388457) (lf 105015977639996) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892968591) (lf 3162467) (lf 11946033202) (lf 13892968591)) (node (lf 11363716799950966136882) (lf 116561319788628) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 63228026200147) (lf 7822347324439237607470) (lf 63228026200147) (lf 63228026200147)) (node (lf 1974385) (lf 15838576648) (lf 1974385) (lf 1974385))) (node (node (lf 14698111123) (lf 954870333050617872) (lf 7231952437086679138354) (lf 14698111123)) (node (lf 1548349) (lf 7896107262643771342864) (lf 1548349) (lf 1548349)) (node (lf 66526426882121) (lf 954865383906115642) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880247) (lf 101164465455116) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 92367298781224) (lf 8707773033276978577468) (lf 303139)) (node (lf 125908377215173) (lf 954848891231698972) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 91264834125860) (lf 2105535) (lf 2105535)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 6936741474914936373286) (lf 5033271307)) (node (lf 11068532865973856010252) (lf 963872585778118714) (lf 1062977062656868440) (lf 11068532865973856010252)) (node (lf 6241787917) (lf 94566321913900) (lf 6241787917) (lf 6241787917)) (node (lf 7315742795) (lf 1062958376529264710) (lf 7315742795) (lf 7315742795))) (node (node (lf 10738606220) (lf 3195253) (lf 108864268189756) (lf 10738606220)) (node (lf 9076653869361651925158) (lf 6198808649475800924176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929188018558074372242) (lf 963872580610506804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 1098981670956531720) (lf 7986913395) (lf 7986913395))) (node (node (lf 14832345243) (lf 878297595318222876) (lf 990889780731052082) (lf 14832345243)) (node (lf 68723839311901) (lf 6346436651858344083484) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733373595) (lf 8855401031261475225664) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 828739303156154380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 56628540153895) (lf 1080958479508570156) (lf 7748524331441874059332) (lf 56628540153895)) (node (lf 113812943986823) (lf 783718697629237288) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852630117) (lf 12818513956) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 655396) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 103359462211620) (lf 1204357)) (node (lf 31338833158153) (lf 1116999921649516590) (lf 9002956971651933814852) (lf 31338833158153)) (node (lf 48933703852101) (lf 9150404808059149271080) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 13557555274) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020136461) (lf 3375437) (lf 8560136018197622521894) (lf 3020136461)) (node (lf 1071961176664260774) (lf 1116998271643877440) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 113813078204559) (lf 900814491796176940) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389500973) (lf 294920) (lf 8389500973) (lf 8389500973))) (node (node (lf 116558702723204) (lf 3383707) (lf 134153707094086) (lf 116558702723204)) (node (lf 136901614297257) (lf 774698304234946576) (lf 136901614297257) (lf 136901614297257)) (node (lf 14295916741) (lf 963886874261880884) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867093) (lf 127550328864776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319067) (lf 1116982328255512604) (lf 101160975990840) (lf 1319067)) (node (lf 1564859) (lf 7822203199355556839452) (lf 1564859) (lf 1564859)) (node (lf 761885) (lf 9150548947436481200212) (lf 761885) (lf 761885)) (node (lf 16846315707) (lf 7453376395475658784780) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 108857020432420) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 119857706909748) (lf 1062958370959065158) (lf 90068884478223274941366282)) (node (lf 15570903238) (lf 900812292772921384) (lf 15570903238) (lf 15570903238)) (node (lf 108807456308923179341512744) (lf 105015306551346) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973575) (lf 3473751) (lf 127554758180906) (lf 1140973575)) (node (lf 1089973376418857106) (lf 963883583041880142) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 663625) (lf 864786790262145070) (lf 663625) (lf 663625)) (node (lf 7449927727) (lf 1044926379994693640) (lf 7449927727) (lf 7449927727))) (node (node (lf 12349341846) (lf 107212047810576) (lf 134154512400466) (lf 12349341846)) (node (lf 138001394393267) (lf 7084369458605781860368) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804116164759) (lf 9150548930943806783542) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706416615636) (lf 1062926485121433612) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 4362346525) (lf 900812295390167080) (lf 882808886963765308) (lf 4362346525)) (node (lf 1597507) (lf 8043645193033766928412) (lf 1597507) (lf 1597507)) (node (lf 1585337443753328672) (lf 111063492804616) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 114852675792889672121417788) (lf 8707809035685718540300) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 891803995751956615) (lf 3424565) (lf 1062964968028782628) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 1080963977066709046) (lf 134148203937872) (lf 8633913991695749628042)) (node (lf 7315529803) (lf 7379481350381815316524) (lf 7315529803) (lf 7315529803)) (node (lf 136905372803273) (lf 1098983325056270396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 18143082815497) (lf 3342691) (lf 134152364916786) (lf 18143082815497)) (node (lf 65424633258023) (lf 1117010366271782998) (lf 65424633258023) (lf 65424633258023)) (node (lf 102158438020456222141603906) (lf 954858786836348974) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242064) (lf 97861903990792) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 8043618171440365453450) (lf 981891930814890000) (lf 7748461271151486107698) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 8855364976076177129488) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901705) (lf 7822320312737077985344) (lf 8120901705) (lf 8120901705)) (node (lf 9150697582724241866934) (lf 9395896332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368227) (lf 107213926858796) (lf 1098981670956695612) (lf 1368227)) (node (lf 1026930679425286276) (lf 774711498374479912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 1062972117002059788) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 1098969576328445988) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11476770955) (lf 3522881) (lf 107763280150566) (lf 11476770955)) (node (lf 130304812884109) (lf 1080966176089964602) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315431437) (lf 819749698503360556) (lf 7315431437) (lf 7315431437)) (node (lf 16040960235) (lf 12818514000) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570256915) (lf 3252619) (lf 12617187388) (lf 5570256915)) (node (lf 1515577) (lf 7084252365015470014480) (lf 1515577) (lf 1515577)) (node (lf 51133264076883) (lf 927847081589604404) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 1044942872669356040) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805813389) (lf 878301993364799516) (lf 1098976173398622258) (lf 10805813389)) (node (lf 68723570745373) (lf 7822176177757792567324) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029675162) (lf 981890280205271104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 7305757406889440149516) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 96218610196615) (lf 94568939749420) (lf 9002902928456405270596) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 783718702461075496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564517) (lf 134153237332004) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 15838576676) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 1062952873400696868) (lf 1204359)) (node (lf 10920940896786378440712) (lf 102265520603188) (lf 1098986069003272260) (lf 10920940896786378440712)) (node (lf 48933166948361) (lf 9150422822457658785832) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1826896) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3359055) (lf 1098969576328855590) (lf 86321394720901)) (node (lf 1466419) (lf 927851487487967304) (lf 1466419) (lf 1466419)) (node (lf 1071978770998050958) (lf 9150512896649229615148) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1080994218402152620) (lf 108856349065224) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5838921751) (lf 89619861889040) (lf 127556905664586) (lf 5838921751)) (node (lf 16711688377) (lf 7822194185559232315408) (lf 16711688377) (lf 16711688377)) (node (lf 16443482325) (lf 116556554731572) (lf 16443482325) (lf 16443482325)) (node (lf 68727329300565) (lf 1062977062656868360) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1826977) (lf 774711505823563816) (lf 1098979471933440056) (lf 1826977)) (node (lf 11806208975238779568160) (lf 900805692213329948) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389369885) (lf 1080980467123880020) (lf 8389369885) (lf 8389369885)) (node (lf 1130536563082215610) (lf 8707754992490189996044) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 1155205) (lf 3162411) (lf 1062958370958917668) (lf 1155205)) (node (lf 129204361732267) (lf 136352529055796) (lf 111056580640842) (lf 129204361732267)) (node (lf 7181295691) (lf 7896161319033439420456) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803303) (lf 882810542673657912) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956875) (lf 3318163) (lf 8707709972986590625834) (lf 9731956875)) (node (lf 64325255864371) (lf 1117005970372755534) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965201) (lf 95665833541678) (lf 7583965201) (lf 7583965201)) (node (lf 16175194319) (lf 11945787400) (lf 16175194319) (lf 16175194319))) (node (node (lf 6107144219) (lf 878304191582781456) (lf 16375513176) (lf 6107144219)) (node (lf 102816351084699) (lf 9150422809263519252496) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108007568553951382) (lf 7822284280641524072506) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 6936741460621285212172) (lf 8121147447) (lf 8121147447))) (node (node (lf 532513) (lf 963862690173468712) (lf 9002893916859104002108) (lf 532513)) (node (lf 680003) (lf 7822320292945868685340) (lf 680003) (lf 680003)) (node (lf 942183) (lf 120959097602056) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 1062926485121859596) (lf 1056879) (lf 1056879)))) (node (node (node (lf 40134926016521) (lf 3522871) (lf 129749620555812) (lf 40134926016521)) (node (lf 59926403964965) (lf 100066497888310) (lf 1099005860212703312) (lf 59926403964965)) (node (lf 5033730061) (lf 837764092583641132) (lf 5033730061) (lf 5033730061)) (node (lf 9150666052579048063176) (lf 945863686705791044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10035389081661512728588) (lf 3285391) (lf 12348686392) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 1080983770423492698) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410953392339) (lf 963870381587218484) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 891813885987192840) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10478020867438799962124) (lf 1116999919636250640) (lf 846774591849726002) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 8855391997673941401616) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398212635) (lf 900825486912454720) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528305946681) (lf 127552744914956) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 24741763391493) (lf 864785697394393132) (lf 1062952873400926268) (lf 24741763391493)) (node (lf 47834058006599) (lf 7379472340983537303592) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 105015306240036) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 93463857414180) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11476885643) (lf 3260741) (lf 120957419880486) (lf 11476885643)) (node (lf 1062952877763674252) (lf 107214866972730) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124497688330010636) (lf 837764097012875308) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16040943819) (lf 1062964973599031378) (lf 16040943819) (lf 16040943819))) (node (node (lf 1466515) (lf 3506553) (lf 134153036005436) (lf 1466515)) (node (lf 35737953558569) (lf 702640715028725776) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327672045651) (lf 1116998268757737524) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 108857557303304) (lf 16443662515) (lf 16443662515))) (node (node (lf 121508719763613) (lf 864780749122306076) (lf 846777890921480248) (lf 121508719763613)) (node (lf 106115557073053) (lf 756690507627036700) (lf 106115557073053) (lf 106115557073053)) (node (lf 761947) (lf 7822347338732888768584) (lf 761947) (lf 761947)) (node (lf 9445854497302812360888) (lf 846753701665669132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6715398561535624495238) (lf 837765199141748782) (lf 8117477227315245695044) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 900812289283096616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 860290894329774122) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 891810587452260388) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 107757508788260) (lf 1335435)) (node (lf 127555698237606) (lf 109962102112308) (lf 9003074065242245660740) (lf 127555698237606)) (node (lf 57730333745161) (lf 9150449844055423057960) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 14967079004) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 3490127) (lf 101166478721066) (lf 6346382602072256233604)) (node (lf 92487031301390908245950482) (lf 981894683016511560) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583965263) (lf 9150539918246993887276) (lf 7583965263) (lf 7583965263)) (node (lf 131957302001836) (lf 120952453365768) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1761431) (lf 734172510832263184) (lf 720976) (lf 1761431)) (node (lf 33539064487979) (lf 837748699420852240) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106587207) (lf 1117024657037197364) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676543674628493180980) (lf 846753699786424332) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1826971) (lf 92363473453096) (lf 8707854095871248138296) (lf 1826971)) (node (lf 11806492703664705568800) (lf 7379517370382741323804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 14832844956) (lf 12818087944) (lf 14832844956) (lf 14832844956)) (node (lf 70926889558109) (lf 909804096448970764) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 1062960569982205988) (lf 2617319431)) (node (lf 102816082649227) (lf 864791194952532022) (lf 9002956974950468698186) (lf 102816082649227)) (node (lf 129206509461643) (lf 8855401018067335692328) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835915945) (lf 1098983324787834936) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745222795) (lf 3473761) (lf 101167015591986) (lf 11745222795)) (node (lf 33538930286629) (lf 981901280086278228) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 7822284274044454305838) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 655368) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537361547) (lf 900827137522073616) (lf 129757942218856) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 9150449830861283524624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106603593) (lf 9150485882748046737466) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130791) (lf 765688907835981836) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 1116985077504344104) (lf 9002902924058358759484) (lf 1319057)) (node (lf 1728707) (lf 900805695703154716) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 105012755988492) (lf 1925349) (lf 1925349)) (node (lf 14093889000144529899582) (lf 765703198936973348) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 9740205152082650513412) (lf 3440955) (lf 1062977062656868388) (lf 9740205152082650513412)) (node (lf 33538124849165) (lf 900827140340645946) (lf 9003002015344788996178) (lf 33538124849165)) (node (lf 6241787973) (lf 954857684640104492) (lf 6241787973) (lf 6241787973)) (node (lf 9150666052579047833768) (lf 108864469598278) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87970662170764) (lf 3457393) (lf 127555697705016) (lf 87970662170764)) (node (lf 101717107859607) (lf 1117024662070427760) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410819158163) (lf 864793387331960884) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541484) (lf 103359462211592) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10478164998020038606860) (lf 878294296783290396) (lf 882803388868755506) (lf 10478164998020038606860)) (node (lf 35738221977629) (lf 981863891926204432) (lf 35738221977629) (lf 35738221977629)) (node (lf 12765696388745191309338) (lf 7896161332227578953792) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 113643749955258445950812216) (lf 6936777489418304241676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88255274414894044026257412) (lf 927836092177694764) (lf 9003002003250161090620) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 8043555127638289121320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 108864469516324) (lf 7315726437) (lf 7315726437)) (node (lf 1056893) (lf 12616957988) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1155085) (lf 3211591) (lf 6936777503711955402790) (lf 1155085)) (node (lf 61026049810471) (lf 927848738507571264) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139655) (lf 9150449846254446313516) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 1062970471157170268) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 3309947) (lf 120959433146436) (lf 14161436819)) (node (lf 66524816023605) (lf 7084306408210998558736) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327403610181) (lf 963880277192015924) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315699) (lf 1098987168514752520) (lf 16846315699) (lf 16846315699))) (node (node (lf 121508719730829) (lf 927848736091652124) (lf 7305793459875714990136) (lf 121508719730829)) (node (lf 864795044787617948) (lf 7379472334386467536924) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 68725718605909) (lf 9150539933640156676168) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410180968632) (lf 7305793435686459179020) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8486322024707295297670) (lf 900827139535339566) (lf 107758045757508) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 981877083783725096) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1044940128319766570) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 990889780730806308) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 990893079265738788) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 981880387217866798) (lf 945863679793578052) (lf 31338833174537)) (node (lf 57730333745223) (lf 7379517376979811090472) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 12819333180) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 3162443) (lf 8117396146029278461990) (lf 24740957921293)) (node (lf 131403384971407) (lf 981891934036115520) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920481182758551566) (lf 8043681230626878980140) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389533805) (lf 9395339272) (lf 8389533805) (lf 8389533805))) (node (node (lf 1745053) (lf 3506557) (lf 13288276038) (lf 1745053)) (node (lf 12953526455) (lf 8855193839290336739344) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206611) (lf 1080977167783411764) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306159669) (lf 129749620490248) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 221199) (lf 981891931620196380) (lf 891813886658396216) (lf 221199)) (node (lf 516151) (lf 9150359765465805717532) (lf 516151) (lf 516151)) (node (lf 8389369941) (lf 1117002667073142856) (lf 8389369941) (lf 8389369941)) (node (lf 8255135803) (lf 8117450174931155845132) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1062957271447273508) (lf 1089541)) (node (lf 1400875) (lf 116561319460916) (lf 1044943972181082182) (lf 1400875)) (node (lf 13490503876) (lf 8043681228427855724584) (lf 13490503876) (lf 13490503876)) (node (lf 62129453998121) (lf 882810542271004722) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774704907479523460) (lf 3424597) (lf 11409162282) (lf 774704907479523460)) (node (lf 837769598262853778) (lf 109964250021960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965263) (lf 1080958476891324460) (lf 7583965263) (lf 7583965263)) (node (lf 7584210991) (lf 828753594659684360) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429905047) (lf 878296495001272336) (lf 14093582418) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 1080943082922737680) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12618104419007622332438) (lf 864791192335286326) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136355885498596) (lf 945832893064970252) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 8191210140627507527822) (lf 878304193193394216) (lf 7453367414664683094076) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 7379562406379015110684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 5973352481) (lf 105015977410568) (lf 5973352481) (lf 5973352481)) (node (lf 114852675792889672658419804) (lf 76971720179724) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 129749620490276) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 963877534855512118) (lf 990907372917112912) (lf 8633913991695816810658)) (node (lf 8634058124478159274122) (lf 1080956277868068904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899593) (lf 990896933999181884) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842263877932630150) (lf 3195235) (lf 11946098738) (lf 7600842263877932630150)) (node (lf 1499191) (lf 981902379597906006) (lf 1499191) (lf 1499191)) (node (lf 50033483997203) (lf 7896161322331974303790) (lf 50033483997203) (lf 50033483997203)) (node (lf 62129722695761) (lf 16375513096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627467) (lf 963859940119330832) (lf 7305739413381651562546) (lf 12550627467)) (node (lf 35738222026805) (lf 8855337954478412857360) (lf 35738222026805) (lf 35738222026805)) (node (lf 5973385289) (lf 9150566947541339553850) (lf 5973385289) (lf 5973385289)) (node (lf 16577781975) (lf 103363488743436) (lf 16577781975) (lf 16577781975))) (node (node (lf 319523) (lf 107213659013160) (lf 9002920938456868274236) (lf 319523)) (node (lf 117111478853765) (lf 981870488995971100) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 909832137485139980) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 945847186716147748) (lf 2056439) (lf 2056439)))) (node (node (node (lf 5033517067) (lf 3440961) (lf 97867675353126) (lf 5033517067)) (node (lf 103915460059277) (lf 963877535123947578) (lf 1099008059235991640) (lf 103915460059277)) (node (lf 7315529741) (lf 7084369473998944649260) (lf 7315529741) (lf 7315529741)) (node (lf 7315742763) (lf 1098987173548294214) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3277173) (lf 111063291478076) (lf 1204243)) (node (lf 9076653869361651925142) (lf 6346382602065745772560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929206032956583854226) (lf 1116994970222805044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 891820483057057800) (lf 8255348851) (lf 8255348851))) (node (node (lf 103914386186381) (lf 89620667072540) (lf 1098976173398556722) (lf 103914386186381)) (node (lf 33538661785629) (lf 756690502795198492) (lf 33538661785629) (lf 33538661785629)) (node (lf 120410684874907) (lf 9150548936441364922432) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 8707691942095406694412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 56628540203047) (lf 1080971124496269356) (lf 891820484265033796) (lf 56628540203047)) (node (lf 127008023060679) (lf 7379481348182792060968) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 120959097602084) (lf 7315693637) (lf 7315693637)) (node (lf 1056881) (lf 720932) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 103359999082532) (lf 1335429)) (node (lf 57728185999397) (lf 95668451377198) (lf 990899676335767620) (lf 57728185999397)) (node (lf 57729796874309) (lf 7084387486198430908456) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 14966931530) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720907) (lf 3391821) (lf 9002857875967457067046) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 1116999922857476160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532684431) (lf 7822347323339725979692) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 101158828146696) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3473791) (lf 13556645962) (lf 1237015)) (node (lf 16711622839) (lf 6715389541134645952528) (lf 16711622839) (lf 16711622839)) (node (lf 16443416787) (lf 981901273039798324) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867061) (lf 129749620555784) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1319063) (lf 1116999920441557020) (lf 990893079265935416) (lf 1319063)) (node (lf 1564855) (lf 819740897712701468) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 963886876812034132) (lf 8389369885) (lf 8389369885)) (node (lf 16846250203) (lf 891789697402585100) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 945864778902454308) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 131952334995508) (lf 1098987168514900038) (lf 90068884532266470469812234)) (node (lf 15570903236) (lf 7822347321140702724136) (lf 15570903236) (lf 15570903236)) (node (lf 108807751456828358694338600) (lf 1044940128856637490) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3154255887) (lf 3359067) (lf 129753781469226) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 981897979403911246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436416017) (lf 954858784151732270) (lf 5436416017) (lf 5436416017)) (node (lf 7449731119) (lf 1062940778772611080) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 819744752043212816) (lf 14764703832) (lf 1269787)) (node (lf 103916399583387) (lf 9150404794865009737744) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116066455) (lf 9150666024534118629430) (lf 135804116066455) (lf 135804116066455)) (node (lf 136355885383892) (lf 6272640659568023879692) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 270365) (lf 900827139132686376) (lf 8117450201319434911804) (lf 270365)) (node (lf 565315) (lf 8855301932278463594524) (lf 565315) (lf 565315)) (node (lf 1585337443753263136) (lf 12818448392) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 114852675792886373586534460) (lf 9002956940865608237068) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 22541129293831) (lf 3359031) (lf 1098993765584617508) (lf 22541129293831)) (node (lf 1417261) (lf 1080971125167358006) (lf 1044956066809086032) (lf 1417261)) (node (lf 5436432397) (lf 7822203208151649861676) (lf 5436432397) (lf 5436432397)) (node (lf 136905372803241) (lf 891820491177246788) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361882121) (lf 3178857) (lf 103366441533496) (lf 44531361882121)) (node (lf 65424633258007) (lf 1117010368419266646) (lf 65424633258007) (lf 65424633258007)) (node (lf 102158438002440724053245970) (lf 837769590141796404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323209296) (lf 97862440861704) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1286173) (lf 1080953530431176720) (lf 828760193877082162) (lf 1286173)) (node (lf 33539064504365) (lf 9150512881256066826256) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 7896107289032050409536) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 115458116829196) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 819749701120606252) (lf 9002956967253887303740) (lf 1400995)) (node (lf 8412670170696942895236) (lf 6715389554328785485864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1098983321835044876) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 11408850980) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13624254603) (lf 3547567) (lf 108862791794726) (lf 13624254603)) (node (lf 103365704237196) (lf 1080971125435793466) (lf 103365704237196) (lf 103365704237196)) (node (lf 7315628045) (lf 7084387488397454164012) (lf 7315628045) (lf 7315628045)) (node (lf 16846266603) (lf 120959097602128) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570453523) (lf 3375481) (lf 120958896275516) (lf 5570453523)) (node (lf 35737953558581) (lf 7379400270195359711248) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972369477) (lf 954868679756480564) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 1062957271447273480) (lf 16577896691) (lf 16577896691))) (node (node (lf 12684894365) (lf 837759151358033948) (lf 9003001997752602951730) (lf 12684894365)) (node (lf 106115557187757) (lf 7895963154052764991516) (lf 106115557187757) (lf 106115557187757)) (node (lf 9224371956933029609626) (lf 9150666030031676768320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 7453331359479384997900) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100616656707719) (lf 107213927448620) (lf 909834882237677636) (lf 100616656707719)) (node (lf 7896134315035445444742) (lf 819747494782468136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778560549) (lf 12819152934) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 16375513124) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 1098981670956531748) (lf 1335431)) (node (lf 10920940896786378424328) (lf 107214866432052) (lf 8707854102468317904964) (lf 10920940896786378424328)) (node (lf 57729259970569) (lf 7379562412976084877352) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 14094426194) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3408207) (lf 8707854085975643488294) (lf 95117487743109)) (node (lf 32439284441139) (lf 954873085252239432) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998018190) (lf 927836089560449068) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1080994218402152620) (lf 5369004040) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237139) (lf 10939293748) (lf 129755928952906) (lf 1237139)) (node (lf 16711622825) (lf 8855211853688846254096) (lf 16711622825) (lf 16711622825)) (node (lf 16443416773) (lf 1117010363385823284) (lf 16443416773) (lf 16443416773)) (node (lf 68727329169461) (lf 1099005860212703240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269911) (lf 783718705078321192) (lf 1044936275599753272) (lf 1269911)) (node (lf 11806492703664705601592) (lf 963856087936040988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 121510733455517) (lf 1117009264142909524) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727732084829) (lf 9002902897670079692812) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 111056043720740) (lf 13221601413)) (node (lf 102815948431499) (lf 10939760692) (lf 990902974870585418) (lf 102815948431499)) (node (lf 99740291233317385788735498) (lf 8043735271623384268840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404873) (lf 105015709204536) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956871) (lf 3375457) (lf 882798990822244394) (lf 9731956871)) (node (lf 33538661834789) (lf 113260637421646) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965257) (lf 7822239238048180518958) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 12348489736) (lf 16175194287) (lf 16175194287))) (node (node (lf 6107127827) (lf 864780748316999696) (lf 127558113624156) (lf 6107127827)) (node (lf 138001260109995) (lf 7379562399781945344016) (lf 138001260109995) (lf 138001260109995)) (node (lf 1108007568553853078) (lf 8043645209526441345082) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986896951) (lf 7231889365801174908940) (lf 7986896951) (lf 7986896951))) (node (node (lf 1319069) (lf 963877533915988008) (lf 7453376421863937851452) (lf 1319069)) (node (lf 1614019) (lf 7896107269240841109532) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 127556167467016) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 1098955282677694476) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9740061023700435124228) (lf 3211577) (lf 134148203937828) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 107214598537270) (lf 990907372917162066) (lf 33538124898317)) (node (lf 7315628107) (lf 864785690750517292) (lf 7315628107) (lf 7315628107)) (node (lf 9150666052579048063144) (lf 1044942878508122180) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10035389081661512728584) (lf 3375473) (lf 115461069619256) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 1117012567442522202) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605092925651) (lf 1080963973643681844) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 1044936275599491080) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10478164982626875817996) (lf 89619862355984) (lf 846774592386596914) (lf 10478164982626875817996)) (node (lf 68723570860077) (lf 9150539902853831098384) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696388745191374922) (lf 8855365002464456196160) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 66527500640313) (lf 129751768203276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414894044227608610) (lf 878307491996762156) (lf 1098981670956761148) (lf 88255274414894044227608610)) (node (lf 43435608825863) (lf 7600833269868454576168) (lf 43435608825863) (lf 43435608825863)) (node (lf 1597603) (lf 105015708942372) (lf 1597603) (lf 1597603)) (node (lf 2105473) (lf 990885382684229668) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13624369291) (lf 3293509) (lf 127554489745446) (lf 13624369291)) (node (lf 1062952877763674252) (lf 900825489529700416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285802479628) (lf 7379562415175108132908) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943787) (lf 1098993770618060882) (lf 16040943787) (lf 16040943787))) (node (node (lf 1728659) (lf 3539321) (lf 111063828348996) (lf 1728659)) (node (lf 66524816023607) (lf 6346436645261274316816) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327135158341) (lf 105561438289972) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 990900775847247880) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861581) (lf 878307490923020316) (lf 8117414170323392626744) (lf 12684861581)) (node (lf 864795044787617948) (lf 774704901304713244) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8389369947) (lf 8855365006862502707272) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410315284664) (lf 8117414146134136815628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8486322024707362447522) (lf 864786796906020910) (lf 8707773037675025088580) (lf 8486322024707362447522)) (node (lf 1646665) (lf 927833887449972776) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 882810541734133802) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 97861903990820) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 3522845) (lf 945863679390810148) (lf 1597579)) (node (lf 15570641062) (lf 109964249595956) (lf 8707773038774536716358) (lf 15570641062)) (node (lf 99135754527527676485877828) (lf 864783495753891880) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 15570821224) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 3539279) (lf 103365502009386) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 1080973874818842696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465169) (lf 954857687324721196) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 127550328438792) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 878287698908119056) (lf 14764703824) (lf 12282159251)) (node (lf 32439015923739) (lf 864770297587728400) (lf 32439015923739) (lf 32439015923739)) (node (lf 65426915254343) (lf 136347764326452) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434676557187076642734132) (lf 882782497342259212) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237135) (lf 107213658423336) (lf 9003002001051137835064) (lf 1237135)) (node (lf 106115557171361) (lf 7084387479601361141788) (lf 106115557171361) (lf 106115557171361)) (node (lf 14832795804) (lf 105014769303560) (lf 14832795804) (lf 14832795804)) (node (lf 68727329366109) (lf 8117477196528920117260) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 115454224498724) (lf 4764803079)) (node (lf 129205167055019) (lf 900819991971561526) (lf 990902974870650954) (lf 129205167055019)) (node (lf 1053962173398212802) (lf 9150548923247225389096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 128108608430249) (lf 882810542942093372) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892706443) (lf 3490145) (lf 103366038880306) (lf 13892706443)) (node (lf 64325524332597) (lf 1080980469741125716) (lf 64325524332597) (lf 64325524332597)) (node (lf 50033618231379) (lf 9150449847353957941294) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 720904) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550643867) (lf 927831143100301328) (lf 134155988795496) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 864770301614358544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426882133) (lf 900822188377571386) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 7748398199865981878284) (lf 16712130775) (lf 16712130775))) (node (node (lf 1581217) (lf 1116999921246863400) (lf 909830484191166524) (lf 1581217)) (node (lf 1613893) (lf 7896134290838605381660) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 860280996711710732) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 11140382756) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9740205152083120300038) (lf 3506491) (lf 1099005860212703268) (lf 9740205152083120300038)) (node (lf 59927477723173) (lf 927843788759089210) (lf 9003074072938827055186) (lf 59927477723173)) (node (lf 7315529797) (lf 963864884029063212) (lf 7315529797) (lf 7315529797)) (node (lf 9150666052578913616040) (lf 945864786217418822) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731948684) (lf 3482023) (lf 129754720993336) (lf 9731948684)) (node (lf 135802102669479) (lf 131952335093872) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410953375891) (lf 900822184887795764) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541480) (lf 103359999082504) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10478164998020239958028) (lf 774708756574732316) (lf 8117459203021131530290) (lf 10478164998020239958028)) (node (lf 68723839311925) (lf 9150666003643397701648) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733439179) (lf 8855392024062220468288) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643491687329514818043960) (lf 7231952416195958210572) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368103) (lf 927848737165393964) (lf 9003056046445689634876) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8855211866882985787432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 111063492804644) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 13153894436) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 15944059559947) (lf 3260743) (lf 9002812839971183280166) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 954870336271843392) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028197556295) (lf 864785694777147436) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 1098999268176199772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1286291) (lf 3375485) (lf 127556503011396) (lf 1286291)) (node (lf 66524279119913) (lf 7379454313390888255504) (lf 66524279119913) (lf 66524279119913)) (node (lf 64327672045637) (lf 1080973869248479284) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 111056043720712) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615939724) (lf 954870333855924252) (lf 7453367412465659838520) (lf 8117414157133615939724)) (node (lf 103916332482716) (lf 7822194192156302082076) (lf 103916332482716) (lf 103916332482716)) (node (lf 8389369947) (lf 954873080487510088) (lf 8389369947) (lf 8389369947)) (node (lf 2056315) (lf 7453367388276404027404) (lf 2056315) (lf 2056315))) (node (node (lf 1384489) (lf 927837191689322542) (lf 990899676335702084) (lf 1384489)) (node (lf 40136939708425) (lf 1080956277062271016) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1062954526829281322) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 1098976173398310948) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 1106053) (lf 3293449) (lf 1044936275599491108) (lf 1106053)) (node (lf 57728185999399) (lf 1080959579020197934) (lf 8117513256112264724548) (lf 57728185999399)) (node (lf 48933166964745) (lf 7822239234749645635624) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 13154902084) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946296333) (lf 3293515) (lf 8560118003799113007142) (lf 1946296333)) (node (lf 131403384938639) (lf 1080969474624847936) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182758518798) (lf 8855337969871575646252) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727060930605) (lf 76971719622664) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1745029) (lf 3539325) (lf 120959567364166) (lf 1745029)) (node (lf 136902151184567) (lf 9150341744470226436112) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804051) (lf 1117005965339246644) (lf 14832804051) (lf 14832804051)) (node (lf 68727329415253) (lf 134148203872264) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 188431) (lf 1080953531236483100) (lf 909828285167910968) (lf 188431)) (node (lf 516143) (lf 774704906136551452) (lf 516143) (lf 516143)) (node (lf 6241820701) (lf 9150666037728258162766) (lf 6241820701) (lf 6241820701)) (node (lf 114248065300118170422165562) (lf 8707745985290935238668) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 872488965) (lf 3195173) (lf 1098986069003108388) (lf 872488965)) (node (lf 32438747504683) (lf 117658683621428) (lf 9002956972751445442630) (lf 32438747504683)) (node (lf 127556839325892) (lf 8855337967672552390696) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500509225) (lf 891817741525762098) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3359063) (lf 11409227818) (lf 1171471)) (node (lf 1089973376620322978) (lf 954876383787122766) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436465169) (lf 1116987273910353964) (lf 5436465169) (lf 5436465169)) (node (lf 7449960527) (lf 846767993437601800) (lf 7449960527) (lf 7449960527))) (node (node (lf 1515671) (lf 783715955024183312) (lf 127557442535506) (lf 1515671)) (node (lf 103916399648939) (lf 1116971880478572560) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804116164807) (lf 9150485880549023481910) (lf 135804116164807) (lf 135804116164807)) (node (lf 136355885498580) (lf 76971719819276) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1318945) (lf 864783498371137576) (lf 882808886426894396) (lf 1318945)) (node (lf 1153027620231151776) (lf 7600923335263932383260) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1585337443753328720) (lf 107764957872136) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 114852675792889672658419772) (lf 1062926485121794060) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355901063) (lf 3326259) (lf 134148203872292) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 981884785264377910) (lf 120952453791824) (lf 8633859947400709554314)) (node (lf 5436432453) (lf 1116985074887098408) (lf 5436432453) (lf 5436432453)) (node (lf 136904835899561) (lf 1044940129527726140) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3228003) (lf 127555295051826) (lf 1187857)) (node (lf 31339772796967) (lf 1080981569252753494) (lf 31339772796967) (lf 31339772796967)) (node (lf 63227623530515) (lf 8855392014166615818286) (lf 63227623530515) (lf 63227623530515)) (node (lf 13577380161132323242088) (lf 882803388063301640) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14698111115) (lf 963877532305375248) (lf 7453313365971596410930) (lf 14698111115)) (node (lf 35738222026797) (lf 9150485859658302554128) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901717) (lf 1116994970491748410) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 107761535320076) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 783720904101576748) (lf 990895278289190972) (lf 352291)) (node (lf 1026937276696404162) (lf 1116978477817331740) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892547) (lf 122604942393356) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 1044926379994693668) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597722763) (lf 3473729) (lf 101166210285606) (lf 9597722763)) (node (lf 130304812884139) (lf 981886984287633466) (lf 9003074078436385194076) (lf 130304812884139)) (node (lf 7315628101) (lf 7379517379178834346028) (lf 7315628101) (lf 7315628101)) (node (lf 8255266891) (lf 1062960575552520266) (lf 8255266891) (lf 8255266891))) (node (node (lf 3422740499) (lf 3309941) (lf 12617121852) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 702640710196887568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929206034056095482002) (lf 102262903357492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 107757508788232) (lf 7852679251) (lf 7852679251))) (node (node (lf 121506572230797) (lf 107212853116956) (lf 9002956961756329164850) (lf 121506572230797)) (node (lf 68723570810925) (lf 7084306414808068325404) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675210) (lf 963875881695756352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 9002839847275296391180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88859811120682653817520134) (lf 1116987276527599660) (lf 8560181070686570725444) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 7822203205952626606120) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 127556167467044) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 14764703780) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 990895278289027108) (lf 1597573)) (node (lf 57727112224777) (lf 100066497314868) (lf 1044942872669519940) (lf 57727112224777)) (node (lf 44535120437257) (lf 7379535391378320605224) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 655423) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 3457357) (lf 1044926379995037734) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 105564056027200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770998051014) (lf 7896134299634698403884) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057823917) (lf 103358119837704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691175955) (lf 3506559) (lf 13556711498) (lf 3691175955)) (node (lf 12953526441) (lf 7379472327789397770256) (lf 12953526441) (lf 12953526441)) (node (lf 134705007206597) (lf 1080980466318344244) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306044981) (lf 134148203937800) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1319055) (lf 89620667662364) (lf 1044936275599687736) (lf 1319055)) (node (lf 1564847) (lf 837755296490618908) (lf 1564847) (lf 1564847)) (node (lf 8389369941) (lf 8855419056655101018196) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 891789697939456012) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 108857557303332) (lf 4630618117)) (node (lf 102816082665643) (lf 131954482479156) (lf 9003002008747719229510) (lf 102816082665643)) (node (lf 1663051) (lf 8855364989270316662824) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 1062954527366152242) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5301739535) (lf 3391835) (lf 134151828045866) (lf 5301739535)) (node (lf 33538930286643) (lf 1080977171206242382) (lf 33538930286643) (lf 33538930286643)) (node (lf 925777) (lf 963865983540690990) (lf 925777) (lf 925777)) (node (lf 16175194347) (lf 1098969576328445960) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946378259) (lf 878301992559493136) (lf 15570108504) (lf 1946378259)) (node (lf 138001394393259) (lf 7084387473004291375120) (lf 138001394393259) (lf 138001394393259)) (node (lf 1108007568553951430) (lf 7379562422871689527354) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 91268860657676) (lf 2023543) (lf 2023543))) (node (node (lf 4362346513) (lf 927833893154439208) (lf 8560172059089269456956) (lf 4362346513)) (node (lf 581699) (lf 9150449837458353291292) (lf 581699) (lf 581699)) (node (lf 1585337443484827680) (lf 115461539381256) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1056891) (lf 990868890010189836) (lf 1056891) (lf 1056891)))) (node (node (node (lf 22541129293829) (lf 3424567) (lf 120952453791780) (lf 22541129293829)) (node (lf 33538124898341) (lf 1116992774085738550) (lf 1062970465587003472) (lf 33538124898341)) (node (lf 6241738821) (lf 7895990184446622285868) (lf 6241738821) (lf 6241738821)) (node (lf 132506789159081) (lf 107757508788287) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907356971112272592904) (lf 3211625) (lf 107764488110136) (lf 82209907356971112272592904)) (node (lf 93694038668630720082395158) (lf 117660831416406) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102158438020455122562727954) (lf 864791188308672564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132188991568) (lf 990889780730806280) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 33537051025421) (lf 1080971122617221136) (lf 8117396152626348228658) (lf 33537051025421)) (node (lf 33539064504349) (lf 927820696397660176) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398278219) (lf 8043681241621995257920) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 9395961868) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1466531) (lf 878301994438541356) (lf 990895278289256508) (lf 1466531)) (node (lf 1026937276495052932) (lf 6862963506918730334248) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 105014769303588) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 846770192460890148) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11476787339) (lf 3178821) (lf 11140726822) (lf 11476787339)) (node (lf 129754989961386) (lf 1116999922454822970) (lf 129754989961386) (lf 129754989961386)) (node (lf 12249124504285802479684) (lf 7379535393577343860780) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15906726091) (lf 129757338239056) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237139) (lf 3424633) (lf 127555966140476) (lf 1237139)) (node (lf 31339772813353) (lf 7895909104260166680592) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327403610195) (lf 963875879145439284) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 1098986069003108360) (lf 16846332147) (lf 16846332147))) (node (node (lf 14832378013) (lf 878304192388087836) (lf 7231970454783723536440) (lf 14832378013)) (node (lf 106115557187741) (lf 8855193845887406506012) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956382669815962) (lf 1080969472007602240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 846753701128798220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 100617059360903) (lf 95668450787374) (lf 7748542345840383574084) (lf 100617059360903)) (node (lf 8486430125394151096454) (lf 837761893560385576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 12819185706) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 828760191729549348) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 891820483057057828) (lf 1597575)) (node (lf 128105521160359) (lf 105564055535668) (lf 9003002007648207601732) (lf 128105521160359)) (node (lf 48933703852041) (lf 7822284270745919422504) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 1564760) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 3440975) (lf 8707908129171172032550) (lf 95118293082253)) (node (lf 30240126951443) (lf 963880282359513160) (lf 30240126951443) (lf 30240126951443)) (node (lf 8781650092016033906830) (lf 7896161321232462676012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957302050988) (lf 115454224138248) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1237127) (lf 102265520676922) (lf 134153975529546) (lf 1237127)) (node (lf 1116998273120780456) (lf 7822203192758487072784) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1098999269653364932) (lf 117656066375732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582389332) (lf 747674506507878412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269903) (lf 92362466721827) (lf 1062950674377670712) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1116978477548339228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 14832845012) (lf 1117012562677792858) (lf 14832845012) (lf 14832845012)) (node (lf 68727732084797) (lf 909804095912099852) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1613957) (lf 3309867) (lf 945866977925742628) (lf 1613957)) (node (lf 129205167038635) (lf 13087244340) (lf 1062960569982255178) (lf 129205167038635)) (node (lf 129207314800843) (lf 9150539916047970631720) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 990896933730746424) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745239183) (lf 3408225) (lf 1062942977796210730) (lf 11745239183)) (node (lf 64325524299827) (lf 113262784905294) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436416017) (lf 7822257252446690033710) (lf 5436416017) (lf 5436416017)) (node (lf 16040943823) (lf 12616957960) (lf 16040943823) (lf 16040943823))) (node (node (lf 6107389979) (lf 878307490117713936) (lf 129757136912476) (lf 6107389979)) (node (lf 138001260109979) (lf 7600923328666862616592) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076798001593970114710) (lf 9150449853951027707962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 7305676342096147333132) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805813393) (lf 981877088682983464) (lf 891816085681651772) (lf 10805813393)) (node (lf 1630403) (lf 8043681221830785957916) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 129755190755336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 8707854071681992327180) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9740205138888510980100) (lf 3359035) (lf 1062970465587003428) (lf 9740205138888510980100)) (node (lf 59927477723179) (lf 864793393975787578) (lf 1062964968028831826) (lf 59927477723179)) (node (lf 6241738765) (lf 900814488306352172) (lf 6241738765) (lf 6241738765)) (node (lf 8855486620552901755048) (lf 1062957277017636932) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10035389081661512712200) (lf 3408241) (lf 12348751928) (lf 10035389081661512712200)) (node (lf 101717107957927) (lf 119857707188314) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211795902611) (lf 1116992771199516724) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 882808885621522440) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10478164998020239958042) (lf 107212048400400) (lf 9002857882564526833714) (lf 10478164998020239958042)) (node (lf 68723570860061) (lf 9150548910053085855760) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765561280206010400794) (lf 9150512907644345892928) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 113643749955258445950943320) (lf 134149814779916) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88255274378863047984037892) (lf 900814494413422636) (lf 8560280145480326545468) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 7822194198753371848744) (lf 56630687899719) (lf 56630687899719)) (node (lf 8929278100447367282850) (lf 105015977410596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 11945787428) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13624500363) (lf 3342661) (lf 129753513033766) (lf 13624500363)) (node (lf 129754989961356) (lf 900827140743299136) (lf 129754989961356) (lf 129754989961356)) (node (lf 12249124504285802430476) (lf 7600923344060025405484) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846250187) (lf 127556167467096) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013723795) (lf 3187075) (lf 13153992772) (lf 12013723795)) (node (lf 66524279136297) (lf 756683905725431824) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133264076869) (lf 927851479636181044) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880243) (lf 1044943972181000200) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345229) (lf 900827138327379996) (lf 8560136028093227171896) (lf 14832345229)) (node (lf 105565801365676) (lf 6862963500321660567580) (lf 105565801365676) (lf 105565801365676)) (node (lf 6241869853) (lf 927851482723237960) (lf 6241869853) (lf 6241869853)) (node (lf 1121531563521933496) (lf 8707709956493916209164) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8486285992611741450374) (lf 878307492130979886) (lf 9002920942854914785348) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 954855485616848936) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 909832139498405930) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 945853783786012708) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 107758045659172) (lf 1335443)) (node (lf 127555698237606) (lf 113260637044788) (lf 9002920943954426413126) (lf 127555698237606)) (node (lf 99135754527527676485861384) (lf 7600959370658021179432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227497) (lf 15839256684) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 774698310208405636) (lf 3162451) (lf 107763548586026) (lf 774698310208405636)) (node (lf 102816619585683) (lf 1117002669690388552) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 8043744281021662281772) (lf 5436465225) (lf 5436465225)) (node (lf 7584211051) (lf 129749620129800) (lf 7584211051) (lf 7584211051))) (node (node (lf 14429642899) (lf 756694357259911184) (lf 15570108496) (lf 14429642899)) (node (lf 67623924949035) (lf 900799095143563280) (lf 67623924949035) (lf 67623924949035)) (node (lf 48934106488855) (lf 7379562420672666271798) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641320661) (lf 891789696731217932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1564823) (lf 819747502097350696) (lf 8707908139066776682552) (lf 1564823)) (node (lf 141300197728441) (lf 7379535384781250838556) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827035) (lf 1564680) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 8707773006888699510796) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 5906235428) (lf 4765048839)) (node (lf 129204361715851) (lf 900827140072210486) (lf 1062960569982320714) (lf 129204361715851)) (node (lf 981897982089117834) (lf 963862687556223016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803301) (lf 891817742196850748) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745222791) (lf 3514795) (lf 107764085456946) (lf 11745222791)) (node (lf 64325255864357) (lf 1080980471888609364) (lf 64325255864357) (lf 64325255864357)) (node (lf 63227757764691) (lf 864786794288775214) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040714415) (lf 14764703752) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698127515) (lf 927848735286345744) (lf 134156257230956) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 7600959357463881646096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973401673) (lf 927843786141843514) (lf 5973401673) (lf 5973401673)) (node (lf 16712130743) (lf 8117333081340843999244) (lf 16712130743) (lf 16712130743))) (node (node (lf 12953329809) (lf 92367298560035) (lf 7748542341442337062972) (lf 12953329809)) (node (lf 5704851525) (lf 8043735265026314502172) (lf 5704851525) (lf 5704851525)) (node (lf 1876163) (lf 12818939916) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 828753594659684388) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9740205152083120300036) (lf 3350935) (lf 1099008059235991588) (lf 9740205152083120300036)) (node (lf 59926403915789) (lf 927848738104918074) (lf 1062970465587003480) (lf 59926403915789)) (node (lf 5436383245) (lf 1080958476085526572) (lf 5436383245) (lf 5436383245)) (node (lf 1925227) (lf 108864469663814) (lf 1925227) (lf 1925227))) (node (node (lf 87970662170764) (lf 3506545) (lf 134152767569976) (lf 87970662170764)) (node (lf 135801968418983) (lf 131954482577520) (lf 135801968418983) (lf 135801968418983)) (node (lf 133605092909203) (lf 927843783054671924) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663525096) (lf 990895278289027080) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537361549) (lf 878296495806578716) (lf 9002902918560800620594) (lf 10537361549)) (node (lf 35738221912093) (lf 1080943083728535568) (lf 35738221912093) (lf 35738221912093)) (node (lf 138003542139091) (lf 9150539929242110165056) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 7453313345080875483148) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30239724216359) (lf 963864889196724268) (lf 7453376426261984362564) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 9150359772062875484200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 12818448420) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 13288128548) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1140957195) (lf 3293511) (lf 6936804525309719674918) (lf 1140957195)) (node (lf 11142328850567594819598) (lf 963875884313002048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 43435743043599) (lf 7600959372857044434988) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 1062977068226936936) (lf 1941613) (lf 1941613))) (node (node (lf 1745043) (lf 3391869) (lf 129755526299716) (lf 1745043)) (node (lf 66524816023593) (lf 7600815242275805528080) (lf 66524816023593) (lf 66524816023593)) (node (lf 12544200349672429731908) (lf 1117002666804314164) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9224480056519836713138) (lf 5906235400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 270363) (lf 963859940924637212) (lf 882806687403638840) (lf 270363)) (node (lf 105565801250972) (lf 7895981168451274506268) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241869853) (lf 9150548940839411433544) (lf 6241869853) (lf 6241869853)) (node (lf 8389615723) (lf 882782498147827724) (lf 8389615723) (lf 8389615723))) (node (node (lf 31338833174565) (lf 954858784151683107) (lf 1044942872669454404) (lf 31338833174565)) (node (lf 48933703852103) (lf 1116985074618105896) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 1098983323848310826) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 846777889042399268) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1138821) (lf 3326217) (lf 1098979471933243428) (lf 1138821)) (node (lf 57727112241161) (lf 1116988376039227438) (lf 8707809066472044118084) (lf 57727112241161)) (node (lf 57729259986953) (lf 7896026211044618059816) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 13289119814) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020038157) (lf 3342667) (lf 7453331373773036159014) (lf 3020038157)) (node (lf 855780147877691534) (lf 1080971125838446656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532717255) (lf 9150485875051465343020) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194605) (lf 91262015537160) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295474309) (lf 3359103) (lf 129755660517446) (lf 14295474309)) (node (lf 12416639145) (lf 756683910557270032) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 113258019799092) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867109) (lf 1098993765584617480) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10551816850932691550222) (lf 1080971123422527516) (lf 8707773031077955321912) (lf 10551816850932691550222)) (node (lf 1581247) (lf 7084333436405832597532) (lf 1581247) (lf 1581247)) (node (lf 1024093) (lf 1080977168588996686) (lf 1024093) (lf 1024093)) (node (lf 16846315739) (lf 9002893890470824935436) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 909835981346619428) (lf 2483101701)) (node (lf 58827831894059) (lf 117660831105076) (lf 1044943972181147718) (lf 58827831894059)) (node (lf 127556839325892) (lf 9150485872852442087464) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751488355205487820840) (lf 945860937054306354) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140973579) (lf 3424599) (lf 120957688315946) (lf 1140973579)) (node (lf 1089971177395601554) (lf 963883580894396494) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434513) (lf 837765192095268910) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 91264834125832) (lf 7449927759) (lf 7449927759))) (node (node (lf 1515681) (lf 89619861766160) (lf 129756465823826) (lf 1515681)) (node (lf 103916399648923) (lf 79173159125008) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 8855392018564662329398) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498644) (lf 990868890009763852) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2214830097) (lf 878307491728326696) (lf 7748515319844572790844) (lf 2214830097)) (node (lf 1153027620231119008) (lf 7896071240443822080028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585317652275527712) (lf 108864469516296) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 114852675792889672658288700) (lf 8117513225325939146764) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 1044950569250865188) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 981891933365026870) (lf 127550328864848) (lf 8633913990596238000266)) (node (lf 6241787979) (lf 783720896652492844) (lf 6241787979) (lf 6241787979)) (node (lf 128108474212521) (lf 1062954528037240892) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898505) (lf 3309923) (lf 129754318340146) (lf 44531361898505)) (node (lf 30239992635415) (lf 1080981571400237142) (lf 30239992635415) (lf 30239992635415)) (node (lf 63228026183699) (lf 9150539919346505515054) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577312605488510992464) (lf 891810587452260360) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698373275) (lf 981874338628845584) (lf 828760193340211250) (lf 14698373275)) (node (lf 35738222026781) (lf 900799098633388048) (lf 35738222026781) (lf 35738222026781)) (node (lf 66526426865737) (lf 7600959383852160712768) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577650871) (lf 111060070252556) (lf 16577650871) (lf 16577650871))) (node (node (lf 417827) (lf 94568939159596) (lf 1044938474622943292) (lf 417827)) (node (lf 954873085387358340) (lf 6420241649148895789096) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892515) (lf 1062954524816015372) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 1062940778772611108) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10403029131) (lf 3506497) (lf 103365233573926) (lf 10403029131)) (node (lf 130303739125901) (lf 981891933633462330) (lf 9003074085033454960744) (lf 130303739125901)) (node (lf 6241689613) (lf 9150404810258172526636) (lf 6241689613) (lf 6241689613)) (node (lf 7181262891) (lf 1098989372571549770) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570224147) (lf 3342709) (lf 115461338054716) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 6862891436130552741904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 900825483422728244) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 107758045659144) (lf 7852679219) (lf 7852679219))) (node (node (lf 121508719730843) (lf 819744752848519196) (lf 990889780731117618) (lf 121508719730843)) (node (lf 68723570810909) (lf 7379454319987958022172) (lf 68723570810909) (lf 68723570810909)) (node (lf 8191345281055680184474) (lf 8855419045659984740416) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 7231970430594467725324) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 100617059377319) (lf 1116999921515298860) (lf 8707755023276515573828) (lf 100617059377319)) (node (lf 118211393151111) (lf 9150368779262130241576) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 129755190755364) (lf 7852564549) (lf 7852564549)) (node (lf 1056833) (lf 15570108452) (lf 1056833) (lf 1056833))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 1044938474622779428) (lf 1138823)) (node (lf 57728185999369) (lf 107214597963828) (lf 1062957271447437380) (lf 57728185999369)) (node (lf 57730333745221) (lf 7896044225443127574568) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1564752) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 3490125) (lf 9002956955159259398182) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 107215269625920) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999912930287337614) (lf 8855364991469339918380) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 131957302051044) (lf 107756703219720) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3691175943) (lf 3539327) (lf 120959835799626) (lf 3691175943)) (node (lf 136902151184553) (lf 7600833256674315042832) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832804037) (lf 1117009263874179124) (lf 14832804037) (lf 14832804037)) (node (lf 66528305913909) (lf 1098999263142838280) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1564833) (lf 107212853706780) (lf 1062950674377605176) (lf 1564833)) (node (lf 1581121) (lf 864776894657495068) (lf 1581121) (lf 1581121)) (node (lf 68725718556701) (lf 9150666041026793046100) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 8117459182130410602508) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630814725) (lf 3424553) (lf 990900775847247908) (lf 4630814725)) (node (lf 96218878664843) (lf 136350381572148) (lf 945866977925791818) (lf 96218878664843)) (node (lf 6107553867) (lf 9150512894450206359592) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 1098983324385181746) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5301985295) (lf 3490139) (lf 8117414162626811232298) (lf 5301985295)) (node (lf 31339638579237) (lf 1080977173353726030) (lf 31339638579237) (lf 31339638579237)) (node (lf 663569) (lf 1116988373152989230) (lf 663569) (lf 663569)) (node (lf 16175194343) (lf 11408850952) (lf 16175194343) (lf 16175194343))) (node (node (lf 3959660571) (lf 837759150552727568) (lf 15838576728) (lf 3959660571)) (node (lf 138001394393243) (lf 7896044212248988041232) (lf 138001394393243) (lf 138001394393243)) (node (lf 999917328870719638) (lf 7600923351756606799930) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 93467883945996) (lf 8121147479) (lf 8121147479))) (node (node (lf 270353) (lf 954870334661230632) (lf 8707746011679214305340) (lf 270353)) (node (lf 614467) (lf 864776898684125212) (lf 614467) (lf 614467)) (node (lf 843877) (lf 12818513928) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 1044912086343942156) (lf 1056887) (lf 1056887)))) (node (node (node (lf 40133315338245) (lf 3506487) (lf 127550328864804) (lf 40133315338245)) (node (lf 24741897609229) (lf 1116999922186387510) (lf 1098999263142838352) (lf 24741897609229)) (node (lf 7315480645) (lf 819749693805723692) (lf 7315480645) (lf 7315480645)) (node (lf 136904835670185) (lf 945863679390810175) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389073414974177288) (lf 3309929) (lf 111063023042616) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 1080983768276009050) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102158438020456222074355730) (lf 900819985864507444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 882806686598234120) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51131384569869) (lf 1116982327450206224) (lf 9002839868166017318962) (lf 51131384569869)) (node (lf 68723570860085) (lf 7896161305839299887120) (lf 68723570860085) (lf 68723570860085)) (node (lf 67626206978123) (lf 9150485886046581620800) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 120955675049996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29140078370853) (lf 837764099630121004) (lf 1044938474623008828) (lf 29140078370853)) (node (lf 1630279) (lf 7084324435803647606824) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1564708) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 882798990016725028) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13624270987) (lf 3195205) (lf 11140792358) (lf 13624270987)) (node (lf 129753983303820) (lf 102265521143866) (lf 129753983303820) (lf 129753983303820)) (node (lf 12249052440094292082700) (lf 7896044227642150830124) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15906726059) (lf 1044950575089516626) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269907) (lf 3449251) (lf 129754989428796) (lf 1269907)) (node (lf 66524279136309) (lf 9150287701274697891856) (lf 66524279136309) (lf 66524279136309)) (node (lf 51132995625029) (lf 1080969471201902644) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 108857020432392) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506840682637) (lf 864776894657355804) (lf 846777890384609336) (lf 121506840682637)) (node (lf 103916399599773) (lf 9150341751067296202780) (lf 103916399599773) (lf 103916399599773)) (node (lf 1810525) (lf 1116998269026631744) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 7748479264659274694668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 127005875364007) (lf 819750800632234030) (lf 909834882774548548) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 864783491727261736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 860285396771553322) (lf 16443580645) (lf 16443580645)) (node (lf 141303889133760) (lf 846774590507466788) (lf 141303889133760) (lf 141303889133760))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 909834881834975268) (lf 1204363)) (node (lf 12349415590) (lf 107215269134388) (lf 8707908145663846449220) (lf 12349415590)) (node (lf 57729796874249) (lf 7896071247040891846696) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 14765514844) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3457359) (lf 9003056034351061729318) (lf 95118293049477)) (node (lf 63225878470707) (lf 963880284506996808) (lf 63225878470707) (lf 63225878470707)) (node (lf 663631) (lf 8855392013067104190508) (lf 663631) (lf 663631)) (node (lf 130307833233580) (lf 5905874952) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1499287) (lf 107215269134371) (lf 14093533264) (lf 1499287)) (node (lf 1531963) (lf 819734300642934800) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1117012562409111604) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 9395535884) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1564827) (lf 92369915904040) (lf 1098979471933505592) (lf 1564827)) (node (lf 11806492703664705601568) (lf 85770228891676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510666338460) (lf 105012755791880) (lf 121510666338460) (lf 121510666338460)) (node (lf 68727732019293) (lf 7748542315054057996300) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1105927) (lf 3326251) (lf 990902974870536228) (lf 1105927)) (node (lf 129204227498123) (lf 878304194132918326) (lf 8707809069770579001418) (lf 129204227498123)) (node (lf 120410416439435) (lf 954855488301465640) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915977) (lf 1044940129259290680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892722831) (lf 3440993) (lf 8707854088174666743850) (lf 13892722831)) (node (lf 64324987412517) (lf 963886881576763476) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 7379562416274619760686) (lf 7583965201) (lf 7583965201)) (node (lf 16040943791) (lf 13153894408) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537361555) (lf 900809545336029200) (lf 134155183489116) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 8855301925681393827856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973401685) (lf 864793391358541882) (lf 5973401685) (lf 5973401685)) (node (lf 16712130803) (lf 7453250294686092181516) (lf 16712130803) (lf 16712130803))) (node (node (lf 12953329821) (lf 1080956280485314600) (lf 8560181066288524214332) (lf 12953329821)) (node (lf 1663171) (lf 9150485866255372320796) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 134153237331976) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 9003074034455920082956) (lf 974959) (lf 974959)))) (node (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 1098999263142838308) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 878307492936286266) (lf 1098993765584666706) (lf 59926403964941)) (node (lf 7315480589) (lf 927836086473228332) (lf 7315480589) (lf 7315480589)) (node (lf 9150634525732254580904) (lf 1098986074036666436) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 87970662170764) (lf 3441009) (lf 120958627840056) (lf 87970662170764)) (node (lf 135802102669491) (lf 119859854671962) (lf 135802102669491) (lf 135802102669491)) (node (lf 133605361361107) (lf 100063880069172) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990184) (lf 891816085010481160) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85837127663781805736280076) (lf 756694358065217564) (lf 7305793456577180106802) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 963849493416689680) (lf 35738221977645) (lf 35738221977645)) (node (lf 12765696388745191374874) (lf 927847084676726848) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 113643749955258445950943288) (lf 6789203536828359393292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88255274414891845003001860) (lf 900827139401121836) (lf 8707854098070271393852) (lf 88255274414891845003001860)) (node (lf 47833655336967) (lf 7895981175048344272936) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876069) (lf 107764957872164) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 12348489764) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7453250302387237781643) (lf 3162439) (lf 134151559610406) (lf 7453250302387237781643)) (node (lf 1433647) (lf 927847087293972544) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8855301941074556616748) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 134153237332056) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 3219847) (lf 13154058308) (lf 12013756563)) (node (lf 35737953542185) (lf 6862945479326081286160) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327672078421) (lf 954873077803057204) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315731) (lf 1062958370958917640) (lf 16846315731) (lf 16846315731))) (node (node (lf 14832607389) (lf 927831143905607708) (lf 9002857885863061717048) (lf 14832607389)) (node (lf 105565801365660) (lf 7084324429206577840156) (lf 105565801365660) (lf 105565801365660)) (node (lf 6241869909) (lf 7896161336625625464904) (lf 6241869909) (lf 6241869909)) (node (lf 1153058410315186360) (lf 9002857861673805905932) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8486322021408760414342) (lf 900815593925050414) (lf 945863679390908484) (lf 8486322021408760414342)) (node (lf 48933166964805) (lf 963862685005807656) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 105014769680426) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 97862440861732) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 990899676335603748) (lf 1597587)) (node (lf 127555698237606) (lf 113262784528436) (lf 108857557385286) (lf 127555698237606)) (node (lf 128106595147973) (lf 7822320299542938452008) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 16376127604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774704907479523466) (lf 3277139) (lf 108863060230186) (lf 774704907479523466)) (node (lf 133603213631667) (lf 1117002671837872200) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434569) (lf 9150548925446248644652) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 134148203511816) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282159239) (lf 878294295977984016) (lf 15838576720) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 954842291477315600) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 65426781003847) (lf 8855301946572114755638) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 909804095509135372) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1564815) (lf 878301994170105896) (lf 9003074058645175894072) (lf 1564815)) (node (lf 869299194305118368) (lf 9150422815860589019164) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827031) (lf 105015306240008) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 9002920912068589207564) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 120952453726244) (lf 11208351879)) (node (lf 129205167022219) (lf 927841589735833654) (lf 8707854105766852788298) (lf 129205167022219)) (node (lf 1053955576127045770) (lf 981877086065737768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789388489) (lf 945860937725395004) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892706439) (lf 3539297) (lf 111062620389426) (lf 13892706439)) (node (lf 64325524299813) (lf 1117009268907638868) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834460741651) (lf 7822320302841473335342) (lf 47834460741651) (lf 47834460741651)) (node (lf 8855513644349823500462) (lf 15570108424) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12550627475) (lf 954852740864573456) (lf 6936804531906789441586) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 7822320286348798918672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901719) (lf 8855392020763685584954) (lf 8120901719) (lf 8120901719)) (node (lf 16577880279) (lf 97865930522636) (lf 16577880279) (lf 16577880279))) (node (node (lf 1335331) (lf 92369916493864) (lf 8117477222917199183932) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 8855392004271011168284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 860288693293219852) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 846767993437601828) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2885787659) (lf 3375425) (lf 93469628776486) (lf 2885787659)) (node (lf 59927477723149) (lf 954870335869190202) (lf 1098999263142838360) (lf 59927477723149)) (node (lf 7315628113) (lf 1116987273641361452) (lf 7315628113) (lf 7315628113)) (node (lf 8255283307) (lf 1044943978019749958) (lf 8255283307) (lf 8255283307))) (node (node (lf 10738606222) (lf 3539313) (lf 107764756545596) (lf 10738606222)) (node (lf 7010591510958326464662) (lf 136352529088632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8043744303020015894674) (lf 954865381221548084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 1044938474622779400) (lf 1990771) (lf 1990771))) (node (node (lf 12684861595) (lf 783715955829489692) (lf 97862441107506) (lf 12684861595)) (node (lf 68723839311917) (lf 1116971880747565072) (lf 68723839311917) (lf 68723839311917)) (node (lf 138003542139083) (lf 954868682440998976) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955257345633878072) (lf 828739302619283468) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 30239321546759) (lf 981879287706239020) (lf 891820483728162884) (lf 30239321546759)) (node (lf 118211393167559) (lf 774711503206318120) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258149) (lf 115461539381284) (lf 7047258149) (lf 7047258149)) (node (lf 1056889) (lf 13556596772) (lf 1056889) (lf 1056889)))) (node (node (node (lf 15944059559941) (lf 3342663) (lf 7231952430489609371686) (lf 15944059559941)) (node (lf 96218744414351) (lf 963877535526600768) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758551622) (lf 7822320301741961707564) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194667) (lf 1099005865245966440) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295474323) (lf 3416479) (lf 134153572876356) (lf 14295474323)) (node (lf 11511308765289750364200) (lf 7822176171160722800656) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12544308438262711230532) (lf 109959484866612) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2007157) (lf 120952453726216) (lf 2007157) (lf 2007157))) (node (node (lf 270351) (lf 963877533110681628) (lf 8117450199120411656248) (lf 270351)) (node (lf 532543) (lf 8043555121041219354652) (lf 532543) (lf 532543)) (node (lf 68725718605853) (lf 981894678251782216) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 7748515293456293724172) (lf 8389615707) (lf 8389615707))) (node (node (lf 22542605918217) (lf 954858784151855150) (lf 1062957271447371844) (lf 22542605918217)) (node (lf 57729796874311) (lf 92367298658344) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 12819251250) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 101160438923300) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p34633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4649a7536583520d1c9b1c12f02a94d862f68656a6bf06ac45f8155103721ac40d534d83624d322abc1350f0612ec2ab535d8c1e195a9adc6af0d5a17529acc38b022e0b7a9abc1ab0b0a1d563ef87330eaa4d5645b88ed91de23b29a9c1ab0b0a16a29a8c60f0ca53e7e22784691f3d138637d84e0a69f167c3a183e30a65138607c84e0a69b1f9c2d492df072d4d2e1db86790ba920de2e2801503ed0cee1c4833a8453198c02f85b50452232442e8836a69303cc27153478c2e184c3e84299838e0a629a2c25f1e2d4d0e1dc80f309c14d061dc84e0a67f17fc01d862b00b2233e46788059162201299ec11705c94cee884911508f2448299cc1c90c1e07ca99bc0ab04f90cf61c4833ca66b04ec0bd53338cf201d412353318faa1c2c3d3532f836a025406e428d871a0a32996c387036e0e7a995cf2f1e8609547a953298bba18aa992c28926471aec35b85d48457071402f822aa41b4c8c906840723c54c8e20983fb244d3ed699193251f06113c7da5325a6464c942268f84a64f104c2ee83bea64b114c991cf9d1f3611947bd53219d66032c7a0531f8f861eec3bb5213823214c28ffc3890dda1bc419f48e988aa114490948c587121bb4378833890e70714031822a907722c443948338312064c094482d8be61c8a406c61923fd1cce2a285a883cb12dc0d787e30d460e140558317116622e448488db103a20ec483880d11b24c7413e80d101a61b2436582230c0200e402f80250cc617641158835106622c447487fb118a20b400185b503ca043439981870f7204ac3bd833ca63b1a8c1c280ab04f54c6e3eb877f0d0615ec3d486c911fa23fc46a5319816a037298bc6a30d0a1b2298ac7db07294c4e3f184b70b554c460de83a4a4e302540479271007e008295ec5e1004e4af295bc5e50cc6071402f92b7045220c6418882281c31d943b687d081b703840c680daa04b40942f485e52431409681185e120494c3e7ed81ff20d10b461c182d0a61b200c43752db86fe4b6a985c3b5008203041f8530985aa47fa150c02102360a841715307a3f211a47d1530580d610f2981c85f2603242441d52ff8b56054c97ec8b525f723fc40a52f983764bde08c8128a5eb06f493fc0b501bd028e7f0906d03fe3ae204fc09f000e028a0fac1c903e948d6035843ea3ff072493f4f95a23e113c88543a7870e1fac18283a69efb3e548ff8f7d23d53e567ca8451089e3e927cad23508d23e52781c675087e10ec00c87870ba93bee7728f03089e3bea979c387074d4bc62f7876b0ca54bbe0c180d0a5db0ed40de80df008202dc1f852eb837a03827bec457089e3df2974c6a30d954b9e35181dd04f912462d080c109214b960358440a5c706c496d92e18b564b7e43388bb917a22ea96ec1bd01bd4b6e0d88398a5b300c40768020a5af045c0dd830302514b563c1813506414b4e1c4878d0d5a1f42968c03507914b3e37d80f9054d4b3605a92cb837a035a964c5df03ad181e303803d07b94b1e0dc8128a58b3fb4961c05725832094401c8f710054afe35986d8a57b070495dc2bf04b607623bcc1c1104621b446581d7077e1c3c31547758ef21ef43ba52b9841a3fb295bc1c1005609740ec52b5813205740b481a283ab1d1c09182e2805b00b40e2824f0bd60752959c6d10d9e1f42958c6f90f1e0aa2957c747024614c2956c7610ece1f42955c03307914aa635886d8a54f06340c5828d0f920b92952c6b305194a8e3ae884b121223aa950c06901314a6e1db929aa53f183c10a82d9008607da94ec1270dbb04940d146d78dae1efc36e529b8cf201d421f52918f1a0ce2076c0ef01da068a063c0c72521124635e849085170e34145529984aa3f4a938c15d02d2023c0d180ed0392026c010815d02d249c293cc1cd24f14a5e87c845321e54a562d08490a5274a140d1487d916221f2441c7b90d96241c48488d290ef23d444147f38fe621da446c8db111922161d98884a523009c7f0483191ea20c2947c45321f1227e08c81a28ff31fe444f48cd8bfe0f6a3fac7f5119916c631585b10e2921e63fa8878910b17dc28983cc850f0e3414347fd8ffa2212421c84311d220ca946c6010c554a2e45c928991b6203234cc11d0242008234ac6990b721a5208dc11f02360082943c59d016e02cc01084d90ad2159c33a843ea50b04540898020874b0e1c1d252838156034a940c6d90bda1b6a93fc04703ed30261b681b707490e5e1bf83968e5703c415347258e5616ec3924c0198020be417582f7181130066008d2105da3062600c2ef05f6300293ecf2f04ba42aa93dcf171fd2095c7e54b4f96a614fc5a7527981e21bc415351878316064c0bd517b8366045c0945155827204f42205007a00e461c234917aa00f115c22891809fff06340ca817a9fdf466c15f90029fdb07040ea4f779fda3fbc80342ad9ffe3ddc15682b91fe53dde8a882af20113d667ac8f19056e3dda7f7cfef20260abc8aa4fed9fda0aec15682b91ff549d693a82bb05723faa93bc7c10f7604ec19d4fef85620af47f7516f9fb20adc85d5007a2de3fb680382b5057e3fb2803d0070566453a93acfd7057e43728b7cffd227e0adc8bb5147895a12a45a1c4af16853ffe8a38fff056645ba939c03f24e3010c0d1526f80660f32936c031021149ae12f82551e5d49a612a825b1f95) (ReplayFast.packedGroup 6 0x16ac9d28c5f0fb206ac2c585ab116a4bec044815aa7fb4e5c0de84971a0a4fee05b80dea7f31e049fbc7d90b0e1a249fad39f0b554bbe9778156a7e7183c0fa53f18bea0f129f7c6b126d54fb609e856aa7d7060c3508482a7d318641f753e7832a03629f2c85d12054f460d593d0a7c71a8468253e1815a1a8436488dd113212141e78422a76b1e0448386a3044a234c9808855276a09ea9efc1470f1e15aa9eec3df09261b363e485328d8f1b343d886c6a7b706a49ecc7e5072d4f5e4078866a7ab02d414553d38fce0e5a9e8d31325fa055a9e7c0b527554f363f392e1072d4f2e0568482a7934a2406953c791b21b2a9e2d0f908ba3d3a9e1c06b01414f0622d8f44a77f055c97e85aaa77b1a841e88484a77721a446f53b9a1aa13e486653b78b0e346a9dac183064521ae43580d3195e0294056822d05161af468253b38d421b2a9d8c5ab275f22ec46e53ad816a08b49d5c6b305154ea635e828aa74f1aac13e53a5916a238c97d88b310aa0d041b58ce3025e1e0419181570f52088c03c867d04dd4e8e2f883c4a743034c9abd3570d95205e94488169a1f040c687539f8f524e7647188b4a7374a2c0695399840e3f9a9cbc4af16494e5686d90cd08d23d029c9c8c31165345e09e8d16a72306dc979538f8ff6207a9bec60d26ef17b43295373830e231a9b1c0d10d924d5e40888dea68b1ac4249533f8bce4df299ec5ed26a11b4e35886d2a66f0f7c299532791b21b22992c6b305114c5e07c86fb05514c5639a82d2a5ff00140088108a5c7238c3d552c98f4e17843d441e587120792938c03124e11de62f38778a50f02c494352b7871a4dca95ac031256908a60e2822885430e2c15052a78be61a3a2d8c5db0b611d562a28754a5070e2c99e4f03871a4c92487c407267d24360d592fe921707249bb49098a8a4d5a399c7df0e65241e3eb931691ff0dfc97148e988ae23a247ec029264d23e612d934491ef0e1499b48f586fe4c52477c25d256d236e3f686d8919b063c95348bd875a2332458c1c1259122be1db8f0287330dfc1cc427b870a09ea219c3af086521ae0d6928287bb0eb41ee42d387060b4a13ec38504f90b3e1c182ce859b0e0c166431f87020c7a0ebc1c103ad074e0e081d283b307040ec429b838e0a6a1cac37f07290e4e1bf839287230dfc1c844cb8762132a1ecc3ad07b10f6e1d683da89930ec426444cf8762133a40ec86b103921a6435886890a321ac428481190d620420c3c8bd030d206645e8818911f22f44474899917a226242ec8bd115d203e45e880e80072174001482b90ba20aa403c85d100d211642e88448ff722c43fd48a19162228246cc8db11b1225e46d8896907f236c41f48a391de228a424c8ef1091229e47788a6910323bc44048e391fe23f2456c8ff1159222e47f888a90af23fc42b48c39212230a3ffc9090ffd22ae48488aa914b242445248919212224242ac90910a9212e484884a91a32344471485391ee214a460c8f511811fc647a87f0913b23d444e47b992161ee2464c90f0f71231e48687b89187241c3dc478591f21e122dac8c30b69230646085b4904323242da481f918e16d20c3c81f030d207641081868fff20740c340038ffe000a3fdc7fb00051fde3fb80028fe31fc40014815835616ac45a88ff102a4d8a95dc1c10bc24aea9bac0350a1e0f32190c38106410c8e1c08322899b0ec4266537187664dd29b4c1b126d149be1d9926ea427167c909534b83964d2a9a4c3b926914c2630c9308a62706bc98952db8fce4b6a439c66710e54c161db9304a5cb0edc97252b1839a4ac296ac38125a948d61db92348c0f0eb430352d187664b42955c3b325554a961c692a4a5230e249484289871a0a22147c38d051d12562d084948483072c120424583960912121c1cb04850f2e1d983ca87930ecc1e445658b3a15921e3c3b3078d0f361d983cc878b0ecc1e24443876e110a21ec3b7087910ee1db843a8e570734395448f8b42123a246c5a10919124e2d0849285c30e2c17042e587160b92173c38b05cd0cfe1c4833e86730e2419c433787120cda0fbc1c903ed07ce0e481f283f307240fc42478396091a151c1cd05450a9e0e682a689cb0ee427244df8772137a0f8c1c903e10fbe1da83ee8a6b167c29a45338b3e14ca298c59f0a610b7e1c582de85c70e2c1714c0987123022155c1cd05550a960e682a4855307341544249839609221f8c3b507e10fb61da83ec87d30ed41f443eb876a0faa21fc3b7087d11061db844089c70ee4271452d8b3e14b2297c59f0a5d0e861c383a087470e1c1d1439f870e0e7a2b6c59d0ad915a62ce85688acf16742b3456b8b3a15aa8aac3b722a94dae1da9370a6670c2c9b5483783964cca2e9c5d3106d4abe2cf92aea59f073496741d58716075294fc1c9253d4e3601a8884a71717bc39153898d661b6a689c0df007e07d266ac10b022e046466a8d130e6a0b4a9c3c0f3021106860d087d0a70b17bc32985c30e4520be477882e909b23bc4265383807e068a9c0c6b30da94dfe0dc80dea6fb1c5c1df883b11c94dee0db83a4a6f306ec1d25377807e4dbc0fa53758bea0f329b9c7d1050a068a9b8c0470c320fc29b7c0bd017200821dfc3ab077d4db62e2801503e94dae1c5873d022e0b8a9b4c7e70b5113861dc84e0a6cf0e3405a92a4a69f)) (q (ReplayFast.packedGroup 6 0x203c40c92eea98702140d384af297d530605681a7094a52fea2894bda5160342a5dc22d06792ff63f181af17f952e605e81ed051952de07e8105004152d62688530a95752ac0a082a2a92f1af4a4b54b3850e066c17354aba59e52ac15254b18cee091aa57c77f0f51517ea2f8154a95b0adc76154ab8df215a2a54c7c325620b8aa53c89711715296149832090a3044442854a381e20a8aa50c1230a6516a62d4949fa73a1e9a428c3810e6a0a4c168885111914fd63ec93f4a93b4dbc146549b87720edc2b35499852642eaa4bc0c10519525639a82d0a927124441b8cf0912b04a408292848a43148444a4d438f021dfc6a1547786024bcc3de87bf276d51869cb8156a8bf206442d5405825e1e04a028156a8b71a1425b87d926264e7c993c8b90f6a4c9a950c0312541515e0188098902b162c40a5453845e0a2aa27c119266d4ff642e885aa7c71fd42da53a983ce0a2414387c927514ede0f3828d2753066c17252e989a24aba68dc1dd05da419268cc36b25d133c606093a899ab1fd44374c5f80664dc25cac78d046a0cf2592c38928ed28c69ce85a88fa7065406f40dd8fa64ff406e47d3964a12bc06ec0dd21ca2e5462f87d3146233c23e9cb9518be03743e9948f1a36335468c4b95972a512c3e95293837249fa7cad28502513a9e7ca90f4972b2e5468d81ab0fa60374872836119e2523ca2b8d189a2f0f842494d0f9e023a4c1008ea69a0b06cc0bd48ad915a22d267ec39702ae338e40c886690d702b406847d381ba1f4c678886b18be28c48724cafa8620efa5fec6a1015a4d8a517d11f04b63f82435c7d3164a345c435808f012e01e40d78a2f276e446a435c0dd21ca33c44358caf2526338c1a48d1a90d73d240d7945f1a3233c43f380dd21ca346c1a48ce30b0e446c2d588ff116622e41748891251221ac67e8bfd04123f8267ecf4901ba09d434693e301564dd487a845128f2341435886db0c9a33f41de8d0ea7c71b441104d17972a1f4c67880dd28b643923e9cb2501ba513ca3a8d1b1a321f4c62f8cd58d0a1a5488f47d381ba06dc1d287bf0fa651d468c8d1b035e518465792e919c6335403c8683223e4f8c133828a99ab346c68b931311722364341911f0d921a8468284910cda3352a27d44f01ba516468c544fa8a62c92974d2e9045a0e940c4818d289d514ea298b94a92307b414e8020a91f1fb4988548d84460c8e0978322826f04dc09c8020a8af1f8c2c485ab116a22e447188d9037a03741d28d1b0f7e1a0c36487b50d421a8c3d48d05195e0d541b480b728ad522e08c853286470d541915489915a224aa43c8d30d91521630d8426a9071a5487754818fb60d249eb547f9e9e3d142268f46a7c7029406093e326c54a4e116826a94630d7c68d4a2f99e21f9c5188a2f0ade05940b785ab11724a240689455014a02b46578d05071a1684949547d8e7e1f42a3dc42f28f31aac24154778f120cec37ac6f50fa151d60db94738fda0e9213dc6ab04f551c60db9334a8df18ac8aac7f5104933561c080c10d7a0a341c680dd0b0e1a0c3c09313273e22dc1a4884d19e24cb418682e9036e076c2d0830319aa20340d19155092951b643388bb0b5951aea35846708aa43caa35d0f908a2443aa34c6770491519e3c6833ca8bf518467887e30d4601e4a2f8c5f28ce1b2446988df260221a498e825327a5519e12f825727a64c0c98e545f8fc60374a2f93130b02343aa32c1b3025151863f18d1b28c201e4a31c68328b9518668d81b70fc6037468b93131172517c46c890718bd345e06e856f0ae6345c0bd545f8d4622cc45c930111b24c7436482230cfa09c2a2ec0ab0d464d8aa2dc3611a3551663f69378a833069ca2883552831515e62f940919c5515605580d0a8a7346c2c493131172236494488b525f61f8c0428683034e4bbc06886c906d20d5405280ab0d36317c6719409195d51462c587d90b554ba611687bb0f7e0cf40ca940881a722e446c928911664c0405586a325d223dc10380d2a89f50243e2833c86471e04191544d8cde090aa25c09501b5227e2cf889ea80706c4a0154498fb65112a23c7ed0db551161cb94438f5251064718860a87f06b404393d6a87b040407d8020a87708941915437812a50da290c8a70a4150e6341911ea79b06c49e65437816a505a9cfc7e3273e4c4aa1ac287051a1adc123543383064f5aa18c82b10e920269808808a85f1e0c2178558a85b024c06d542b815e1212a12c58b284950a63f69406a84f1e3c2b654078376501a096c12d02a950960d584b701064c4c9e888b903064a24068540da81a1b5aa11c68d0ba95086049808d0041507e2b6856b09a2166aa0ec53d07a2506e39a81110a415066097858b035622d497d808502ad505e0dc80d6a82b12dc9e65413822e0b8a9e5c6a12795504605593d6a81f00c404d53d7872e4f5c068540d84d2036aa05c0b301bd5026116828aa7cb1a0c3eb859102621dfc21787a927ca1562a03c30d25e550163d493979036241279cc25d1e7103769cb80dd19e206c468d94038682161c9e65401826a15629cbd39727fb125c68293a5816e4dfa06ecd1b27fa4e9406e8587223503761b68ce30f020dc462f81b7068205e406e8b2527ff06bc9fb40dd99c6317c96680dd195e02c4112824121454e961a08d1b27fa2e540d587d90b16) (q (ReplayFast.packedGroup 6 0x9c203803b07120e1c273865d005a11a46e388b11fda0acc12582511be255746dd4dc7880e00ecac0402d804e101c01d8dfb2b020e241c388b11fda00b4159824b1b8e55747234661804e101c01d95788cbb17fc1d681c707120e2c1c686611b8639942288dc72a9601a412582491fda19742e085c9104607e43f988c100220f743748517268239c26e1c389071a243e33c807504911986234844f0cc201a403a8dc28cc30e241c682490cf238221e0c389071a395c7318de91d0200bc20983c11bfa11a42278dcb1cce01acaab45d790ea100e4038058878300ecaca41d39bd655d41c4838b071a56142db85d70b7216ec2f885f70bea07cc0fc81fb006e003c00882490556074c20183f3078219847318e7f1c5e37a47408dfd075a17fc0e380270cc609447f688230fe623041ee86e90a2e4d04739466187e60e241c582ab071a09243308e251ba238ac6f78e2d075a17fc0e080270cc609447f688230fe623041ee86e51c4d19861f9838907160aac0ce87cb038e1b9c3308533268237d4487958d09da396a487c74d07120e3412485ff121e18ac6e68667119537d63738e5f1bca39bc01382b70a3213b407581d7099755ec26546619cba39d41d686e7038e0fcc1c4838d049217fc6fc87f31182199c45e8dfb08ee198421f8df49bf3208c6f08df7804e0adc45846678bfe0eb433344039bd655d4ac285d70be217dc2fa838d071616dc0f981fb03f20e242dc800f049216ec00882ab03a600dc00283c7080639d472e8389071a09246fb8de1080e009c73b81c50bfe0eb46fc8e29056e22c441186678fe6230445e86670cc611dc21f8e649bf31b9c71441d39b6e36d46d38db31b32366c6cf8663075a17fc0e082510dce0adc460882303a5100e1c4838d049207ecaba8df91b6e36d46d38db31b32366c6cf8663075a17fc201874d03821b9c9f1862a9bf355d43e5819d0a66139c1c4838d049207ecac684052b1e37e43a68e1e9bf3379473e8df9004e56561289593ab023fb2ac8c80500b1563e20287c10f961dbc6be85192b1e1424737558f921e14246ef490f804e243aac6ce5f1bb2389473180270dce0adc3a687172a7622c2ac2d58d2b0a37aaac6cdeb2b1306740c7838b071a562499c558b800a0f32ac4c2150251561e2e182aaab0b55d421492d090f71fe443d546f8bbe51bc45855838bd20adc0eb5581a5820162abfd2c11fd955f60578186aaef208c3f988bc80bf017c07595771fd955ee4508828aaf3200402c4e278a2e4d0471355778ff620a2abac38b071a38e630c804703f138ce7198e391cee1d3c73a4e398ea61d4473f4e339c6638dc3a68e38aae719243b7557187160e3421d843d2adf1704ab6c00f03f14b9633692e4aad7003c04d55698be24dd2ab3c17906f1558e2fb9562aacb1bbc39055638a1a49baab0c389071603e437d82aaaabf19b4347554b87120e34aa5544d87120e34a26555d82e60dcaaadc6f1054955661a38ce4aaaf19e412455558bde1c9aaa9c17524d955463778728aa9f2e3c5c68349172d55363a680dcaa9701a41205549880e17fc01d83dcaa8f1f043e58776a6530fe42ff9328aa8b18341f755438dd203ac265554182060ddaa9fc1d92a7b1c5ca9dc8d1104d54e6a988314aa6f1b9c38b5535833a063c09455338dde4d22a98c7c10f961dbaa97c6a30d9154b61ad88f4aa570e043c088c2aa5354a4673834919b554a61a7835b1a59549e1a481110e6a0a4c17582d111ea212c42f55258fca4f5e0d693d6aa472e4467f835519b550c6a188fecaa43072c0e48288aa3f1fa432586d48deb1be437a42cf8e620a4c17782ceaa3b1e043d4545380424dbca29551b810a069c0ab55198cde1a3aa3cc0af28f1545e1b38d36a93f1ef43e486d4915322ec42e85ab02fa1562452c5730efe1f640d5945106ce527a44bc0ad1152229444b88b3090a1ec4a7f551583760e7aa89c40f2651544601382090bd20af4a87c0592582075aa86c1470f1e15a22d4c7d90b51542e05880b30041542609787810641541e3a282e6aa0b1f642b985aaaa0715c42178497246554061b883a490d706bc252886aa9ff06bc25a85ac85a71cd408882d2a9df0c3ca7754fd851a50d43df8c08a9f7162c0ab54f98b1630daa7bc2091fcd53d62c59404a9e717ac1df54f1a73a1eaaa77c7eb25e550161aa9404a9db3acc86c820d1fad53ae34c8532a5b301a40e592d8a4cf539c93394e90ea63d4412e8fe6a9d33d0412e8fd6a4cf44e43a990daa33b53a48ce875124cd53a63a68753233d1d563848754a76718849d954e79fc644bc12e8f4ca9cb048c29a54e38efe4fd2a70c72f0eb148fe7da88e923e211a491f54dfa47a3ec4228920e9787161c2c4857117855376268852c9783161c2c485811781536e002800f01412d2e2578497169553661c4813b0345345e05f86b11a2d535e09d833c9b0b1eec3c4878d250217525add4d716b612946c254d7896e128c5a554d58d7a030424954d3849e373aa68c24f1d11533e7ec8f43049e426aa66c41f043552560889494a997528c7bb54c980d25312a63c1b527f553163378244a7a706c49e94b3d892e12bc2548b3ca90f0bac595531d835a4c743f2930110be0e62993c5910d061f5c0d584ad28a24c9c9fa5463834e1f5c04294628cb7230ca4346598cb216dc32d52ef834e) (ReplayFast.packedGroup 6 0xe241c3956683bf070c0ef81e1271d378e0d48cfc899b03ac37484cc9bc317cc3944ddf8cda1a5a6edc34918a537662f9955091e721a44794845908a20826ebc67d04d937460d694809b9b003c04e4dcb8012005c04d4dc783fe075a6e1c02d03fe36726e0c3890716528a6dfc02d03b6085a6ddc5c9054936e612e8fec9b6b101c6fa4db380ae233c3144daf8bfe18a26d2cda51cba105472c4da588021014734402d9bd656240164d9b805e00a46cc4d9782e60282402c2bd03ad1de601483bf261a015a380c27504d619bc124467f90fa207a32ec5c10d2d074e1c4838b071a090cab78240805b074c016865d0bbe17746eb465d9ca617ac6f2402d83a600b46f545f98b821a3a1eec5c90d1d0f06336923480bf17cc390402d805a017c3e087cb078217e432e877707ba375a32ec05f01ba375c6f283dd1ba61d4c6f045f99bca37a4a9880dd0e9a37821e0c02d00be55d43e087cb0cba0f0472f8e630ede55d406e874d1cb90f061c5838d070e17e433f8e7f2a620f040fd81f1062a00dc6d98e3707f654421e0c02f03ae20a441d83c1077e13e473a467f8f821f2c33f876f07f200bc1c5838701ba0c540fd81d7105220146fa8db70e9a36ba33fc7c10f961dc471980dc8cbb00b402f95750ef2197433f83fb0e0206743e58533084e39d467c85190cc239ba380c3fb007600bc106950e8cff00bc1d585f300be55d472f820d03ae20a441d88fd09ce36d42f9838b071a1ca411085c303e51976aba8db31b4e1bfc3bc867f2aea0e241c5838d07f219740fd870103e207cc00785c10492109c6cd831919b519761fc802f0cba075a3bcd5751c9617e67298da5041a009c20385d78076543a0e0c5c90e45017eaba8389070e378c2eb8e4b1bae388c2fc83ad03820acc1578e571c761c0471885f31b2e0ddc1ba8da50a1605cc1258265004e00ec7288dc100be37ca2ebc5d71b9d0f762f983dc8cc31bbc079850b26810f766f095751bb2366401d80291bca0fe42ff8db51b2e21b428587f31bbe14641ee45d787120e1c01786610cfe0acc15787010ef217cc2eb8375049609a47f68829107636e4aba8db31b4e36841fc8d9709ce0efa6dcc389070e0ddc0bb8db51c6a119c6df4db5aaea365c27383bf082248326cbc38b071a1ca439285c3062607ca2ebc02f2aea391471e83f91c82368c2eb83bf09ce13ac39486ef1c7d1de61c483871c920ddc0bb81731cf6119c6e5470187160e340fd81f30b6e170c3808e7f041a36da380c389070e1c0472295410e511c061068d9c8cff378caba8e2f1b7638ac33f820d1b3d19fe380802f0cfe3fb2380c389070e092ca268def049a0dd4710467f87f21976414882510761fd41df932909ce1d2c39241c587160e1ca9c402d805a07146f185f90cba379415b8e2a8cbb378c37f957507160e1c3308dd91bce374437382b11ba6366432e81fb2a7119866f182b71bfd17e66eb82b71c450716702802d038a371c70d85f91bce36d401783f90bfe1b9c0e383ab0076083433085d70fe623041df83db09f613cc23b84311cf239c4732855b2ae117e670d83f90bfe1b9c0e383ab07120e2c1c685f91b3200ec32e81fb03e207cc00785c104923734331844f103e376c43e8d97087d19762ff81c70756113c6ed8dc31b9a198c32e881e8bf31b9c1c4838b071a19fc0fd820d03e207cc2fc800f0b82198c1248d9a838b00b4aba81c51cbe3794715802f2ac21c0473781fb09e6075c414883b07820efa0e2c3ab2aea07146ec8e251cc2070401795610e02396c0fd86e509e6075c4118829104e20ec46888fd0e3236e434088c0838b0fe46ff95610e0207ec0e28de71ce200bc2798667995e075a0e2c70103f655841c4838b071a19fc6ef86e509e607140fc85c3054907161fc83ab07120e2c1c68037001e00441558d990b9223f4124886d1b9a0714333470187120e2c1c681f103e60044ac3467f805e07041fc85ff0756075c3bc8829104a20ec3fa83bf265218a4380867f118100b60168df09beb00ec02c4df19bfe378e1c4838b071a0a9415185c3002207e26ddc38907163894aad8e62805b00b470d4da980d209226cbc47707b50f061fb8e74805b00b41e08da51b6a113c6d48dc31b2e198c6cd4d97889e36a42fc86df0dd20e2c1c68d9703f607c40f9800f0b8236b4220855b08ca36c26cbcdc3005e55d41c5838d1b4e366c6d683f904a23fb4414883b077e119423484e71b6236ec6cb45f9889e00bc1d58db9038e0e242da882110f220ac6f181fb1fda092c12885f9106e366a6f1d57507160e340f881f3006e003c2e08da71b5210fc1fc8477117936e6aba85ff1b4d17e63e383890f9e0e2c1c6824b0bf2170433d81f9001e09022fcc389071a092c12882431bd90f066cc802d838e55d41c4838b071a00b40fd820d03e207cc6eb8dd91bd2379c01b800f0b82170c2fc83ab082609246e68663089e376c21f8477117a21e46dc85b4805b55d41e0802d1b8f55d4703402d805a375c6f3844f1bb617fc1d681c71b863734331865d103e1b7c6dcc6e91bbe0e2c1c6846508d2378c6dc85031b77156c03584e3088200442e081f88cbb00a4203803b2b2100b6203803b004e00b472a958107120e1c4588fed0566092c71d837304ba05cc6e045d7804e101c01d85d6805b009c203803b075a00b42eb88fc805b)))) (q (q (ReplayFast.packedGroup 6 0x340c2528b2296532ca41778b1aac3705e41be56199606128c57e5617892e30b2b0ac04303ed57e62f795f882c7019c0b1561380d6027281cd31705cd3ca68118f2908a240e2b08c7312c1f1f7caf0560d828e0cfab05c6891b01576eaed90392046113482a5609808e07d2a36c04328d92d2624b8b48ac0f12946a95605872a23cc3ae4e458e1639142d654338e1650cab01c7310e6521463c08850ac030a4cad655ff8f7e1f243bb55fd8faa1c2c3ac55fba53e068a738c0051ce157ceaf98c6705d631e2afcc7730cb1058e0b18098abef0c341888658a8db0b640fb4e978d063222747ce9728da3a3c1fb8e90a8db10142089014a05b115c241501d836251b274bce97203a0fec81655f597a62f441e88bd6abe70bbc17c8c62abe306c4af055ef822e4b1aaf6c19b01ad57ae9b492df2b8951b63f3946d2b89015e4678056abd306f497955e78e9e498a62ccc5919361c2c64c55e582f2027aaf1c7bf0f921dbaaf0c5492bbf39f42d655dd8e621d72aedd5db203e114c80b55db889e119481b55d9894a323a9aad3550b5931de63b868318f5575e2518c74abab02d41434c7197be0d6c5e44c6b98d60d6c1a18c7098d731ac1a78c7aaba702d40da80deaba3574480b84571e355746234844f1e3d573e034809cab9b05d46f554e380c2071a920c7130e1e32927dbd219248211447db528798360da45b25271839249c2266c195250d014e0138052838f071c2665453aa42514a6c2c7c51b0952460e694908453095c11442a18b9e0a8238ac5e10e291cce3ea8732912f15cca7144a18942225a5fec4a717f953ee0d594faa8c712c4a3153b586a64ed2a08c1ad282120561a78814ab6f13e4adb51fd8c1247f20ccc0f70331566e0d7959aab1f15d4ac7555b8bbe556a6dcc02b1b7155f61c2957ca8f702bca3d542f826a50baae5c1ad28a950961b49424a77b127c9de5415835e5052973c38525cd57262818dd8ab8f1fb49794ef5823e3bd29edc35d27b54ae601392b8aa130d54a8454518356514247ec3ab11f957163f38392a993099ca6455338a1654caae1c0b726895706ae095c314de0d1c4c655c386920d844b555c194aa2a341aa8970ab7f276424e89d4ab7b07340e595bb86ea0df409d833eab7300cc9e155b78bce10441df55b58ab61102ad9c177021103b60768108a9431d1ca5055b18c12182c3e855af8be24aaaa80c1b72a011cce2a28732ab5b1cc416855ab845a3952ad4c06900ca0a2aad3c5ab294e1212a7bc13d0ad1478e3e487c50dfa4d6a773c5c50b7a19421fac3f5081a10048f143f59de20fd477352238ce2110a8fec6690bda17528f2c61107d9477e3e787c90b3e04842998f018082068a77ac1eb05c93ba610794f6890302b425284809dcb446475d80cb1e993b8e0da80b303450fe677183f91e02101c77a43f99dc60fe477283ff1dd13b8e7718f0123be3bd2771c3f91dc5477e780841723bd3bd677a91fc9e0310347805157a3d20adc8ab4f0188260fec9114ef5882e10048f243f99dea3c041fc8eee9deb102c1fa8ef4aaff2fc42a18bf480a707fcabf8052833306640cb95a58dea0aa2ad1c5a1016e068aac2c53f2b095686ad08465089e46faad0d1ab08a6468aacfc2930581567635a85d4ab3702ac25b94bd262523fe3f388feab331a143eb86c8ab2f01cc2b08440ab2b01a41234e4b8fd6392aac8c6a11cd1563e0989586ab1b06ac0aa5589835e1294a8255878356055aac2c7df29c155ee45f886925b50a663738298aaf3099c04e55138a32550a66accd52a2555c629f8c30aadf1bc4391556781e20422ab0c17328ad556e10681d6aaaf54ec0eb55518b9216ec34b4667805e199aaa0c0690489543e0b9926ca9cb201c43f54818072543aa3fc5f5255551ae0b9837ca88b0a9c19f4d958ae2365240dc81b11911c563cd8714a8671c3c6c853e9802e042295cc5df25714f9e2ef8feca7c719bc12353c78de214446f047f783621f9c1cc92df26d1131e3f884c7118113361d784cd01d61fda2a8c5510a9e4dca994c03526e1483601581d8899b15342664e818de239fe07882a89be30b5493c47f98bd637c2331c6f10cc51fde3fc87f69cfb4d543ae4e7b8296166273cc59d0b2919762db865c9cef17d49ba4e758de20aa2739c59d0b3111f623e847b26e539c600780988f5719f43d54e6f8b720f323d8c7b10b5509ee057827a9cc7398c1cc4e698fc612dc9898e67a75e1b2a732c7e50725398e9e388649cc306c43f3877f0ae60d6ca968e5fa8821e9a72ec0f309bd396e2ce85a11cb319b421d4e578fb21eaa67ec591096202140d387d706c250cc67e4e558f1e051c19e4e538fb61dfca224e51a8d651fa725c1bb06224bca10cc1c90431391e02393e88e67160c38487331c8b4d543ac4e418fd21dda71fc18927cd38f632a86570d62038271dc60f1bf938de30683ec9c6b0c9416a82a29c6721ec2644e31857e09640ec4e2f8cde099434b4e2d8cde1a4a715c66d087d38a612285c103e9389e33c84409c4b45547f64e238b2a166c6fbc13d0ad9132e10686e501d6132c6fb4663864a0aa2115c66304ae08aa6fec2d503ed17fe2ff84070c5537ee16a82a69bf304642974df38e8e53926f8c02f03b137be1198143066d37ae01881091bd3005c0504de787120e1c0bb83769bcb156c9a441e184d2) (ReplayFast.packedGroup 6 0x1d7cb474e458fbe3912ac2c5870b554d563ef853f26aa5612b81caf115cf2b9c59d5701854e173c94256ff87f63e02ad6c193033601dc94253bf8f9e1f343398249239201b40d1523fab5a06041905227835e4efa2d4c7090a8a160c2d44fb58a7e489a474cfb5247e23a4235846723e5593e24b893ca77f02142c493be9ebb16447ae475b91e61d6aafec8f32bf953860e5826aa91b2cec1b38b1a965b2154a464ae795ce2ba41aa8b2c9db70d341a78bae9dab3b5476d4ae786920d84573519191e653828c6d18d0e9a46428c4d1892c9e4922b7ec6690d1d5bee2b98ba8adf306c42d656f7867a39faa8dc5892a35577e47187a2a70712b459b4efd8f9e1f3477e938303f1033606685aaa90f1f7c397853f2bbd2ce607c84e296530ddc1364b17962e2ca459c4b17a90e0be41798b16a90f521c06e55a78fb2569aaf0c1af2bc157c63f095f0abc31f7c25a95e095e32bc41ad836115c92bc65788359164d48ae1fd922aadeb06a41ac9226ade7002c00c809aade30f8402456ef869e2e72ab5c0052ad55bb624b84a915215bae320868d0dad5ba6149945eadcf0a741bb4a318b1628c2b16c23300ed4726038962c9a7b0d1c69e4d958b0e36528b1d163056641128a8d00922a20adc8e456e58d06225a90fd21f0ad9581634193f4a58b1bc41535247816e123a913c7e12c09487e2b584d90b3546b605980489e13009c9624efd80864d4a26ac4d50a613bc677e8f09082e0ffc7784f099e1210049134efd9dfa487c20392469dab46b420784191da946b68d684111dbd3b6e8e791a908263b6ab16c67304910fd61fa962d1df95b8e30883e8adc32ebc2ba8d68a9d75a2ca7556df942e2a2c3858a8e97430d0c1ac835b17415a7e0c5969e9a93072c1374a9f953e152429f8a968a8f0be46924541a46247e422692448a73151c29c85410a76352254fcacb0a7a2a7a138c2712dbb0cec12456d781e25b5a6a5c5490a7e352ab6dc53d1ac55b5eb6b950a99a31cbc66856d986b20d6c5e256d78b9e0a9a9a9c7cf0f8a1f343df9352adab1c4c7db46718ce210fab69ca7512ea0d6450d56d18f9e1f34b67c06700ca068a57ec4af092e2bf2b66c49d15f95b2e07b832705455b2602083ecad8f19cc12256c58a7a30ea6aec071034535669d792e28a73353c29c8d5c8a8f358c6a585471ab14d4e9a381f892130fc421447ab8b161f7c384854512124d4c30d88b50dae238c3d556c382ba0282b60d37f03364b1a3e9c1890fa5536ea6d81f8ad7f125c53c56bd832a0cfab5dc37d06795ae60e581cd1502583452a55ed831657b29cbc77f0afe04c49cb56b79a260b9ab01c1af2c0550d600780bd28695a462c99690a9670ba410b49d7839607240e694b293ab275c4ea85d4ad6b1efc3e49572ad6312741e896b10b595ace3048654ad63529ca1556af896a59c2b56c01307d95aae0e4821a8a4302bc24e8520ad53045c18392c6ad4f06a41ac8394ad4b072410b56a3835e12942d6562f85f258ba35fc5c30b921afa9cbc155272e4cc2b50cc5f08552dd65ba8b73068e31425bac35906862dd208fc2e305c2047c0fa569f8336037ab4ec64d0dad5a6e24b8c56ad33134c29856978ce65502a2fd50906aa04bca2f559d8cd21a4a35cc6b92b395a56006801b01415a4e1b38b76ad23135ca7b568fad161752b46c5310a5a04841f6568b87720ed4296568982460b9c9579477839a0ee437d85d4919b0c04a3b81e71199279e4f289e70ba95a1e3df87c902321dbc3778530ad0b045c18592c6ad070be45e45681853e0ceab3fc5490a7a327a3d7c1cb039257523afc4d324251d6e3af87af0eb559f618381f8a5c306c43f3858725c259ee17b952caceb1f64b3a56798186068a3acc70b0fbe1d62b3bc1ab15d159d62c385a4ac9318fcb2485f5085559ce387870b186d1d663ac85a4ace32c3c24e8b0c8eb322dc45a88ed11c61d643d99330a5fb4bf42d3566f80da0912b36cd831af61c3c67f566b8952125c6ba5489a85e5224a3d5669815e14860888520accf1dfc09887a72ccb4e5c0aa565facbe331cb31c71301b95986385870917e9597e385870919555976002800f036a0282b2dc4970952351ab2cc4972b4d595e3c0831eac7b17cc3b74a3194625472a57c8ed11c658f2454c42f0efe52bc4548902ac7b1c2cb1e452187a21cd42905655909a0b42b29c70b17e15946aa0824500da035ab27c74f248d5936254964b892e31f2b24c63f0dad591e1de8474ac8b0c9412156438fbe16b2b20c08516f158fe09182e6a9e31f7c38594f09183230440054f18b1651441b394f0a6bf4d7c2d552fda5fa561ab1ec7a50f661d62b1dc8e31cad14862908484ac73162c1b095eaac6f1524923563583260b9ab19c7e725c25712b18c7e30b594b8e3f185a4a00f127480e40578076015c6d74f638b0e326a7aed2e310c13d6e8038f631eb6113c7ae562f86b257aab16d21f07f647e2172c12305c958ae01781d6ac531efca0340cda5160332b13c13b054e0cea951d2a305a558960d9809ea9f70c44af4522983523c2e1b088f49def04c4a3094ae9dd748a47858ef707ee3baa914d22923ce1014907522987f61044914415b9c962e0a0acc15902fa056a40dc81b29f520563ec8814ac471414aa95621a6d64c2c143561f87da02f414351e5ac12011c35e91e4ac3b)) (q (ReplayFast.packedGroup 6 0x54fe2f4953e9d973b2c76383f71d895e36bc68ac115be1c3c51a578dacc62afc3858a22abf757ec952578b801e02e40fb92a4acc71c24b3146f78dee1bcc3e845358e7e1f4437b8534abcb09a4af257899c564a6c05c828aaf0f14049f857858172091abc1ce370c1a5b2402392a4af03183c0fb577f8dda1bac3e8577d842a4d72bbdc76b0e4946460d687e123220e62bbcc1a706d2020c0ab57778fd24afa9d3c0af274d5dd635581dd11ed5dce2f68650aee31ce439b85d4aedf1d1c81c576d86164a0abb5c73b0edd0b463248e40852b0a5416857678fc65d9abb4c43709295d9e0d784b70b595d9600c84408a4f149c02283ee80bb1cec299405b8fda1ac405b92810db2377c94a400180ba000402d4ef187e60fd477880330be20f2abb1d131226e13d487f57618c2a1f42babd6732ead5d3ea94974eaebf17d41e5522ba42248ac78656e39c8e0a3435e96e2aebb040407d838d26de068c09c943caeb70fe44d45759835a549ababc0dd186a1c4c62257558c3e2fea147c1c9051d5d4e0d68fc6aea30c1c8bd4d31869e0d6c6984397835a0e5aba7cd51068634eab56c5c72d595d36ba58c5518e60d6c644574bae96339c1af8cfeae970d5c1b28d50ae5b172439557018b865b22b62c5b70b821a42b4cc4a72a49044e0e68113022e5c026edc3ef00824a52628cc511bb63182b48c035078d594633a843aac6319ac34856178f8a1eec36a56098fba12ccb1850398246528495784c7207156de3dd87c30edd556e3e287bb0db154ee08b82e6a85709eca3c889910814f8632593b18fd21b6a93ec5ed0b8219ac0708652a4f717d43474f7b876a3dea697cba51a5e0d546ab4c0b96ca306c1aa8c0aa4d71f8c3ec8d6c8bc717ac2f151f38cfa5cb28f2c73f2d314166355942aa08700a4adb5041804e556a6dcc5e51b713cc63c396908ebf1cfc3af42e58e8e0b92263c6192c110ec61d884c69c7b129c9f04d7d8b4238f26bbcd771e6214dc6be4f399e72349669282f505fa34727d2c61323c93df682096c49a4b34941788d4e8c131b3c3044f7b8c22175278ccf7d1e32116c23184491ef53dd6b8d87510ea644ea755ceab1ee93e7622c844721e53e1693d8f1124fa093c7a94f318a8a35de6bc853f1aed3c8679090591f4a093c8214eaba4d63aaa78ccf19089611748f94f199f0a11147ce4eab9d563c641288f309d5709747555231895a30927d1cfa3246211448fc50b59fc232bc87a4fb99fc644b4100906e9e6717b4349471baa761c6a78acf1504a63ee2769ced3049a0964799509588c2119c87a5085895a585a82ccf212169401630981f28d931f8c9d886c89e73304c61382f318053cae79597209e433c841288f389e433c8412b8fd09f9f23fc6394fcd8372035c05a96509e2349ec128927c9d3b3a7489c4eab84ae097c7e64e9d9d8208347f44e9b9d36425482c81ff1e213a6e74d8e9d04023aaa74dc20d1d353f1e79593d89f8b06c40d58b649f7b436486684131d653cae9dd971c9da73f3c1298f1a9d5309641268f2a9d4717d4ace4caf8ff217ac0178cae9d373f1c10390589d170bf417a8c629d0f0824750420f87c2108a02ac02700aa4b040ec4205841e3a8c74d8e87040a3a2a751cea3041607f47544ea39d463b4a107cfbd041e080c1048fc49f7b42147de82072009421610681ff2109178e2f185dd20b1485e2ef85e50bd6485aba4c0b51a255d1e30981f49d470804751546f8c020804a37574580524cfa92ac1ff24a94e667f48fdf08923f8238cc6e70e31403e8398ebf201e3a22839d07327323eea839c20d03fe41ca844cebf04163a226f4c0091bd1403e10682011d413a9637287189d1b403c76f8e8d04023a92807d089201e081c7df508983fe083484457439d823a241288eaeae833aec837973f83fe3f8ab9ed73707e95cee92d9737ae6e5ce620a84091d6d5cde75c841121e9496e92d9118ae6b447c12890a28c131824b99c5ed0ca942a685490ed049a3f9a205c40b1d72447420990f488175ccc20584171d6d5cce75f840d21f55cc6b4f87d301be568cb6440538072014ab63cebb1fc6083489656c5984e14fc61050418a925b12687d0411a1d35ce24b8d72a11b309c2a28c1ea0834104103820d1f81410682081ff2119495601c9254a5870a04b63525b9d76103487b5255804e4b0c0eb4f0789d613e47835219a4aa483c90c84ed240d495692a84eb09f2496a92ad26309e6495259cc6fb16715cbe2f281d6ae5b178c81250b19fc209747a450aba15642c2934c44908b643ca84fd09d04a23f6a7eecfdd04a2427a808d011174631cc1a88d2ca15749a4855824d1fd15cae129926b215542c684d90ef04a23f62808d01106ba0d1c636501196f20d145ce4f759eea42c41279010ae53002c00c80a0ac6358c430f8e66ae4f1f24308968d2dc55c9609885752b195c8e4c28575159d5c863f28398ae3f3d3487b845122195c763f286c8a5c74b8c9d7d3af0d8d5c6e86a912d0e9e44c2b8cd30104f95c5e0d887e70b5a4b7c9e946c58fca1b12b8ad71508b2111c8d15715a37e11148d55713876a0ecc2135711876a0ecc211570f8f0204bcb32d6650f515c3644588b4ae1752d42cc521f8282487ab84d70906920d845cf5709978a0d1c6a256a789ae166a7aec35b1eba5a9ab83d32908555c162f9956ead1f) (q (ReplayFast.packedGroup 6 0xed41db848f2a062a9293bd27726f55e3651185cf0b7a1ca4560949b1572624c1ad8a7b036e51cc2bd97ef157a5f34341978d24c9624e2e785bd0e522b04a4d8ab907660edc2b991d92f1a624cad091d6b1271f642b9877f0cfa1ea48068905057a21a4ae297cd14f5624615f8ff6b11f0c141d0418b860a1cf4171818b074d5f8e2db85c30c625f8ac46c4ad0d061b22c45c80d292d62265e79683ad062f72ae8c1b329b13ca6ae88f28aab30d84aa74ba1aa9e2e84aac588783761fb418192f2a11b42342a4854318696216bd193172665620e2549230ae175c2c2cd588184ca0df2c3fc6f709c561f62a482f9203961eeb1c8b66b0f30c0c9ac58778f7a4a0ab16c1432c5961d6606980f185161ce2518c1cb0e306ac2ba935eb0df0d24a8e4bbd8ae216242c08bbcb0db162c0d593f4b0d719dc1968248ac77161c2c08c369e17162c78583612c762182c34c6690cd61f42b2cc0af0d565962c33d63915c159e6b679678935b26b4a8189b48bf316dc2fc54318bd650c2b44c7472d1130ce6199503185561961a78896b0c70af415c91d2b0c31ef4979585fa6461754337828ab0bb1eec37e585b8cd219bc9ea585989225faaaecd5d91625615e22d8449202d408ea4b8671204507062dc81c0b0ab52c41ce87d0b0a712946165841ac7e485e07c92aea0474a6c144502186ee09d22f1c0bb3081176690b85e320461764810585186e24cb2a18c02f2861579e2578b22a86350c41df504fa09e1d3c8295261abce4982c27c4b7102961361c680b900e6068a61dc5450a6e30eac25c73d05cd61263f497dab08f1fa4b5a86daaf83487c2cc43e3876a0f8cbe044dd816e02c421f411d876a0f8c08e853109ba1752c22c27500d209b2c21c7bd0f921b6ac20c4392529199e2f58666b07f448488c84f921e960f605b97baa94f1cec29853bd815a14f49de94a72ecd565633782672b2960ee3f48649271160e617a8cccac8706bcb215837896254bab95c1172c294cae1a0972b265523e647c8fe904b23d4ab1fc7472c7d60d61ef97b6b06708d4c18c78d067d5faebf5936a9c6738ccaa4582f860e38e2b20d6411619157e33a855f088160b631e9770a9cb53946fa582b8b8616ec32858298abe5942c13c1f7267200fc14558258a1e5a42c11c6e52a7d608623190c0b03f156c271576d8e7a5db2c0ec30d2a2951760d3808528b92cb62c8940502ae19f44098b2d04d9055e097835502ad3bde2bf8ef687cf1ac41f38492af9b1facbe657d38b725f4aaa7d54f17423b6c5cd555d87120e1c134955ca8fb156ca99513f8ed6085a2cfc5c30b76195a18fc293227d0b362cf947c83030a4c45b88b3109a2154190831f0302088c16681db0511606e2dd868eafab129c7e344d9836e5f520a0c14109b2159ab8ec5f707990c9e19382aa9c6317a4718417f86f60e9206ac6872e39033e067817f01a95b9625696e49bc71f6c098857f1bc55a660569698915b15c421785ab115a1562947c44f251d60663f683a0b02f1294a285227895e489a9bbd6c526ed0986044868904c160563f695e8b027401499c86dab02316dc2e18728a75f12dc9d79312b01f0d3c4234d5d848201b46ae580d83fa07fc7594e879d0e4192733c6a30fc65d9c25b8e66acc359845ff580b8cda1102c04c64b0dad191631c86450ba9601e2e685bf0d2d60162e385bf0ca1600ebf88d48b0035a2c29881a301e6542abffc17704e95ff627584f91f555fee2f697f9afee1a3a983d30708c6116c7c05441a8820e4abfbc5c10b72194abfac5c50b7a194abf9c5c70b7e194abf8c5cd0b7e1a3abf7c5cb0b7a1a3abf6c5c10b721942147c1cb051d5fae957880cafd3528426382e4afcf0be41ad870b05811dde32587e906121ddabf2c5f10c1a107c32b57e3a6b61b52bf0c6010c510cd6132944c8333045c1c587d105ce0cd40cc56698d5659a2befc2f103ba4192aabc5e92aae3a92acfc0691b2f00c46cb54af895a5e7a96fc7db05f223d443194af10c148fe2fa955e8bff177c10692b922aa17fa423c2ef05261e04385923f108e567a91fc84b10aa48fa2bcd76725be5c822abc5790aad1c7e38f871d0ba95f761c686bb0fa15f6e9ad86daafb318341f457d78dde141c3905461810a5182be1c1452f855f561b89472afa717243945461a8c21e9abdfc48d2f7e4a52be8c6ed0dde53dabe7c1470f1e0ceabe6c31107414cde39d933691e723cc3ab57cb8dde484abe4c5f7078920161db85f310095f1e32486daaf8b00d41e657c382820082be0c75f0ba95efe0ca84890ad9510ea218394aecb5d942ea5427828e509abdec7870f161752bddc6b125295e8613497a0af7317a4278879f057e3a92bdbc0b709255ed60398440af6702dc99757b18c161cfc2ea57af806601ac04d57ad87e60f22bd5c66b0cda1592402c66d0ba9082e1058804af4300c4bd057a982ea027abd3c505269137962828de4af4b01940359294af471cec90957a182e64f0abcfc7e30b5558ce0d8963287bb17cc1ee882caf3b0e2c39e87d0a8471a2ca11579b8d664f82713c0751c4d5e560239794af3318f431885d4af2f002c00c809ca4e749cc0fc5641810e5902bcac61907d9076641881d8af271d0c29954b1865a52c2bc2c6b3254a5e1414457918b8216e432b578f83ee0b6c3e8566dacda598c67b870b1af1) (ReplayFast.packedGroup 6 0x9943ab86a10c364e0453542299a32069cc4c85a5117e392c114810b02220c8c3528e4b06aa1a9c4239817143d1a9ec0b8ab086470ed41dc852f14c508a61c187ff030e204c427885b045229c4509836702a908a61148a3515be0bbcb004229920a0e0cc4c827707521e041aa8157064654241498297143e03743ea8731313a4b2446486a7045116961c18d19034e207408581110d4a392c2d28a2714c6603c56546a5a5322b322d2c3b5077214ba24fca27102a298a1e9c17f07a60214c4c89db298227aa1e9c17f0296006c0068099010616f42e583b3076e3d1c7a28697089e3d4a1d3c3b707722964a138a988343205cac7417f8342246c0bf8955074e3464498881512510e9ec4c964e82ff0e9c4a687ed0342006c2e583d3048e4eac0c6817e87a7248c0d0891b07a6068448d83b9076e509c4a48131074e25343f681ab0ade25543ec877f257e19f4b3243a7874e392c4a843d386c624a21e8c6852a390e9e3f1856f0342246c0d59899127a128c2d588bb0d420ed41dc83a712620e041e888c70e621cbc4968df312890f463c08954874f068448d9899127a128c68c892307720edca13894902621f8c2b781ab0b5622d497d89290ade0d8c04495868343626449e856f0b9e007c0d0892d07060e9c4a887df0e620f4c4a686a109460f4445988c30ef6127c498836d2c4d0f463ef85a50a7e0f4224fc3b707721dec3c18df712910f4e3f68c0926f60f4c4aa43a78ade06840db85cb0fd653bc2e983a7090313646049784874f1fac2de801b0b965404604937b12461a4412381791f0906860db81a1074e25420d0c929076a0ee46f989450e5e14fc3ef88cd123e626449e82fb310e253425186211cfa16920c8c13303220684c4381a10fda4de44aa8e4b12a206843f683b707720d041e994271812252448d892903564e5a1e9c341125a24c4423892883435c440d043d1a53225120d0d89903422544773894d1272187c49e849f2c6d06864a69899127a24e424f83b5312e25141e881a1123648842c58954834316f41d985c5076a06dca77865507f106460998191034206dca7786a507a511ee34b8480834311ec2c6838d0b9e005400d85cb0b8a1ec435987ed09b2302412387912f0a0a2c0fb82db03411ec6c4c858d076e5fbc3d8883b15a2540c557483b895e50e23d8c3b7156a540c56b46a58b9e16f41d983b90aef1c8c28a447b836e0e7c0db95c707f716f42e583b3076e0dc40b983fa87a70f4c23d4481a7020854bc2447b8b7a006c2e5800d013a1a5cc4943d382960dc4bc684d90b1a0ecc1db97ef095e15dc92691fb089e48ca0c8c1330036003404d989308f619f42de85cb0d2e5fbc68c84af03220d0413284812756263c0ca949b07a506463f686b31a320e342e780150b961714a399819031206340c8949b254a1e44bc74481834e626425786a514e2297444b848114ce04aca4d46a5b1321a9455a87558f0261b2352c12f090302140d383b3076a0edc1dc8589244e3e6c7d38f831f1e4bf43ef87d9085e14642758adf15ae2b34560873b29b911eec4994292fdd0fee34888e887a725944b68983035e6192099c935313229e424d85cf0b7a0ecc1da83b7077206bcc51856f02662a0ca138a5707a62a3c3ec87810b5622d497d88e307f611ec2408a8b0c0625cc2c98a7b0e421c243d1844f23d1180e042815689030f4cc4c8a7907f611ec49a849b1c7a0ed424086490c9629d44d380511ddd120671e989914f2628c2b78935093606bc54787d90b5622d447183b9076e04cc54194270c06295a1fdd8a30ade24d4c4c8a79093606bc54787d90b5622d447188b307720edc0998a83284e295c71e80ad2b4e54ac1fd8a8b090229fc1e88a750c92180e3f486030cfa4e02301c7810f52154e1a78a1689031cb4b4543fb876a626a1e9c3d30fb22a3a1e9c935313229e424d98a30ade02b40d787b107a611cc33e846f02662a0c71e85ab019a22cc45a889125f6120424183fb0f6e29d454783b9076e509c52b856f02ae25cc2c98df714f61eec9c0861b0c921d5454543d3b13229e449a80ad093606bcc51856f0f6204cc54183b3076e0ee404289730b2637dc5478a7b0ef61f642d588b511c60f4c23490f287a70edc1dc846d0f4613cc9174133b14615bc49a81af313229e424d80ad122e0ea42a5842f314e19f43d8847308da01f40408a8f0b2a1f64a82877f09ce22cc45a88ad112222ac47181330902120c2a987a30c061a9437285e7103e20ec3fd83d3077d1ec6444888d112222e43d88482b14f0ecc1db8f193146006c00681750135628ec4c8a79003600341db98a301361634a818a82b14b14fc94c8a7eb1470ecc1db8e50b1431634541589f8772152429e8a8b2f4629fab89ca83142e0d9cac753bd8c9e5c4a71ec935313229e454384a707660edc3f193bd1c7a19f475353bd926a06bc3508a75277a2a2cb04c5492c114ef649a8a75277a625c53f589d86aa5472c4dc72d0e5e522c53f58998d7a6262a0eca570efe509c54144a187a2507429e84a0b1330ed41db80c10929625e39d968aa4a7494c90584f324bd4a661da83b91bf142de85b91d7215e094480650b7a16e4a6482a50b7849a096c85b58958d6212322c6c13d293515de2c6857715ad5e36bc6897ab1270ecc1db88e8901321ac404827aaf1b5e340ca813d1572))))) (q (q (q (ReplayFast.packedGroup 6 0x19f41d983b71e310e96057867d02ae25cc1d983b70d12274c1d28935012a3c621d2c0af02ae25cc1d28683150e164c54187d9026627d41da83b7035e16ac459889128f6625453c43a5815e0c8e33e815712e604cc4fa82298b1a624c5418079032224d4acd8229150d0646057815712e6025434489d2815f064454380af02fe5afa057c191150e055c4b980af0b1a2a0c114c3b702fe540c53c40af8b0e0644543813313ea02bc114807902fe29e4a3d842f1126222c239422983222a1c1d983b5076e3e8cc4f98a514ea2a2c074c649084102be0ab89731506164c53d83b7077237dc3e28181026627d448b83b5091a29e411480af035e036c49a40e7a84e154c52b40af815e1aac2c387d9070a0ea41d983b90b56596445988b51122230c47184830c0a1e8c21886e10e22207c45080e723ee11447d040e78a3e133c07380e90ffd064636097ef0322055c4b985cf0b7a0ecc1db8a17020629ec39496d483230644114c15702ea25ca0c8c6c102ae25cc2c68a830ae65fbc89a4181876e0ee43c0941c82af0604bf7867d0b220ed41db83b902ae1f640d595c3126a021425794050b56295c45a942725f65c4a0c0c3b50322055c0c095c3150d055e0d587d90b2204cc4fa83b7077229e4b5f85ab116622d444892fb11c651eca3c8a83284e295c0ab8457313906460d587d90b22052c00d83b3001a0edc1dc8935013612bc47485ab0b3222d4a1392fb0c06295a0c0c13313ea0ed41db9463248e24d20bfc3b5076e6252099c13302fe060450b813302fe06045478973313229e42e785bd076a0edc1b38191045212742518a75150e60ec9d696df0e460df48e18479237108a6099817f030225cc1dc83b70322509c5418131151e1f641b381ab0afe4d7a0c8c13302fe060452b8a8f12e66264b5f88148303173c00f81811a320aa405a80150b8a16940c881f72baa0a343df931104c64b320c8c0b5280e6074a0b87bf04c64f520c0d695259905fe09981b502fe025498c417fb13204cc0bf8a790b7a006c2e583b70772274c5478191279e091c34b96bf284e1a240c085870fb22a0c1a088a8832304cc0bf89d3151e2a1c342989914f216f42e58691076e0ee41149427032108a64e98a8f150e1f5c3508a5706a61264acc931b11aa2a0c471858d0ade0f420c8ca83085e444a0c0c9d30036172c1db83b92156444c1239427085e2a0a0bfc5cf003e006c2e5817f286e0604153883b048e4f3c9ea87bf07f64dea0c0d43702fe006c2e588cd03020db412393cf07f5060605a801b286e53f40da80150b9617141d2839f0f7e37f49ea883b048d05fe0bf809509b21ec20bfc17f119a06d405a80150036172c2e294fd03024f54123836d107637f41cf4181836a1f243df87cd0f8a57a49bd82d902ce4ada0bfc5cf003e006c2e582a7286e20ec12393d50f7e4dec0bc92cc8267626409981910ade05fc114832308f612040c08a1f145a1a8425385d31336205c46e88472a021fac734862101b9211e5168a1f0d422724acc8a34902f15bc45d93128ba705fc0c08a2d3132287c25381b70ade16f42e594ef146a037439885d313921a44342911e8ba71f5cc4c8a1f0d423464509952b11664c4a0c0c17f0ade0edc1dc85d3102e34641b898512a020ba43dd87bf0fd637dc0c0981d138506060c0980f303a268a0c0cad914da350c989834f030120ee1b69276902f16f42e5869100360ecc00683b7013a3c622e9c015058617140fd81f702fe15bcc4c8817039e20eca8087eb0ba520ee4ed89e3015a1a8425381af262639a445c820d2791205e1db97ef27311ec61b897ef04e9120623d82c3002a171424081f712b2392c2e9d7f5201d1206186817f08f6261cc4c8979094e25942b7898f077206ec97994ef073e1ef44c5834105de1d6429f921312fd11ee161848108f650a44ac447b8fda16f42e581b709b23024ae3978508f6174a240c7ed002a172c2e281fb03ee120400a85c503f607dc952817f313225e44b284a5031a51cc1a095c705d2066c2b78e4b13161ec43ac898e8f630ed41dc853f0a5e25fa1e9c7dd07a50c8e114813306460642352d289117216aa1e9c0ad094e1a8431093a0864705fc2b785bd0036172c1e986a5102e05e41b68371048e0c8c3d8481d85b607da40bc8170f620c0c2e785bd14a6283c1b297cd061a1c8c527899f0e16073c8094817836e173c00f8d19074a0aa440b87eb09b220741818a4a903b4c4c45a88e30606294c51b8a4f0f020d3c99848178b4a283a3d8c30313991a960db85bd0b96571cc2886910d491a9e0d786c88d4b173c00f801b0b964cb40bc836d048e0aa47c285a513990f4e2e7801f076a0ee44b48965037637cc46683032b8e25fc4ac83d31a320aa42d243d3930e263c2de85cb076a0ee44ae8691039e1a1481890490a324142191c6971f0908a6099819107a634640bf9899045202b455a8a5d1c960c8c50f980f156108a61e98d1902fe15bc1148323834e15bc2e7801f1c960aa419185a5149e294c5078a370faa1c2c3c0835528c116960dd8303022e61841714323803e0edc1dc812b026204bc5338a370ada0c0c08b94a88453626468c80150b8a0edc1dc82c3070608a40958131025e299c5388a5d0ada392c3bd87bb0f8a284c536940726f20d9c3ea873126620bbc38581f7120223ec14488ed1186) (ReplayFast.packedGroup 6 0xe56081897f029a15bcbe680af159a0a4451383952666290a1cac361076e0ee414982eb14c648a4a13886715862064464414d872a4a640a6847d12fe040c210871b159a5f34057835b144d1c6e55b85451595108655b8acd0b9e16f41d983b908422b2c3908709239613ac8d84421af9a02bc55b8acd0ade173c00f85bd076e0ee42ca81b1108e509c6fb8aa90ef6125c9fa87290552608421045b38a6e2b0223ec537072a11f429f871b158216cc55f471b872a053423e81030e351f861d983b501d111ee05787e7036214f45498abd295e12b445988b9112222ac94488d90fc2213c55293eb08f5213e55e83b3076a62640738a0112821a8ca428e688fc310bc552989901ce28044a0983708ae572a38dc53f131611fc4c745b3af9a02bc1ad8a228aab0ed41db83b9246e146490d447faf9a02bc1ad8964829b053429f92990356052c2b783b707722b342cc942728be298a218c01f001a0422210c3b307725ff47bf84ed1f0d053694c8395029a1084218847d88fe213c3f0443182960edc1dc8537157e5f3405783470862297a210c14b0ade0edc1dc8ab71596150c54b97cd015e10841a38a630863509c2cb4421af9a02bc3f383b3076a211c5548431158604c4c3884a308421924563443183560edc1dc942714c604bc24b935e829b4a642b783b7077215540a68ac30356509c531945f159905362aa84e7072a0ed41dc853d029a1f84218847d0a323c7415f85111f2511f679182bf0a223eaa218c01b0b960ecc1dc84310a323c8c7bf8caf04960d741268133048a3cea218c01b0b960ecc1da8f791e3a32bc126824b06ba10c479a414d8a7a139c1d983b5076e0ee442d814d0b661c6c23e8795a3da14648ee471b876a0edc1dc90270a3240d22d9c3b7077216cc28c9035057e144491c45b3876a0edc81382bf0a2248720a6c14d0a22146427383b3076a114480a91e9057e09640159822829b14f427383b3076a0ee4288814d244a40ac8f082bf08fb0964657414d829a06ac28d851d0e361f641b3836908a201841d983b92036393c904802b0f2a38c4a9f88230b6621dc23e84328e370ecc1dc84512036482415f802b0bd21c6c718485b88fe213e22883b3076a0ee48d385192341212e258945c908f0ed41db8847248e2512423d41502fe2b1a3f0c3b507723da428c8f6e8ab30d6451a45558a9639ea23fc3b5076e0ee48d98519237911ee2ac85550f6a146423f4395a53211ec4258177072a14fc4bf4395908e007c288884b0b9e00542e28395071e04cc96b81f9054e1f84186885b11263fec83d884f1365216e2e78847003e0a9c00a85c5071e04cc0fc884b0e162b3442d90631386213e0ff8eb08fc3173c00f82a707660edc3f0875111111f862e7801f054e453c44982ef14850e561a0856f015e0be43f081a9072a218c433884910325f9c464888d15ad212e1a0856f076e0ee444382e902ee22b4057884b0616262c427886710324d944648a6d284e2b4a427d22915bd212e0bb88ad015e0ba41a0856f109625fc0d4884f25f621841c8484f876e0ee49b288c914c6509c561484b815e0d042b783b70772212ca4a896903520e44433881926ca232451b9427148d212e05783410ade213c425881910be22a4464898f0fb60e4a464c1a902620552456c5cf002a17141c7830d06060c4409989bb03ee1cac5278a0903ba418a454c341015e22345618a47292a212c42f95c4911b0edc1dc94270b260dda443c5cf003e0edc1dc8177110e0aa4a138598910f211c1da83b9111a216c2888893057a221a449c3b50772459428c915c911b211c565933314860ecc1db8e4b015e0bac444d1411eae11448a24887a28614648a4485b876a0ee47fa85191fe1211e4239299144d211e29e97111435210e1048666902f3f8c852824f1e991f3612e900a8f6309747b047a38bd658aa14dc73d05c103ae07583190536210c439477782760cda370c2b90ff1181600188870865175e3f593108ba75f340574553aab22e821fdd4df07f647bc22b8f80899f392c0574481a2960adc8cb41e583ca12dc069447b803e0034ad943fb889e0fea218c13304890fee2348f9887431fac1d043d18e7a1dda1d4cfe32e223aec1d983b507ea0ea40fd90f70052440c1dc91230bd60f4486a821707f637cc54b843122620af4279866688630edc88683b92246173c00f8a1b055e430c1548317074e153425d912b0a222a4a1fdc0150b8a28f40fc813305d6175a1e8d7111d760ecc1da83f507520edc88683b92246173c2de8a1b07f60f448618307147a0a4c1d3854d2256144439443d18b9e007c1e843fb9436173c00f9131056e430c1e8c307054d0ea600a85bd0b8a26ac7f1973f041a0824837912d21aa4d746fe876b218644c415b8a1a874b17ac7f643238f861eec3b9422986e25f320c8cd590d95033e04380ce830319f478841578ae25222073c3b5076e491a057ca8f02ae25cc0c0822901ce0c8c057859314f61c4c50b40af83222a0c0c082290fb204cc4fa8935035e16ac4598891015e51ec53c40af82fe0ea40574323815e0c8c114c15712e615bc2b998a083030ed41db8181126a491cb5f4181896e1294543817f14f1039e057867d02ae25cc09989f504520e943ec8181076e0ee40c88935035e16ac45a88e30f4e039c2ca43a98d062a1a0c8c191015e)) (q (ReplayFast.packedGroup 6 0x72cb9498071f091f860a387e0919b0c4439240d9801a06e4080943d2a16022c06c48c9801a036c9bf80b3284122b614e833e91532c1429f8b0091270cec19b86772a8122360ba888980d6503a443c5452ae1216630085df040218aa427c5eb0bba3f9a2e5c00d017e02ec2e5884f0ba250f2427c84f10b1216e3ed8e5f0725216635887e906220c4c36d800d0d6202dc05f819f0b42038432486310c7a0fbc24686752f32002c1e4973d126e26a450c8a73154212bc970484f8b961ac43f4819f0336168439d97a3266e01743e88489109e040c9a4855d001616fc1e5885390a63e7442ad10f088a43e2429d10b2236113487a484f801a172c05f80bb2879172e05d80b70b96503c358819b266e017442784890e765c2c728484f8fd21b6c31e92d0908f081c7e1478b801a1e243c697988f0f0adca9f43fd87fa101420a922087fb3bfc1fe8ef28e3713e427692048cc313dc27a84e92411172e2e586b1017e02ec0cf85a10ba60384324863107de123433a84408ba71ac49d845cb801a172c2e988470f861e2c3c3979901761fa405f876f0e361982424c35519e519860ca86610acd211e00685cb0ba602fc05d81950ad61c6ea5b859a8ba7065438d85d30fc307340e5878f067d174e188830b016e174c48c897112d6258c4c689672eb225f238dc01d00165e8c26881088ba702dc18885d30352069c49945d3ade60c44ae083770616173c0428f428b9f24ac499892712a624bca9389428b971ac43f4819f0b42172c07086da8b9710d418880b70f0e1e3c1bb800d0d621fa495492810db61a5cbcc85c5ade653822dec59b0acd16ce3f28e628b1b17b4347414d861e0532290c6ab0a4115de3f494fa8aeb160447f45598fd255ca099c7e70265133e13194b0893f02b4252939b2d4511fe04182251e5d11f6c068e8688f7214c41244318e1e0be48c843b9a26a4a3c88743b7b0de4e749b443b59f6e3e7c8fa84571f0d0ece7b3844d1ed50ea6ad091c1235e11348eb43a79d523c520abc49702ad0c8644e95428583189417a95e0826755ecb7c412b86da1dda074d0991fae094486d40e786b60be4ae240afa1323f5c1278f40803f1aacb58400d801a0ea200ad5df1169003694c801f001a173c2de83b3077214dc29f80150aee2afa00ac01f0a7a14dc00a800d07660edc1dc80e712ea25ec9de851512b21bfc4b2898f01d204ac09980af12c24db4188976d12d20bb40ee90832102113483f412b876e0ee40d8967b05ee218c730884913060b04a13829112da4ccc149896881d30d0423f40e781ce0d042e997cd0ab202ba073c01f0a7a00341d983b902560c8428a86ff072a2a8c095800d07720ecc19085150dfe0e542ba81312b1a4bec45a81ab076a039c0748adc81cf5e7c98984a312aa039c55a43958aea06ac3ec9666864304ac0d5801f0a7a14dc54985b30fc25b9455e412b83560c8409587e7099d0c8600f8537001a0ecc1db83b90a2a2ae4a13856514be16cc1918311061602bc5119527148104ae00f853d001a0edc1dc83a7284e526c2b283951d0204ac3bd858b26662a8c51a8a7114a64ef414981110e6a270c19082ed2caa21621d3c01f0a7a5c4454c43958dfe0edc1dc942729361594740812b0ef64cccac688131032215448187a7146a29c4a528a52803f005400683b3076e0ee44bf801f156e145437f8a2703560e54566858b0fb20d9cb338ac3284e298c740945f26660a4c5214395803e2adc1dc800d076614542e785bd0e45007e2738431002b0e9c08180152e220e5200ac00d0206052c2e7801f0b7a172c29b978d002a14f40b9933306161cf4549989305520b441b78690802b040c00a85c50a7a2a4c9de81f7020614f454987e1020600342c68ab90b6615cc29e8a93277a26bc55e97ef08f61a0c849831120aa07f48cc43a782060e9c38d44218d425f520bfc313029b192c10e400d829a4a64b888a9f001a14f472580af084211f40bf96ec8843286c21082f707a226aa23ec56f015e1f9c0d885ab117e21a450d952d1545053694c9711153e00340a680790ade14f454d847d1272133c24f83b5076e128c9238a90893f15bc1c793cd02ea5b4a23ed59b262627e445c9899251221ac548401ba19a433c22790da801b11f40a6801b001a026c566847d12fe0edc1dc80e71552166424b9427093d11f60ba814c81d71ba4075442194360bac51e43a78a6e14fc55f4395956e150c54b414d872a145c0a685370a7a108454f8a9302060a449998a3d0b32152c1d38293143510861ca84210b7a172c34783b3076a109c1ca853f0a6e192455f80db02fe25445a5847d010a040c4c5447d876a0ee423e8fa08ba70d041b085d28f2b09d4137836b049115563f286ca88430ecc1da83b90aaa10843ca8457109e3dfa2aac3b50772211c2aa84511f5214647c8484f8a323de23cac3b3076a0edc1dc8794884311a42278420908f0ecc1da83b9240e14648f3447d8a323e2a210c3b5076e0ee47c485191f2d0e5694c8395156e1514565814d05224ccc52183b707721654a138a630526289a1cac3952e222a7a1cac14d072a392c05781b1159a0d041488a27111a2b0c21082b12a5a05dc433897f10325c92210cac3159a398499982eb14850e565668395020625fc0a682911596173c2de83b3076e289c39183670e163d648d884512385) (q (ReplayFast.packedGroup 6 0x258a115c155059207340e58337027607641158949074607743f08361150215fc3f081c90b3241c21d1ca3906c2259a115c9a506c2255a0ecc2c902aa08ac0ec81dd074e2642115c1cd03960cdc09d83390ef625243f08a39139629144b381a90afe0e8a0ecc1c91f7e073483c81cb20c20cdc09d83390ef625243f08317059207641d3822b05da0adc83e908b062a1dac74643a7839a072c19b813b0fc226944da89570fb606a448b43a39bc60e9ca24422b839a072c19b813b12c600340e481cb039a0cdc0ca83390f8a1dec3f082c90ba216fc2e685c7045616441d18a812eca421c217929514ed120e43988310ff10e8e0d494488457072416483170fc207340e583390ef60cdc09d906120f23efc6eb81d993a226444ef895b05e215fc0d48de310b6394c01582b70bd2076411542c9839a072c16488fb303a23d44c8848306721eec1d14483859223ec47a81550b8a60744c881dd039a07244e78483138e0a4c83c45c58b7e1734164948f11f61a4446a85c4860b07340e4830491eb16fc2e682c9291e23ec34888f4929307340e481cb06720cdc3e19634920b271c4f2980f139d23d60e590aa8b8b072c85589ca8593607416445518e1643c2164c2c90aa217140e497cd2fe6403a2a8c2c90b8a05540e5891d136e26fc0d786a3096e161cacd86c9074f19f403c8272859305542df85cd0392072c1d38691215626444f4892113c21f640d784b701a651444ad932d0592403a1d3c7ed074e0e8c4c84305860a0a6a1d3c3a70aa123560e681c930f10e9e2418155039a00640e481cb001604ac19c833701321f0c0c983a705ce23544df81dd14a123560aa88d506d207744b343a382aa17440e685bf039227a40dd97cd0746279439189c706061c2c4e581dd20f6422c1598fc891ab07340e5899106d20d4c4d0812b12ad173e0ff8eb48b8b1fb4a8085c48aa3092c00c800b28ea026447a449980f22412242c58715b5120e24189c714220d4c519448389060d3c1b289ce890727a41a58a6e884307340e4935886ff046402e431d8392403a164c3112fe50b1e3f186a126ae21aa147c51b12850956a1f899082ab055412a87af09320b24252894d129509564a4815504aa07340e481cb0f5e5484143891d0f921efc3e281950336275c19f9407126606c4495828f12a6249c2e782eb2c6615cc2c1893f296a251a147c933125e0d244a94255929205540e681c90396548414387c90f8a06544eb833f04aa26844ce82c7132d09560aa82552a421f244eb87bf051e501c51c428f82aa54840e481cb04aa0a3c0e687c5050e065419f8a55142a0b1e14990c0851f58a4a904255835e03144a4815511aa07240e58255063a0dfc4a0828f2a420a1c3e4869b014a275c1638a3e86ff095418cc1cd0396430418c90a2863b0b244a689b7063a0d2456d431d815a06bc0e481cb2a420a1c3e4869b0f8a06540cd89d7149252cc3f3837f2b8a58cc433856f1132121424183cf085a14cc2b58ac5159e1cd4088855084ab055412a81cd0392072ca909325050e1f14b5e8a68859323540e481cb264a2ab212ac1af11aa09549e6828f14b61f84555857315650a3eb4c846b0841095646a81cb06820a3c52d8255139e538413680790cfa2ff212ac1cb05922ff412a825b1fa10b260e5825304b23f42163c383039a07240e587e5035a4304851906d06360c7416382c926e525360e481cb264925260aa81c903964c940aa88d50f5e251424c894b094a2ab24a2c1c9014512660aa88d509312506a0a93cd094624ea362c6c52776399249ec349139d0a3e0e681cb066e0ce40ca87c5051d24e650a8a33126b0d2450849318f0215ec2179400925b06b4210492586920e5a24cc499096224ea46ac0c10d7a0a3a0aac8d502aa24940b99728925317342df869303965e5c7c248d591aa05544e281cb1f0924960aa89c50396235485548f58396533a46ad80702ab23544f981cb11ea257c0d4815514161f6c1b0826b122e01e450187e1165a27c248bc1cb04da09ac33e80791ded055647a8154920b19f46a441559416257c46a89ed06ee05543f08a0291eb23d42c38a0a91eb248c4f8892911aa27cc48b8341141627b43ed892d11ea249404a8d490cfa61bc48288692b8923d6496878111aa27cc3ed81ad11ea2184471986f266219f450387e92c6612d425289f713f61b4e32486d2922f248c4f888d513e6072c48b8925035a1f9c25785ab116a238c136867d30de282a494c8d513e6282c494895f035227b447a88671032055450187e113e20ddc498415591aa27cc0d488f510ce20641b081310afe0552498c8d513e60d840d4812f02a201e4a704929925227b4496c8d513e6072417c82eb140e5db44f74929941628144f6892902e6600a494c8d513e6072c49689292a5924b6341892313e21e0446a89f306921f9443088e30f53161c3d44929835a249404a826a91eb23544f9835b039a072447a82e905d64d644f74923839a072c1b78776923f12b448dc5892799245e04a94e091ab07340e488d530f227ba46ace4b11a92406bf9820491ab281c46a89f113da603c50548fb8396523cbf8826c91ab07340e5812b11aa0cdc19c81890f760e8c50588fb12be27b41b385d10b7e0724be6830d0e46264c845901303fe3b8247dc9ed0e160c4450348d5839a072c095836b138a) (ReplayFast.packedGroup 6 0x2ab45238ada890b12149e64a4783b20d04a60858b01064f344f08a8506d628ac40a8a68948b026c6a44a43857a0372520d3b5125d16ce0aa892913c2274435185b2947f17bc3944a3d9bc21dbc4e28f32946f01147804a358c8618dc2ea4a31810a4bba516c1470f1e5434270833a944f020c9eb4a2380ea19e41224a1f85523dda50ec2db0e91286e05f80208b5306bc2d44a19811602444be4a17812e023c34c4a13898e1244bca4a0f80d255e2505c66d0bea183420f83c9000a001c1f7844113ae276c959923e941317c4019841f0791281e2f7850b0dde1dac3934a0580d600cc04e94c72b711e8e01782092b021e8a33fc67f07b5280e2e385bf0cad280631e878b13b60522197c32f06ed27ee6548ce719d23334b348cec93f3019cb6149f78f921efc3b849f58a0a4d0a06cc0fb01b127ce29b971690ff161cc46462f8c1e07242f78767255a5dfc33b85d48c5b00a4a7295488807100c43f45af8c5e16bc31646118c225d824f8c2f92bfa54b2006c00d309127be006985e93db0034bf149eb801a52724f1c00d3059191600686448e3f003438f49db801a5ef24ebc00d2f61275600697c293a70034bed4137801a04da4e6c00d2ee12726006975c938b0034bcc49c3801a508a4ddc00d1f2926ce00695ac8d73003435c49af801a478a4d5c00d23f9269e006945293470034a85499f801a50f24cdc00d296d264e00692d8931f0034991498b801a36124c4c00d292122560068894921700344854987801a4d6a4c1c00d1e0525fe00692708237003408d497d801a4a12266c00d09991a6600686988043003401045d5801a17524bdc00d255a19dc38f47878dce1e1a4bcc94303623ed2369c7e90da525d629f971692e725cc54e853f152925ce2a4853d159125b638985830f4d25a63e286da906307340e48315106225921dbc7db076d259e0e681c9309525260d589488e3713dc38d45558d461552160c7310581154e1c785528af30d846f14295836215e2105c5df0415043608682948a4314f42904965ab7a0762150c5d1054122b609f88ac874b00bc1d249618fd6623a4afcdc31b9d0f9e05f83e6864f03dc193495d8fda4afa4acc1ad2e4125563f3926a899f01a426745e38d6a178a4a8c00d04ee05549b7494d86aa5c3a066c1af019925263ec8a30927b0ba47ba493985f25bd249ac1cd2dad24961f996ae803f14f400f42a18e820a8248bc3431db523ee3098efc91eb02fcb78485b99e25882095c12b0496601c0ec81cb02e63e12418c7c305cd171623e8fbb1fae080c744431fae6a3f82095c94503b20d040aa81cd03921714b1f944b1396077441893d3063e04aa418c155039a0724b1f89cb03ba17442df85cd0b8e217c98093a713b21ac4c1a84a913a9171641885c511ea5ecc42d81b1092e2acc51f8a1d2a4e2a9a47ac155039a07244e581dd063f0c7c83145c5906207641a0815502564f4c431884d0b8a27744e581dd02220bc498a45c583b20dbcbd985c4825707340e5885b139e04ac4e848319062216c46a89d090b707641b897b3092e29da418c85b289620c242dc1d906824d34a25858713d120c60e681c92c7e27742e885bf0b9a171c29f8830903707fc75745c5892e296a2a8c0b7252910be257857487473cbc1268f16859712c4043868726c5061e420883f030e0b2c3dc427da7a64c0c13e431f8526271a0ecc1d90496072cc0390aa8633162c2b9898085931f6440d422b8ef61dfc3c096b884330d0c175831e83b30b240e681cb043208ac4f481d90b8a0d8419b813b12b507660ec822b06320c4c2e885bf138e1c8c2a890f086335a940ec422b843207640e482170ba216fc1158a33063226341ac855121e20c4c39143199466538403c892314de0d0c1d1422b85920c64491822b06b624e2115d4e10632025449187db05d2072c136867d00f210bc2a8822b0f0251043d2422ba9c20254491814b00f20554497822b282115460e6916e885f05545088927015612bc6e843198fb60ba4a708079063210bc0d489170aa228a43f08b2d142115460e5826d039a45bc3ed867d1eb910be18c831312c617442df87230aa2262218cc35b06c2258a10cc1d90592274418c8219062610ba10cc1cb04da086421747f9839a0724184829a885f0b2450a8a8d0ba216fc54487230aa108662df85cd0432192c3474393b01e285218cc2c913a253841648a8d063224cc04a897106ce285218cc2c9151a0c642178a5486330314a7089232de5076616481d906322a3452a8393085f0d3c50a439385921fe44d2431983b20b240e4842f06320e4ca7080952b82173a1c9c155085e076416485d1039a16fc2e681c90b8e072c4f489cf0b8a1f6c8338fd92136077413c81fd13960e4cb1f885f13ba54ac3978831aeda279a18cc42f03b21fe44188a6f12a612bc18c483186b624d23fcc1c90b9f419c2e78fd8885f07640aa8385039a07240e589bf1322268421787db0ff22474833909b217602ac0d6892504f20c6c433885f030e54ac08582cb0e5a0b9c4ce47f9a9c201e43ed809512ae06a459645c5927a2742217c9bf069226821d3d4bd0b550e8e3f38155012a254c2579410845725ac04a84af125d07660ec89bf129229440e681cb066e04ec4c6815503ba0b2454681c920ce0d6451941d9839a072c19b813b05920764115897106b6)))) (q (q (ReplayFast.packedGroup 6 0x1fc0e6825681930324161803d04aa147424f8087010a15e4c01895a8af307641b8836d120914760ec801900165e5c1b8809a8a370734242d0c122420adc7f040c984aa00f416182c5039211fc10d821705d20c1430d8255090a127c06498030b65127e0e684999e2e3cfc15b8f54890b076400c800b02e6026a162c3151802108201ec03d06265a9212bc2c521920af47ea403d84aa392c03f81cd2666055401e831703ba12dc524403d82aa02ac0ec83410932077451c8a49035a1214351803d263a3caca928257139512660aa80ab03b20d044d289b7035a1214351803d263a3caca928257132101fe0e681c900fd121617b82eb133911fe0e6827a88430734149d0dd1fae0adc85c42558ba216fc12a84210e4509561498e4b04a90b8618e847f1c96280a12ac2e1128a095223fc64905250956170891d134a1bfc0ec8341137e1f6c1cb886111c6095433e87a50efe1e044da87e1134109560aa81d90682504403c80ab1a920952210c1c9227e086a1c7c92913c10c660d780d085c3007c17083050d624f841494305895a12bc4a542e1839a07241828317063a5fcc3b5876105c20c6452484b712550c660aa81c91a350c5e4db84b712390c1600f81c90d620a4c3f486db0c921dac2e2891d096a26a2149c5d10b7e1c8a13dce89295a3ac203fd0631f760adc83b401f80fe12bc00f4225834e164430141878afe07641a085790932394a03fc93b092e007e0aa801f030e01fc0d780ab0fc6226c44888111166234c06885ab08d654ba03fc187003e01fc55993cb02aa1f8c11288dd2a5e114c22b959a844b055455981af0156203c06887e3117616ac22a93ca830f254c03fc01f0fc6055435181d906820e14112893b00fe2504b8b93d303623f1c2c185730f2e219c42f893f128e230c44c872d20b20f3c28d94dd128501fe0aa893300fe2464a2888b911b2241c4908187124e20544974225803e05540c0c6a3035e21fa0a6c1550d4607641a08a33142a1a0cba9412dade6600a03fc1d902aa0dc41b68a41124100f60aa80ab0d4607641a0803c80f75fcc18e403daea61264a92401f803e053414981810496055405581d9068206bc1828317044a0dac52d8a6f0d56162ca2895a7116622d4980889125f651e409694c1274e01ec03f891502aa06fc01e87fb106a21cc13d422583b20d0452a87e115022a340988224862f07641a0891a860b07641a0896b0fc20dac4c6897106324f320d0d2fb2ef1060600c801f00160264149814d03b20d040e581af0342256c4b587e1130226340c08896834306bc0aa81a1060a020ca2a92891172514453787e115a90c164e787e113bd06860ec83410262068411289e8834306bc0ec834102aa020c0d094548527053400f81d90682246449787e1128e04c44a982258fb261c20c3c7e1128e04c40ec834106d624cc3f39870829b007c0a68187123105360a6801f090a00640058293071e29140ec83410cfa089440592fb11c60c144c687810fb21ea2182c1d9068204bca8d4225835e055405580d1128a02141124293862e007c1bb81d8844b25c4a148956830f249c40a8952829b053400f81d90682055448c893b124206ac0978225285609ec2168841107a22ec44c957d10ae4164a1d87ad0ef61e0c2d585ad128e15bc2c2851d0aca24fc2688942829b006400f800b013212140a68155039625dc23f89d8829b076418b837302aa05344ad818710824e9ca14899103ba0a3e46a89ca830f203c0bec08510d505360be8154803f07640aa801f06e20db40a6895313d229bc559817d844a021c404414d83b2007c1b68371090a00640aa82770026030c0be81d906da0dc40db8387029a273c1478a61030e1dfc532813d113d0a3e0ec836d06e205344e785d1003a00642e68517030e1dec3bf8a65087e4fb46fb85932681061e0d781d906824fda0a6c1af03b20d043c0814d27ee27620a6c7810fb205541c281cd03921aac0c38841118e09ec112828f13ba58fc4e589052eea05344c8428f8ba216fc2e685c70e5e1cd44f383051395061e3ec81af117656120bec1d9068205541c281cd039224ec490892f124e1aac3ec8781044a09ec420883d107e22ec44c88570f724164b2b943b052605f449585ad2c7e0a3a00fc48503b20d040aa801f127624cc35587e72e2e4f4c9e6886710be15bc44c947920b210b44a985830ae624fc4a3813d0fc2159c49784d1051e54aa00fc01f151a2acc0aa81d906821f9ca0893d310ce22649e6845528f1007e0aa80ab039a07240c381af0fb225b453b822b14721aac3fc963f134a29f400f8a73084216b424f88b3130a5c62210c1c9039a58fc53e84210a7e0c2c5444985839241cc10182070c92521c544496da80607620c3c1d90682061c1c9c5872799061e0d781d90682055453b818714aa0dbc3f089d11502541444b88b311724c04944827b04ae21aa0c3c1550d5608ac3ec81af01560e140e681c903960e4c544896d134a0774bba905f20c60c6c0c3496d8c965aaa3fcc155070a07340e4963f0ff229f4544853f0e5e4e4cb21490593d224144e544859296291c4c28155155a1aac0ec8341070a2b6c3ec8485150a0dc41b689e114d228ac3c0822504f6210441e883f1176226447187b92d46562482c896d0e5a146c56783cf15765374562448583b20d042424a479296) (ReplayFast.packedGroup 6 0xfc0d145db8bb64a32483c0ed02ba068a482c5112aa5240672482b71c4123de1c382db05b2215c46ac0710345234e4698e971909234e343960a91873fac460d13b041a3b0a459c43f087a19d42b448ab8a16376244dc747024640e4c2080211346050c0d145518f9218542a883ec845730045f580dd05e62fba087c22b021d225e1158a368c5f08ac317461184561842448c22b141521ee115897a90f308acc264873845659e2430c22b30d1217e115987e90bb08acae8485784566152422c22b1ab921061159800907f08acbee41998456066229ac22b0a6920f611595a4906b08ac4e44831845657ea40dc22b2d9d1bde11586f6902708acbbf4811845649ca405c22b24f92026115979c81db08ac07647ff84563b8a3fcc22b2b611bd611586f48fc308aca6c47d18456264a3dcc22b16491ea611592b48f4f08ac9a347a5845625fa070c22b01c11e5e11592ac8f2308ac959478384564b4a3bdc22b25391b7611586dc8e7308ac3e841a38456068a39acee921111cb661d8c348e3327343b94713983a2f8c606815718451c1e1158a3707d91b8e3a8933e8d8b170c2dd86548d5314fc67c46938a7a362232fc5191a1115fe41287f51b5d08ae2bf822b1cf23862303c13130e115fe081857e8c0714fc68445b58846183432945b38b76194a2d6c53f01b9168601381ff290116762e484428b1f170c393457f845639cc70c4579804e53cc986849e8aaf4b0424f451d882250c224fc027007207fc02c447f842a38ea210c017048d0e16202838487b7009c1049556871f18341f843858a320c5c43d95428637183c32a43178a32181a182c66f04ca1a42170c02b2a7d0b4e2f482b70e310b2e5b3858b18510b160d8853f0e5e27c214cc53f1b250a5e2e485bb0d2508ae1158e0b088e3842115ce5b045509e62fa869284af040c04f4255800a3732115c59d0b424c14115845f08d63712115cdc908c239b2113c64b0441089639c87370f92270ca8f41e38b0e23fa0dfc7130b1e1e9a0c3d6eb130e274c36c863513850536a178497115622ccb3a41359a2659740fa41118b0e58ca087c3870fda1bda085c4c72941039605d80bf133501fe2849328807b17bc3b5956e803f072c0e485cd0b7e055401e807f003e271c0728a0d03ba417c7dd82510d2e41d2072c01f00fe07ec0e681c9266623549ac81171061007e01e80e5003e2354506401f807a078c0ec80e506e2258c1b58a111466007c4098224803f00f40ec80e506d628440e6807f039205540f181dd20c60a5c0e5905f044e0dc44b1812f034e28cc48980ab03f6007c23b8385037e4c043ff92e711ee04440878a2b0d5228941708e4b20ee0374383831d0b6a280c43c83f307be0f6c83540e5807a28cc03f815503c602ac0fd801f0b4207641a081c9142a06b43ed839710c6217c4269301029a0ddc5088135027a039416197df03ba0bc49738315005a0b4c51585cb0366227c51240e5807a28cc0aa81e3039a072450680e5021609e4a95872d2a75042e03f81cb10363f2a072c1c9039a28349808a331226055405583850ba216fc0df81cb20be418c47b822706361aa43ff810b01ca259c06e872320ee1b9c14c8707108904d65198a1103b20ddc50a815506821f6c1cb885f2602219c42e81ad01560e142e881cd0b9a07245148791026a1ffc0c38a0d2c7e28942ab81031441061e50a8155015607ec0e482c32fbe07749738111062a00b447b8a2b144a1fa434d873b0fa105363f089231452061c4b1407f807a28cc01e892700fe053412a84af04550956c03801f04aa1fb49544255b00e5e5c01e81cb071e12c479089c6829b00f40a6942904ae28520a6c14d096228aa0a6ca2b029a0952115c1d90682095c4e8822b27fd095e0ec8341025909560aa946312c505360ec83710299078e01e892682ff020ca5f407f932e00f60bf825500fe00f40f18256807b0c1430d82cb03b20d040e681c92c7e4d6446a811705d20b9c396803d126625e44a7403d822e23540e481cd26b2095400f803d0a361ac416286d9062e127c065847e862f0b2c0bf81d904d220c2162c2cb02fe00f412a81cd03921ef43f682c4860b0b2c0bf801f007a1ac412a81cd03921b6ca2387bd058b54ec16242cb803e00f435887e92f8e05fc12a81cd266601fc23f8257060a0b2c4d4430582aa07740288a3a84af055448e81dd125505fe01e81c902fe00f40e482570c9a086a12bc25504ae253c54e82cb896a146a147c46b21f9095e01e942903b20d0412b8933126e12a4c3e425784aa078e257851a825b12bc1c940c98fda1eec4b2407b8e761dca01ec03d019204b403d891c825b072410d803d129604b417481d9068203244a7830d1266399443188ed10be095403f81fb0fba055435185bf0b8e186c32883f308fe1b1418382e9129e24440aa8385037e24ac39881e311861d5c000865f0dc61c34460412d807a0324b5281c912022472064c03d04aa05540e69333125601fc12b81dd08420c4c48e403d839a072401e80c9025a29349ac830700f626e2096c12d007a07340e4828f2c7e4d6418397f3063a07641a089a513620c5c4ba428f825a0954064803d03b20d040aa81c91472292416281ad05f20e4443288d904360c1430d8554825b03240aa80ab025a0a3c46a8a490d461f740d782ca825b07641b8812c84af)) (q (ReplayFast.packedGroup 6 0x18d410a93670aa251fca6487d313ce24ac6428ced202206d49fd83c11a1334247ef84451fb5342612690a1088a4272676c55101ae090410a9367299207ec0628c3b0c9a51fc4958c852e72496a495c24b21ca3f648338eb521be00e420685eb0ef2139c22c95cd21d51546120821526ce193432080d71876523c12590ab14461544ba592ab049630ec85580d70c9a18d4aa5892a8aa34394877844921c5090606b8c3b291e076411082170c82193431a824128fe1b443678a390fa65a7ca6489e719da34240f58a4115ba0b8c33685511a375cf4ba54d098496342471c973d202133b6b4f86d114721b3ca3f81d90496439486f8ced14822b743368cf9888a438a676cd0929b5090611086350c9a190410b80d71876523c12590ab19da33e40f581e70482288c0488033307a282cbca973c99f333b4a478d0914164aac67c4d098fa6076c01681b52ba62aaa67cc1db005a24ae0dc892a99db439487792ab08b6437a674d12f04b63f8a666d48f2e95035e12595ed1c7e035c61d83a311f219bca0b891b2cdd32a66f6824d1b9d32167f0824d214532061ab836306ca2eba1d1d4cf074609641298fca964b092ca268b2491f323e47ec8f4304ba43ba62bc66b0d2d05366a38d511a5a05346a64c3ba85230b606d824b28d52ff649b92a917431b643568b49a46a24ba596d79303f12c966f694d31b792b7e49d845d088a3d1a56ec2e315a61ef43e4928095b7206cab04ad9882210148ab4ad78c6a193436785ed003e175459e866d25292b56b46819b25292b4e53082e295a306ecae34acf94c2504a41fc5ed0d2d133e305860f107e133c9924acd83364a7c1464857871a215c003800f002e5e044f54acb848e5e14307978a9593066c9d54ac794c20b9a562c1b72b8d2b0e292873895832aac10b4abf80e2091a55ec37b0d2e37a42e4866b28892aeeb53859895734b3c5474a358f1a1e2451a4ab794e629c416b833e956b4bb42114ab3a6ba541a558c9a326fd179e2f385eb23e64172557c33f0f12299a556c5ef10261c8a555c60f10212aa674296ff1f192a9eb62977293f300c44fc4aa5889a48f2551d541063d2a861408216953f1f243df8772953b1e243c686449537485c0ea4a998c1a5e4a538c3890e721e0c5384a978f120cfa52bca5710892a564e6876e9527162cb7d4a9190c21a42196c67706592a3e3c7960c951b27342ac4a8b8be607043484a8990360282543c81310592a16356871f2d690cb6196824281af063c0cf80d692d31eec4b4474f9f5e1d3c7d9430186020882443c89707dd1cb6443872c9507046440d899b24d92a0648881f094ff298439c4a75871a0a24145803f14e929f601f81f694f702f44cd4a799efa304cc3d8c2894ef20342134a758f4e07da539c66b14e31e242ea4743859a1d0c2ea4a6f85de39122d4c1af0b521ecc3994a6da9264daa0a6c587029929ae2c193f494d3066c0c6812894cf1e342ea4a65a33a4982531c61107d929863a287410ba91aee2568a6084ef09dc0aa86bb0d6e1c7caf14a61895e2d2252fc7630ed21ce252ed2cf1bf1296e33785d494b301c49f14a578656068a52ac6f70ba9294e68e82ef1a9d293e0c7819f01bd293603680c2882f293420b91db0ea2473a20bc74f0ea6474a1ffc4171dbe0ffc76c4417882e46dc20091c6882f293c1ffc3ff082e3b5a528c089010e2baa527c407236929368bb91750e9a45c2525c8610d2d292694d8f18948f019c04c4a458f760cea40ec617103929060ed802d0dea0b7443085d4947716f42cb4a11ae2a28448d24a0b9476282c5d14a3b86be0d745dc409d80661accad4809c9473076405a8a3913dd027604e95d3014128e635993cf0fa61ee4aca4a37842a4d42515c0691456515a02bc40700ad28ce943835d06be2dc2515c0690f5205a402187d0945306cc44f4a11ae2a2842510c5f50d2d24fe821874d127e21ba508d1c5089a46ea4f3c1d913cd28360dc973094170da46a84a0185aa38e24f8d38d085527a601c86011b650a7635f89aa8483550403485c1053a09024f3c98b067927863f489dfabfe1b6a4eec81b0139276672087750be62732449c5f30d2d0a760ec802103f204fc14e889293a304dc0d149cf81e200823d0c79b0f4243c24e5c29d047e00824e4d5f3189e314c4e3c2f301b924964929670937f42c488f49b9a916251a4d8cfe11e92096487249a593b615924d0c7bd0f921b624cec1490345264e137832b04e9249649284a518f926363e3856a930b3f748834981a9d2436a4bfd50d121d25ee34c852e92f31aa406e47198e3e1c62491c731124525de81e9249056e457a4bacf491fc2093c851497198aa127462b496d8dea0a9a4b5c0110026003c3188a008ceb19d4221496795f6129460e496393b615aa4a1c94318a9256e1c4878b0e711aa62a486a892a7096c4a7c2591f61252e39c838906ed251eb3f8c870a7e32024a2c143027e00824a1c53d18b5250625a96cc927f1fd42d7493b9e8a43d422590f2926f24cc36b95af01b524cea3f80da925f3a9c9349113088a43f2495d7312e7924a63a596630a8a160c92f492797ea580c5f5492383ba0bd49514921896a04ca266c593099924761c581170345246e0dc80b50345246648c84b315f65edcc394919984a2c0c24e97b718592456192931692270adc6e349118086) (q (ReplayFast.packedGroup 6 0x370c5654da3b07a377c95449c58c92610c16847838f0627126d0c649308d066648e8a6103311ffe3ff85430a8a321a67cc2f705fa037264fcc4918ca31f496d81dd19f132661b08b7296f332241b08b7899230d6c1ac8b848a0f14f42a18bd717aa0464283495398f2401c648492b9256254c29b8c9e925724ac64c489b8716226a696c02d1b4607fc6ea496b8c9218c41f680e10e0e05744b54cf9a6064e9a101cc5318c258e45b941fd805a33e410181fd1b31346e37889869a133a2c63c82f118cd33e60168da103fe374a666c53f2fd22f5a235cf6508d6466a64ad50d09c22a3a62dc1db03e628e601687a6941b16b462d49538a8a24ae29f8c948fff31fc2a48c98848317042e487490f0504d616a8e29067d042e085963e813b040c994408b8b023d8a006cdcd001a523c09a809d28fe1ffc68d81351b9a0034045892b29921ffc04e8a4f0fa6523c306973113ce06d4120492b8da217b49b3860f14711ffe0068dcd026a0274a3f90df011643943ff95c3078233e23ffca4f0c1a283204ec1350116293cb4f86d10bda3734006824b0c6628e4a64809d190a1a5c33684cd1a11027609a8dcd001a022c2f686d10c6628e43248a4f2d3e027412580c521ca1ffcae183c121c6111426690de8fff3ad47ec97e5098e24ac26ac1ff20cd022e6e6813501161354a6487ff26ce373400686c1018a34b402b44d59b9a04d4045947f001a523c04e86c1018a4f3c20590a92e9613523ffcdcd026a022ca3f800d1999135676a89528117373409a87d32d3e293c045891b2991022e527969f0fa625a41f98dcd001a523c0ec8135013a092c36080c5279e42a419e8953048206d404580910ffe19749fd80210852610c1f8842b0bea13541e649539fb23ad402b85df004e131c4a990669b9b04d4125800d074619bc7e64989867608e44c4447988f2438a691cbc31841141ebb58507294d26360cb898c9843403476e820d23a9094e79382531fa52ec612c824d1e792e3e6408b8f06be2e5a1a8c351171d2e361a2835d171904fe19e813f12da0ce2127d0af1ee6093c8064abd8b162ec2428cc2917c6300c60e8bf1181a30843ec86ab10a1215642a911a80b735446ab8d231aca148465e400d957a016c12581352aa2601c3f4800c985b0a9cadd400db08658f4006405b83722af409a809d0496601c32e9551185a0e1c3f695e90606016c416944725ea274c06d87d32d3e4014b6886712c9217d4383900f081637326ecc5f525a1375e21584cd98be00cc2664dd18b0a53e239ac73529d9373660e8c271852594c99d4dc997da2fcc5f0815717f114d629a97930ba9371e0bb859886f301dc09b814306f137167f5824f215929e679c8a7897fb2ff488c4dc3939a256a676cfe120da07f48684abd81b605cc09a80db185a4bd4a6487d30da257a4181824b0bda2af2600cfdb21fe0adc85e4bfda21a111c89549e9a61e3ada115cc01045526167a28fdb049e427209ac1350dad0116022811907e1254e10389e88b1f3c944a98f70888716dc2c7440180e627542214251857a199a09ac1350c921fa45fe80da826b4e9409a84010c7e092c06d8e1d04a200cc1e6969f099b06e40818a8884a304d412580db223e43f4497845900d64a6c33891352156236cb0d413584a2027409a9293098d04d612884010c66027406d8135279e372209ac251026a1332387c91b1a2504d606d80690802036c01986330496027409a80a0899b108c2004135aba604d2128c4010c7e092c04e80db0e1e00ccbf295c304a20f344c295b900d648d421e81b50b9a133406f4985930a112422f9375206d2616819845326ea40fa128c70f01b600cc128898504960c7c855845f0892429c85081792785261606d870f0066100431f83cd049601a408180a08e1f1c3c4c28dc695732ae4a8649858e1e4d9c1258a2330ae1c3c06d824b00d24d9c511825b08be116c22491f1234605e4676470f863e092c9b38a23125d100606d95af0802370c7f44401880226149e7809d0c1e092c09a80da880337146e1898508020274062859f187641d42f59255007207fc613877909ce1c3caaa913c9b93092c09a4dc3930a370c6e3c45b187537164c297429b870c7c4c2c09d01b65e4412592932a81100604e8dc3063e5d0c200840d130a5f9461d4dc3813a5e4412580db2a824d9c9ae85f12e7536ce1c585d514c21bd408f4daf9f823fcc7499029208a40ec2768384929f47444a790509b272fc460982eb180536265fb8beb17c214845f94d85984214dc60f4d5d9b7a387412e8dce9ab30b6c5384d4dac7e5e54a50422b8456037417e98388f6346543d890009a93304c5b3858911fd350e9958eaa84830904aa74c3ba13e43f202bcfd921da3ad41068056940b37b470e82511b9d1546305874888275e2c121424186ba0da41a88d3681af38146ce84131c35027606b824b0aa2086c36b8241187602742148e39140a4dac03f92ae9877154421582418482154436b80d7187651fc666c40b199909062a886d70436090406b8c3b018a1b040fd824b00ae011c30c969f1a8602740fc82db1a922816502983c9a934dac03f85309a8707ec61d80d70aa2086c36080c500ae10ac696c24b2f2a1ac49fd97a5036a33b601880a080af3f648768eb521c2177c01380568aa3090406b8c3b291e03140fd824b0c9a) (ReplayFast.packedGroup 6 0x2c134980880b7407402d89fb0b0e1d646a78cbb1a42358c2908d548d270c4c0054227982632dc0ee8d1c82831fdcb2d411d8ade2f0c0a08bc08017002c08e82268c532e745dc980f173112765db8d83102a34e208ec49d001a036c13193cf2672002c08e8a0304d206e49fd9791246a56bc04a88c904fa556cbe0921f1786141c18a836b2e7a1c4a09ac071049104760058227093a18cc00680db011a4e9400582691342556c18a88db0d5a19c4006813501b6024c04680950372502c3e993a52c9204744cd86290b3214142b646298ad62f0c4d685079d7a41c40ff8fe4823b0f349368ab50846007408e414d91fe053224ec6d70016003406d8269044f523c18a4203870e0c5200ccd770a861524349400b8372080c2e68019044e19249fd843f001616fc1e481d9001a036c134892e844f0764a06800c8407080c11381b927f618c431e8649001a232406d87d3002e0044ad7899b01e6166c459896317862152162cb9119ce0d8467f42918aa6302a113c00d265e02c4059899e84071fa40dc82e9001a0a4446493a527121b5c4b486db0c520044499868d0f9e261c531968701b61f4c80783f904d2099c19e885081b3161c2c48bae802b1f6400a85aa814b161c2c08d5e801b0294b54800c812331cc64382f918a900360068091302a03644e48091044e0296052800d012260545e780d904065a0c00680a5132206e43f4976d266615dc08886b303de4afc9408a40840702940068091302a2f3c06c8bcb05d62f2206cc09104065a949bf80db016202cc4cd80d91bd5080e052800d17be12745ee8091302a2f3c4c881b925ee4dfca058bd7016214fc162899f0405127600680a50a0e192c3248bd1037202449d28bd304fa12741bf95f52305141e04882270a0d18a69c486db0aee4d4a283c00d012260540528bcf18e2141a266c35b17bd0c064ed89870e7109f6a058e36837b1d0c39c40e78fd227b2048c09103b600b40dc80e7042a0c1c9bf87d30dae02d432e881081cf024426680a5001a2f7c949800d014a02440de80e717a21b5c33e8bcf037215dc0f8830b17ba1c3c5e441bd812206f42bb827d042a0c0493f87d311f6511a2bbc1db005a1f4c488427d837a523c3f680910392044440e93cf0d6602d49c488f710ad04460ed802d1a264fcc4b487a681cf5a7c52780db1bae1b5a048c0a5001a0244a148bdf001a50a4052948f179215dc5ee83031796603c5e6836d16c21cc41a0800d014a26440dc937f281602c43d5899b17a9024608881b905d20034048889b060e19349fd937f016202cc30d827d0fbe039c2a4862918c631ec63a95dd093a23c445d96748c5306c4314875b18d2324c398849d2be118a662789712c2109f64f2827d0c51039e6438c65191231cc62a87df0e621c2c47980e691370444052800d17be0c545e7889b17b91d6e38585490eb6039a44dc00d014a2f244c881b926ce036ca0582c517ae00c444d409184360444052800d1792024418a470f836215243554091814a00345ef86d70cfa25a49b380db00f2532404887d306fa3f1419e870e82230ba4052800d0fd20c4c5e48bdf179e0d6c28386490c7a00340528bdf1b4659340884507801a02944c887e90db61ac45e9829117a2401c283840a85231fa436d86af0dae036c54296a0836b318464c8c5281f331ac6284091814a00340da93fb17a626449b380db2d3e1b5c4b4984301be0244a6483c105ce268c14888ad01f22f346fb834f17b224c49fe92d492a73244b498c7a92930d544a4470f97be2f3c5b08bcd0fb653d2355c35b25bd18a66438c7901ba32941ad895282573fcc81d90331fa203ac80440c98c5245541d240a583f6029406481fd0256183c23e89f91c7d11f6b9581b90e1d04ae06498150256003423e95ef1a1111f623e8fd6819302940fd80c9099b183c94f815783b600b40dc87d30e1d04d60dc974926fd03260648135037202949bf80b30716045c06d881b03f604ac501800d0999032609a838b022e03243e482e7039a1aaa064c1350716045c0ab89a10db20324355c1b901b6206c3e9940b02560034ba080311336210449541578fa602940dc80db026a4d9c9fd800d299218ccc4380a32d36055c4f38c6b0b9d055e1c5811702ad1336ba0827d93361ffa09ac135291e06e406d895f2d3e055e40d8d96826b04ac0fd8314814b1cd49498157022e403c0fd84c7099a621c0ed802d03724fec00680db0fa64dfc36b896910362444052947f026a0fe46368c7d189231cc62a8c89069e1aac13e44cda01e076c01680db0dae13342124157a526403c0fd81db005a06e43e98a80825707ec095896b0c625cac0ab92c692d7055c39a495b8d6640120abc1fb02560c2c565412b92be0034095900f0c9206e49fd8de28257403c318863d0c925db49b38e4b03724fec00682e92e82327c09580db01465cdcb4f97312da256fc01983cb235a266a095d00f01c225ac00681b927f6392c9b3976d0c920ba464f97410eca18c431e87e9025607644ad89db02ad25ae318864903724fec1bf96c912d6505a0abc53d193a323463781571899327e64f8c729be71f0c3a14de985f633e463c4de3ac9a33b221ec0730879377e48881f49ba718fc2ea4dcd906e5a049a5412b86ea0df4095878a9b8707746274acb8fd20724c0993cf0d665ddcc2d93892502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafc8cb4d39a4ea432a69ac34d06ce35125d6c6b909192e8e5d68d3506aa35ba4a7c94f1aa20d9c5d14c99aa1a32624a7c35b06b22ee22c7d5292e9e33fa12fc94f04be163a697c4af092e2cd25a6c23114c12b9e430858c93ab34bc2528ae68f9b34e425184b7169910f64ea843c84bf097c3e64d83a4020adc8ac44f3a07613cc8224d3d86c234f261bcaff186e04b460a4badae122eb20b8d2a70fde21820b3c17102ce068a6aac9d50ad9352ec2c84c69a732d742528d86991f125c64740f7a25e43dc22d911881eb03d407b4d2180161a5268ecc0330ea309a681c701066209aa674cb2f15da20545ab4c6f84de31bc13a4ce38b9210ea65dc13319cd32deada85c9303d32964c883768c4b03743128bf10c4233ea312c6252ea926761c3839b06d62672147cca51e8a0a3c87c4ca5994a11942338f52994b44d464fc4691e9d32767c2832511f13266a7b837699273f64a1890de99231bc43944c8d8f921efcafc96b29917288c1b5890e915f1afc40946718ce222ba643c4af095a2c0a640c4ad2c3931f615a82bf1fe531e642c85df1c4931d624b8d0298e75f4c9534c71aa3209aa637c22d06ed31b61b4835d19e531a67ef90bf056e4452154c9910551319633b867314bd31464c88e7493970e2c39e88608d9b1da44e545358d9a14d222bc45718ca31447a94c6588c611247a344579e92442c22b911e98a3112c8894c4d973a16325bccb7918e529fe1c58a7e95a743347eb8ad3195d31268118b74985719e41248c0baf9e389a457c8af0e712edec4594d497671f7442541ef846207ba5cec5c10b7219525ccd4d525352e362c2858317712dd671397cf121d2c462498b0b8f921f1437e86b895bf12dc58545b38b8616ca277c4ef24ad2ad6bb18ab521ee13ec8954ad3a7724372565c26b0cde163255ac4f909ee43e2559c7ab1e6524f649e971b21b21d3486e4ab1ac32614c25b961889cb139428a4a85a972269a529c075004107be0f785d494734a9c337826a94571724c0d4a27898e186442d49ef9fc63d3412c90e893d727ac4f7901f08aa3c6a4f7c44d08a23c9a4f5cf1f202e119c81b49cb8ec6218438f47458e821d144e1949e91df3f8c8528f4d11de44ba4c1cb11094a322a0e9c1d3145524fe207893e9227009c48949738396272a1edc2bd07b514ee1ae8a26886314ec21841bf86ce06fa163c4a3058d25ae27189ee906b06cc41a493b92762dd24a9cc8112a524ee1ab8b8c926719b4510429d8d9e0a7248dd52113d509861b4826091f7138c4c147af871a246a2adc02f29e5129e25393ca89c71ebc00f44418ab614042dc8441002e16ec27148f383b628e2302c3af0c0920c61c6883091371f749d9480b83563c2a3d5c66910151d6624884c688f325ac868433995be24ec88584511e91055e0ea81ef28ed050667490e8823b1294a4341119fb643f412e8f44816b23cc44d4057a60e44ba006c2bf056a3fe2005c00b12e64ccc005811701b625cc47d800d016a1a2c346826704d24f3c0ec8a6105ce131c0ab842911f6002c08b80b501b6003413393cf12e61a2c346826903b229841738157098e04440859887012a03143608979023a015a05ac0b50dad04763d5835906ce352c6b740b58372002c08b811d26fe18cc05a8a52823b036c00695af0eb2044600598870372045c00680db011a02544b988fb08f207644648011150a1a2c346826714c22b749e782e7098e04449f995c30f7638ac19c921f0852023471582e903b2232404a893307f204740a04a858016045c4b988fb0dae268417381578c1e055a23cc1b90016045c06d897311f6003413482630dae26849e782e70aee4fca0a6d0e108f243920a0c1410299298e232911a94a725cc47d800b13425ada4fdc1d9133d0b7e56981c905bd27e62b6856b0a02166a4fac46108b23d9a236c46d2e1a16aa4f6c86d077d279e559865693cb09bc4c8824892e707344b9800c935b26b47a993c11e9126b64d690f508d2447a4d6c46308ba43f246dc8db21a123ce479845908be46024c8c26f064a09d24b9c0f1119125c636786d10c1e36ca4b5d0cf08963d0249bc56d13ea258a498d12b1e9a115488649178ada14044b148fbad52002a2a3ca5305d6151a47bc40522f123ce8c7917d08ca462a46dd0db08b64332456c6f70a6108961128e40913746648bf845b231503de07b81a28017002cb604521986230ac602852117c9215e0ec89a290ab005c0a194448ee31fa43b848518d162762314c629176d21263ed9442903b338c0ac475b8faa1c2c3ab474393b61bf2349c84919b1016e48b95168017016c005800d0d26036c04a808d01261d6c3a147ab8f561524b6c8bac8f572ecc29f8bb68e8706e49fd81d92d3a003436b89370e86207494d826c8eb7003406d8093012a1a4c02d81d900161a2c13393cf0eb651fc0dc93fb246a1eac40ecab101fa04742cd923b2416111492247ab801a024c0ec8267279e1d6c346868b26fe293c558893501e603f43928019135e484c3de870e8f4f1bdc4d2475b8c9a10a471c821a8e271a64298470f9be6484a02dc00b01b600341348263279e5a741a082e90e1e06e418693fb0dae1d6c389805b2cb659ac2c395ea8eb75a7400695af0eb302343a1c1b927f64dfc13e973d0e2602cc6bb897313351c4eb4f89a104fa14ca387c00d01b6) (ReplayFast.packedGroup 6 0x1a44be488780aa29a416f87a9065a19543878c87137d19561728e5b13590cb62d9865900aa221c9a786530be2382c5ee8bcf17960bcc9ca42df94d2015400587a905be19542f69361289a1b449ae860b0c1a1fe4952948b065a3df44f7870e8cab0b7c534800b0f5216cc30d80550caa45ec4948f7d29ce2f745e78bd716c21cbc49c8bc8925345ec00585b300aa07540e88bdd17a22bcc2a48ee48cab0b7c534800b0f52221c08c8a990cae17c44d08533101a4a945118f1885bf072c319863f12520e2c08b86550cde1b4436785d50dea0b7a32ac9290caa29a400587a90b6645ec005805513421c3c0e894129253002c53487a90caa16cc02a8925845643547598f4121a2032c45448878b66221a3d4c1cb006201a4aa5897d0f51221e02a8e0b0e1f2f745eb8af30a7e3b9232ac00b14d24bdc0c781b32542195431f8633039619bc36886cf0baa1bdc387465582324f744d08533083e29222d9c05503764b5c97c951502524bcc08a87bb0fda5e042d997f30cb20fcc32a87d10e5a55548378fe32262435475d80392a211f460818a55133519560dd92f30fda1efc53492d702520454bc0828d070e4ddc3e8862f9446115a2d6cbdd17960bbc5e4447d984e300c1778bf088f32f7c4948bd484770f9402441818b5a2fda02ac735030201540fe85c50392183cb958129031a08ec2f686090caa1fa419193ab14ea272c4b843238cde221a11dc5c50c1e5cac09481b310660604725805504761b1435b86550bde0c8c23c8a7526660df4b7b4479830217143078e4b2e5604a40d9837d0b8a015411d883303fa183c23e972b025206340e981810caa17bc72581b31b9908ee2e2860f2e5604a40d9818d0392060472588330fd208ec9d581f326661cf43b98e810f165aea11dc18104761714307972b025206cc725837c84771714307972b025206cc0c68479106607f423e8e110302015447c823b0d622494731423b8fd20724317832300f61dcc40489e3267208eca658942910f1fa431889e310f61dca38fc60d110d181e3f186068d6f2a7c2f796b28303060439a45e199f2353c17d8ce68303015432c85c50c1e5cac094818d036611e40dd93611c22280cbc889a103022b7407881d1128e1ffc4dc97e9020a284c0238a53275511e60058e7103a64eac9f9418180aa19642e2860f26c22684b958129037606cc9ae85f11c22002c40697812e7a26e47388d251301015639a80551c21048667c8de918a5015609086490d2a39b441981fd0b8a183c23e812113125cac09481b31ce2003c02a81ed2666074441981290366060499987c5153e4b0cb5d8e8083034ccc3248129036607241be84791b0e31746238b090302318223cc797146a3a020e8c8f9193a0dca02ace6d106607f42e2860f08fa0484324972b025206cc4c48e71002200dc00281c907e64ce40e886b714ea18bc23c8bb71cc65764aeb8adf05e2436c7eb8eb321ba4c842f080548d6f2a7c35b871f021111e61be8d8683a31714736883303fa183c23e89892e5604a40d98e711ce504862e28989008e048472d842282431714307972b025206cc41981fd08fa26247388047001e00140e48e6d0c7e04843e486cf0d661ab44c392c329d607cc16f86f1053e3e1450683731b0d04864c48d170b8a183cb958129036620cc0fe847d1ce2011c0078037031a39b469c8121084607440f694c5271a0df41d18d8714190746368863f0c1e07f499c8a7512d64a6c37a86f703a2342423c41d19cee4ca4273822b1fae3d0486790b921a6435c0e894e29a731714307972b025206cc41981fd08fa262473880471cda39e4a508e73125628346f48f4121b611a4866851306fa34e273cc9890b8a183cb958129036620cc0fe847d1ce2011c0078005039239b47058d09134253ac1be8a0d12a6432a705c22b130126262e2860f2e5604a40d9818d106607f423e81c91cda5e049f98989266619243218e0b051638b473c4e0b9c162a7a73cc28b0c5e074c1be8dcd91f2361c6308c5d16e62c2467e8c529b0f49d469c8d8721e126262e2860f2e5604a40d9883303fa11f44c4933d1cb6027c4d649898b8a4fccbc0860f2e5604a40d9818d106607f423e8e6d0c7e1acc14581d31cf2373420f80352942556c1be898911f228346358de9219539e6359860f03921b444b58a410e82504a6e6c83303fa1714307847d2e5604a40c693f30d660a2c0e9863f2f0206cc736955b06fa373478c4e7386fa23e243dc87b147d319e17d82ed18cd39b639a81bb0252045496b97810b89180e30180dc94ab21541bd41218bda048452a86169c23384486a4e65892602fc9f94e639fc23ae410490d09cbf4c848684e5b8be24d42044c089010e2b823a7d04f04ba1d3a727c4af15f539165308a709c7b113c91d4e3b8016027a718d4670ba929d6307982694ab1acc005801f0da2295435986d10cd619bc430874714e938a601983ca8293003c0a489109c4b047c99c4111822210447608e8904ba3a0a710cd4b08513866263842294db29b426347598eb24daa708cebb04123f8a705c6f1131d28fe3b38813147d37de0af89109be714341e24617a55e2034296852f0c2e58526f1c41107ee3b42342c6850d8d0486bf481f1098e07cc09097929baf183432a4da385623f526cbd86320160aec8294d87857a3f626a2d00122e2)) (q (ReplayFast.packedGroup 6 0x2d8418083610b160e54b42894d17b249e4be78bcc86032d845e781b10fce076498f867d17be0c042c5894d13b22f34337833c85974c7c1be810312ca14d212fc25f029e069416f80e9003e0b2c2aa837c8597007c074814f034a0b2c2aac1030a6b1dd46f097d313b20a5a165c2cb01d2053c0d287750be614d4be986908a6b007c4ec866d013e4ca4218c59b1ca10b2e0a781a50eea0b7c02a85130a2228cc76a90eb08560b2a0d2c2df00aa06945e78bdd08624b1c08b8119140510c60d2805515e610c42aa8534886301540d28bdd05be2f3ca9a8a69106628a40818bd717aa10c45e44535834a01545ee82df179e053c5b0853517aa15142c2962f179114d62738bc906b20be420b91711ffa144c2a4943122d911e608c81bd0a6a1f24be58f7a834b03a469082df2a6a29a402a8833034a11e42aac2df06f911e62aa82df01d2053ca9a8a6900aa20cc23c917b145208ac39687251a8a03745ff892715e911e65198479082e17ccab287210dd6484c39690e88aab040c16f814f00aa0df45198555082e361c06e455585be040c1be81d901d2053c02a81c10be65c144168513159e1d7c76a842b14f111e65198b6f160a306462280830b1620749e9425f8016097a1a3c03501d90b7e568825f8d2a03a6a9a8a6900aa20cc2aa834722f628a408182df04be0d040b9847901d22f6c5e78bd717aa2bcc25b89f288f30d1c534825f02e6505a074c0e929ce1c3c29b8c391602305c2c0941484bf0b7c1a3883322f6053c02a81d904be1dd498f927906761adc5e78bcb179208645e6425f83b20b7c1a3810314d254d44198a2922f615540a780550e5a08ac12f9193232a2f6c5e786c302650b7e1a381b3025229a416f832d282d0b7e1a3810314d254d44198a29029e015400f865502e605dc72587250e5a0b7c23c8bdc85bf1a9416f8c350b06311232ac347020629a4a9a883314520154be687250e5a097c5e485759b2e351212fd0ab0aea097a1a3c6551c960df432a8e4b0aaa1b2cb4288331286053c98f877524f20cfc02a81d90d6e2f6c5b08bcf179a0d1c48f46cb8caa392c1be86ca8e1f301460a82eb17e91b2e32a8e4b0aaa007c02a83010d6f42ac2ba88f8847f08fc4cd46558d6e0df432a40e993021ea407446b78caa15540a78a6900aa20cc0dd92d725f204a408a937f03764bcc3dd86b717ba2f6c5b08bcb17ae1b2c57946b7803e1adc49e92790e4a0dec4cd833f00d2499a365c53f096e2f7c39881ab14de2f2235bcb6f18822c14a128c448d4b1ec43a78a648cab155402a95150d4a42ac18080550ca91a96a8a81d90aaa01544a1857511f20c022baca6912521ea22aac14f0dad12560dd89ba86471a9443542dfa4ba413412e8fac834b45ec5148886829f053c16f86948323488428c9242829f0b7c0d2861b14d2015441983231c9606446788495282e3e145ed8af3179e2f1c25b81af0d46155473488dd11be15bc40788692b964f641a0814f1a0a2d8224ac191274a069472582df0646015404f917b020605cc8558bdb15e62f3c5e58bd5179212dc175857483230c8c16f861b14d201540c894171f0a2ac45ed8af317a612543f186a12b221b2c46e889908aa129a0c8ca6926fe0c8c16f861b2a6a29a402a88331562027c514810302e642ac0c8449597b62bcc1638bd283232f5c5ed8bd317aa1f8c35085810a6e0642196c17303b22862191c2df034a54d4534883303960cb44a187a9064606cc0818101137601d438787830d6e1c7c24a47838c860f3478c470f8646040c53489430f520b7c1968055156226fc88c862f97ae14dc5ea432394d2250c3d481a51c960b7c02a83228b67072c43d45438a7a150c618432d85be54d453480551066046497c8a29258e4a84191ce7306032f3c5ed8af316c233f45ef42df834a54d453480551066002c324863d0c62007c03d84a106021b3c725832327560b7c1968bd715e62f4429e8ee4865b002c00f86cf0646392c32483a312ea0cb4249871f03660df2196c00b0c922cf216fc0790062584ca3f92952e760b7c57d8c1d18262f8c25287e7190a5042180c1a5094218f4318807b00aa20cc19683008943002c00f87e926661cf43b98e810de21e0a180ce4b0c7a1924180800b003e2a7c358898705be47fc1ba90aa86031fa436c407b8016007c3f4811925ee1ceca53807b031e1bbc1809532865b0694534800b0f525ddc31742df97962f5c5798bd109422f4a0d2c32d26ee0b7c2d98a6900aa002c9d581a522f65fa4524870f06fa0e8a0d2c00b0b6601540d288871c762492443c1030e5f1cb411590d4834b002c2d982df14d20cb433e80551066046497b8a99034a06cc9b093dd013e20fc335866d283e1cbc5e78b6117be2f645e183611ca51cbe57e8974865b0b7c2d98055065a19569638117023227ba196c98905be16cc30d8055065a45ec04f8f850caa2f745e78bd717b62bcc5b0853f0e5e399c49c88ee865b16cc4c482df00aa0cb444389ee93130b7c534805500164eac4c4917b14a63e145ee8af316c233340428f4c94a72624524d17b1c75262600585b305be01544f792f7131206cc7c28b6117ba2f3c5e58af305e602147a049ef93de2f745e78a0397962f5c179853f21a927be11580e89313002c443d62525ed0b7e16f894326ee221a4a1c1cb14d2505c494d2c70062) (q (ReplayFast.packedGroup 6 0x185c50e405b8d26553c2a9805a8947128c25b8b34976735241628e8c8d27154c349954e97470d9c60d4b7995f612dc6124b699a1e35225aac7cd0e162d6a50dc0bb14351c6e01f849288cf119c38d4b4f892602ecc054b298166266a580d53b06292bc6428853095bf3c1c27584f915bd24064808dd495bf423c0ff904a93af275c8a84add8bda375a569c16d02c2068a561ccfb09622c724f9d63f13e64aba4facafb184a2d9c6138bb317c51576215937d084504aebd3855d1586295a075c9f5025650c40754a999c0a50c46ea4a798e9a51ba537c4f91c912946922924909f647e250cca5114311be6a51872b05cf1be4a6b411b82360b9a4fad009195e46924b2c0111bf9119e4b289f508ce469252bc6f726851c6e610900d286246aa277c4ef0e35295695894f694a715c4685466188aa119c8d146319a62357c1a18d4089df198427784fb0c6113be33084ef2421294652884f509ee46c2528d1d309f646a2524d7a3255e0c52519c1190a62280e3de8a028e37494c38d921509d6496250cd1cd23b213e48d54a0b8c421b1a29cd63b0a71280e3e187c9037927ce59c8e55262d27be0d780d293b33a7c82d82071f9103ae859915923d603ac8fb47ab8f5616324ebcc7d22c500360069057056645aa46fc8df13ae0ad4c4849d7a2d20acc82948dfa3a6454c15b900a90a31f0c3e487cb03791ee633697b48c6313c490146118c22175214cc2991b150e56c0585971ca1087e25695e682430484c44416782ce166a0b7c16913b905960b7816510e503262db85c10b8639fc567407b80f6087c064800b003e21441ca421f91be01ee06487e90016007c318821f00f61b3c34589c313c61dcca9a88128e8b19b441f471f93b615b21cac71f00f701ec064421f8192192c02a40c9872a1ee410f8ad10e8a1ee41ca824b0d8208140644989aeae598406e49659ece3db422c8f728e8b08ac005801f0e8a4a0a3dcc39511bd05fe0d7817e8e43372c93645ad8f721c842d64949aad655124a1cd2905d6358a4a0c89703461c1c05d80209253225c0d1806d0041182e7a190e501963ad21cacad1042e24a4305822b0729182e005801f25061d0430589c313410e56494824b072924e65309282872b17141ca8fd7219a3acc83285578aae0e92496c22b1c0124a610b8054924f12d43a742f38a8e0bca46ac06d11a90bce06e8ccf05e6339a2d6c7b91c610bd62d68c6701ba0bd46274925acde295a47bc81b28ad23be078883c91bf087c02a40c99f7a0322456ca0b16f1221e52896408a8b5f641f7800f017e602c94a44cd8a8a2f242668bce90f74a545d680bf07dd21aebe78594826704cc5e7484fa1e243bc3cd90ea80f7192c03d40c9a19a419486c8fd7109e1804064481d95c22c1c4a48af68f6301d462447a982ea503a3c1caf930ce2c1a3a7caf1291a2ba2162c94f05891c7e10f807a8e3325044b346b780de068a2a2c54518360d5c5ff4603a9ae3954b28454586ca0d7c5f745398fee3052250c195009101ee03d86d687eb58cc57c42a196d230546e888fe823f206c04d40e780de030a05aca990baa275c456407b80f6047c03d860f2e5604a40d98ad114d2015425092ff27e607dc3599409016a16ec2f8863f1cfe075472380e70bc20fd48468cf90a71039e03d860f2e5604a40d984a125fe07dc9f986b300aa29a4a0480b50b7639fc2f885ef0496039a05ad3ab0d6650241178ad1016a0a84018902089430154534807b0c1e5cac09481b301fa04143078ad10016268425081ef282607d4ab58ca504e91286307800b2f0207ccab586b328124082073d0b91fae039c15b90dc846f15145a741ef8d662a12073c39515a502d6005801f03de4eaa03dc0b50c9218f4968800b003e02d4073863d00f612843248ad12a6a20cc11b85c51b261adc301871900220fbc1fa47198c921c641f7871f000a06cc08447198c920fd46c94603816a08dc2e286b715a21284005801f01ce18f43f4874b2a6a20cc02a824b09ce040c07e87190b921ab415398330c063aec89890c321ee3f8c01487868d6f192456884a11b26002c00f80e70c7a01ec3f49535106601542a1810301fa1c642e486ad054e60cc30186b70a7a2fda35bc3771eed150e2a18d84846f43542e2800b003e02d4073863d00f619243f482370e321ab436c460390f62ca211bc3951b0902d656880b50456268494140b5a1aa17145348833046e02d4bf2800b1342556ca45872d268a040c28785090ad22bf45e1918a846f171453492a515a2002c00f80550d6e180c115863f0c664a0c9ac82e50e82261c2ea87c301e21cb41548105046e026a05ac00b01691c8611a85d4823f18f4005801f01ce1fa4bbb89a10db24ce408f8d1b0ee519ee6f188f71d9d08de03582370cf51a965478598816b1a949ca817501691c3e359891a8bc317846098bf105f2309a365cb3f094a35c235bc22b2fd225e47be82fb05ee5b6c2f046a5803622249ca46559bb65f62301d17b045515162a2853716a9161606e85450c051556b848ba28a6b4e343ba4149802205221caceb3219a104486a433d8ea2290a180c5f51be50b7e2888a3e85972bec6098c1d125a309212fc5f1079906962269112829f00d44d940e998524f946114055906601540a780e90cfa0b7c0d287750dfe0b2c0ec825f179e1f9c0d88bdf0aaa) (ReplayFast.packedGroup 6 0x538a278d121223613c488b414d829a2f6a0e3d133224a43140e3911092f703cc4bd4c7d805a381c18b8e12975b007c515955f175a1aea5bccb790629319e1c5953898933a346494c3994560a9a5aacb5519010cbe0cf8b35065e380a5aec4ad095e2d7261bca1b092530ae35d89d697ab1ec41354ba39b064062591c4b3096a2c8a5a1c38905452bc63de8af08947128c59b432f86ee0e241974095812a5cf45d1809507e618345a197729747102c04a4b43812a0fcc1898adc94df0d645d14739850e38e2349c73119a1140e10a831a829305240fa432f83460cbc39c419983320c52143ccf1050d0306b7180bd01820faa143c2872f2a16dcb0f44d58a06559219fceed056e3b120a1cfeb20ee07fc7614095828613540a1833f0d26163433585ed2abe025413481d904ce1f4c46494672f82016c50846938d260cfc0a185ed2abe05d4429469382861a4c26ac38709a91a4e19f82690286092c5a1876b06261eac7028b351c2a29bc3494b438496050c19f826704d216345158dcb2ff60c1c153929100b62f5226ac30d0f550cfe19f8387028613543d54acb99d214fc615481dae82207226ac30d067d046e14f811a886328ac2a88ae6867f2b2c21881430ed60cfc12584d502ee2ad45a144d586ee0e243d542a19fb23ad426a82a0968718a43d54431867e5fec0a1433f81b6050c19f876d0eca193c5738b431c1d0cfe5658265028617b4aaf833f02ee394219fc58d2fda19ac2f6955f14561fbc00f821506ee0e24573830710aa154408c84310e56266c19f83e509412b2e5658142986b225c1c745d78bae38123aac99f12fa23d215fd0e522420afc7f046299c0a257c2ebd4311b9d12765de911a82b3206404281588287050c2eb826925d612742159146893b050c18683030622175c1b8836b068219f42158755186a18a424e94f11b02188488e4a7794ee403a3aaccff17221d5466d4c2b95de2d7c40a8b308d931ed43644bc595c22c14a788af4973f34d45e2834f173d305e0f480208c4b31142c58b6e8baf050c33e86250bae4c442fc87bf060660746158267012a4f540f9900f0856305c61acc29184e2fc4a788b669857050c3128a2b06061cac6154451a35611448df4c2ba59a4c443dd826b259638fc337806d2db918960ec8143070e19f421597cd060660745158a990c4a2d0c39589d68c4b33fc58e8cfb0c4a161c9d7410781fe041c4a04b43895a2d0a5f1c287098d2ede7dd8caf20d104ae37b812a93f7076c016812500622ecc08f4467a6160a32165d103225a17fc75d42a1a1be43c464984f921d1088e0bd93350269050e0a181cb04ca099c3378223282e01b4a0b80b31336505c05984dd13f63942111c14304ce099411182e908560a842338bb70596403a5dbcc13184a2bec98e8be288cf0a840a1826704ca086c165ca2b067201d461582d50e550a862158143045a0a84233867d0b1e0b2c1858bb68543119c0a1822f045a10ac337826704ca072c9538c3505020a8418a94b913352866b3690f088cf050c10d81e9045e08b4215866f04ce09949538467045e072c4cd4467849627ec2c78a1908cd30d681183389863086c1848e3893f727ec2cd4c21895a35ca60bc21b201e48c22bbc08f012e00820f1c08f133d050e0a18577012a0ba460b821b201e321c2158c2903c6304a60bc1430aee2ece0ed802d01f61e922bbc2e9028609a42bb821b201e10ac9188bb2953328ac2fc8a9918e515de0a1842b0bf209a4162824b024e2f5493f8d130aee59f260ad00f24623522602ce47255e38e25edcfd921da3ad487092b9007655da5ebd82f04352f566e5926d281e049c09284e70d26206a5e9ccab068632d25bcca611601123e247848d017e5d1a5b4d3431cba170c4b1428799e25e5447d9701050d046e6f7811a94f729ec9e2911a94f742547a284591e9118b659a8e028803076c016414381b6050a150d66d0b1e43c20a1d7f102860a840fd83070626086c39284011c72109cb36913121fe3b0c89d91091aee145c31644018542086c13597f102860c4c183812503d220d41bb87251456166c395842b151e59b48a38bc3249d0a8613597f10286049c1748401061629ec460900f068231cc64382a102ee2ad461b48c183b607c401688c094f709ac1a0867d19e210ac165c2cb228e14e67f0911d041a3ae2200c26b2fe2050c09382e90e4a0c540e284010e4a17e453d900f190e0a841b781772ede2ad439685388543166c55a82a094f707d4460cdf725fd100613583412fe2050c33e8cf10e4a10acb3682cb228e2304822414381fa0414081812705d22f4c0a1830b062609ac1bb8277085610045b4900f16f109de13b89f592a20a2a0a1c103024e050c183817104d6086c1bb8401871217e40fc8811001e051cc05833882e303f40828103024e0e346788a7b12a207a414586dd04d6266c33484012c5a0dda0a1c0fd0206049c18a826b06ee050c0b8900f020619f421589f482e30c541c582d505b62a3c085817089cb3f94899820d1d7905c651581710b3213920a1c0fd020a29ec4a881ed123a050c4cd4bd39346505a5e3c06f1c5529ee14380b914f520b6462882c95331b344164a1d943a2a621a6d523069a5bbc5dc434d86ce0d3469d4b35870e0e2402d4a99857e3c4c0ff9096943b0afc10682011d591a4e6968a988aa7)))) (q (q (ReplayFast.packedGroup 6 0x1bac37687910855105e3198619084d0b2e07f938d175a0b2a1dbc05b21d50e862b88d688597007c07f868b13e2080e2f9876b27161b4436786ed155a29fc10142bb8b0e16245b8419985963f8a0a4c8a90f0503fe2659459178e132c0a4956b04ce03fc546868b0d1a0e8400f940f1112019c03293ab057618cc36886cf27e621442d697bb07e2108c48b83b7024e06621dbcdb30b8a532c6e442bb8576319c3bd42bbaa6a2da4284850f14660aea0a4cbc701fe2a34265868b0d1a0e8400f810501fa0edc18a8127024a0e2c53081ef082e10a431986d10d9e1e444e18a7113b61bd40a48b78882f0c541c5826b1252131c0388d0316f10ede07f84cb178e2a34345868d074219f400f88332a6a2da4284850f14660aec31986d10d9e270c2d68abb0dea3ddc1db42bb8e6a11b415d857516d61894537841688db03745b18bef17fe0d8420b43b795ca03741db83c38a7e2c821cec1af08d903fe5468be10786132c326839d04ce03fc04d806508521dc4110439d97c22a3428784cb0c9a25a428483c30742007c5e380fd08522aec3a7839d10661d4c2b48d9521d52f1e0818a8c887b10fc007843d178e10ec36e87c70ad12f862658bad8c9a10aa07fc21b01fe1e9255dc2770c16016ca868bc28e87166455d874284ef09dc88d4b598b0e15c45ac4a8da6522a3426583a1003e1a343458b69024e0494a3983150716298421584230c661b4436780b50f22270c4ed8a570dea1adc6a58b7896d301ec21584230c661b44367880d164729045674a8d89961934b834771a7562f5a1cec21b04d60e745eb44cb89960e8600f87d7151a193c1d085ed0c6e28ac4db955f0ee20fcc591841f175a2da21d0c3870f560e825b4c77102e2139c284850f21a243948908eb91fc2445c5b483da964709ac125809509ce00c459180ff1b952c8e00f86b91b0e1aec85a4a8d8eea5f340b84771803e1dc43ebc68d0d162a323b8c771012a317c63445818b02161c68847718fae007c3b887750bda4ca4aaf88528faf007c3b887d6939b09fc52647718d1a1a2c32489cd0ee11f5e3eb877490970e3c21147d78bda28ac2fc89b704d605d4390471397f62ffc5f08b6315ea1f5c42542bb8e262c8c15d82b920ad1d4e20b8753095e1d3a67ccbed17fe0d245f74c6b8a1a017a58dc64f0ee90ede58d8b27076e2c62428c8512d1d30862548c208c074a6c3014c3784d251aa489c5e912250d5e1ab8c6a97630db4a384b9b8a221c92592cb251ab90a0e3398282939f07344e749b78396296a49bc01f001626da1bcc00f06f107963f181e48cff276c49b43ad875a19fa48bc9db122d2b5e0058ad69483073452049078062241a0abc15705c929961748a6494e718ec2ea44f189e216ec9a1493b94e6535a212c63b084a186410d425387c230da127cbb104a6093a09bc13702f50d2e1b1893b06962e6a1abc35706960d9469b424d84b23b4c126844d1e6d33a610a842a99b712bc9c14c85990a4392265c4cb0d293346495971e86a324ec66c835118a50a0e141966e8d6f1ee435b980a94a716045294ccf895a12bc5894bb19762093a60bc951131f263c14544cb854a132a3d2c1db005a1e92591d00d057a4762428c7bd10a1132ea8a84ca8ea746248c687510ea649422dac5b508552bc60d796768e273fbc8b944cb899605c46c344cb82e2087c06e871309964462389c21f21a11a3e389869915e1132e3a89120873b08bc60b412b8a0a04aa07ac0f505450a9604a85f52f8a040c04a85f52f8a139c0b88e7700fe0e1c591839d06d61a3c2fc8a2b054a5eac430830d06065fec2a98749201e145c6438bc309952c8e04a8171006a0e1c5918ccd8136019c032877a964731a404a498d833e1f3c94a47a78b8626343d342a596460a9209fc66b07124a4409f8b2387160b5c4304ac396462b0a618c64f186131c614093f298d317d46384b6b96de14fc5b54927924e0b12572c58915c92f6e93d8094891f1244263848e8d73286c35c929496d344843cf911a934f1aec70745659d5e3cbc06590a28997493c921916124963bfc265903e84ef3af40658f4e82e3269c08182770aca1d943b68125024e02540b885f50f565bf41974565812a09dc0b885f52ff109de4d38171012a142407e80351cee17d45ed830b2b6e48fc34785f90aca19bc13b81f3201e2da25edc095134e05c42fa85091cee0c545ed82d5201e2da4bd5868e96d3321c5b44bdb812a00d42fa83c9024a269c093850902e239dc00f8879201e2de464397ab16d32f0c88d48798852011c71084c710f2266a4fdcccd2265269e994809492633b943c144f19cba04f45b4443189e22f6a0b8c171012a00d42fa83c900fe193c20f83071bf210c23f7c0e5092510c63f78bad1c1e10c2374c1e9134d071e39f921282e3025401a8e77003e17d412583cd00fe139c4fd826904ca03f41898307043648fc2fc8a2b2dfa05c41538ca517ae24c401b81c7227643248949109222a44dc76186e90a9a33420e3cc69199e3afc7a8802500c2071a667cccf0e9a126406e4cd18a3238ca667c74d08aa333675e8fe50bfe4412634d11118d255324fdc0950bea1a3c33789fb043532964d381f893f7049c4fd826a870b438483390e721760e1475a4c939d7241b488090c1070a445a5edceb91fc2440488d90c122163d2488b80270076) (ReplayFast.packedGroup 6 0x7b42ea85e31335039e00f85610ef6225c07280e687eb4f345f743e3a26a327c87c43dd8dae18fc31989a10db24afc35694771c322c02197c649065d0f0e4d0948a876f2f642b98bde8757116487e43a195265b82197d49f0ab10c3e4ea85552e0614fc2528d3d17750b6ea508a5c85a3193c21542ab98da2e3a0b7c16f01390a8625184b72c0d0a2e2c383a083872d0c4b6416f975a018a07fd13121860adc7f140e3af1219b4ab6843e8113027c018816e80c703fc044876d0eca1dac32485ed00ee3ccc14b8a911c5a19b44e58389005a381470a81c30756387c6ce8ded1c1200e4821802900c621b443a87f11056038c1558dff1226373a144c8610c21090657a84a517e5022603b9551048217cc39480ff0482109c03b83f3003e0a241c3957512be0222144c65d0d99090607f80772bc64ec434a4089899a139c081809f06fa3d0c0448c48846f1fdc62941bd9a02129458f41a9a75629f414440ff81fe15720b3d047108e3a5207fc0ff027f01dc2f995510e4503fe03b801f085617b431986d10d9e04fc07f830306fa0a2c1ba40ff803e01dc21586330da21b3c211813f02ce17b41f98315070e06ec0928adb035206f41ef80b50cda03fc72841bd95b6007c2338a57037a0a841bd8241124a205c4c28975046e1cb456f82db05a10a8608080fb02be068c44b8a1b071d06f649582a0835301dc21186cf0da218cc2f6801f02060dec4c581a907ca06f4166866f0fa106a6368807703510b6e2b280cb29a10b467418f170af23cb2150d74104073b945794167a8da059c101413f884610ac36786d100ee0fcc00f9459062a0e2c08b82d1107e19bc3368861027e1d1c09382a1020604044ee83a319a10a8604f805b07460a82168c6cf0da218cc2f681671ab229b2145c13b1c5e2ada101c619101a131c536830306fa4c2c42e41a9848220fa0b3c5ed03b651b40b3802d0169059e0ed802d0cde218416d8a7482572f345ef8bcb301e2f7207fd55102ee04ac1bd8599284e19b494d843b1c561e3c42a409d8d2a01de04e80ff076e01da07fc09d00ee0c3c07f832f0c9e5e6c618842881ff01dc0d4809d0c9e0254110407781fe02741018167035248fc1348265003e20cc534828b042e088401a80770c7626ec0b580350bea0ddc55780f1139e07ac61c4167840606a404e80ff04d2099400f8166854b60fc85a428b8516085a0b3c2170846011c11085ed084a54d453488332dfa557c728929500ee01144cd81668517076c016883314d2501c0dd92d704421efc1458aaa840706a404a927b03820a920d4c09d0c9a06a411041fd8d4a0dda0d4c09d0c9a06a410d932919d106a604e864d0d161a3407f8265003e086c2148bd70c320f8c42d418f878603720a4ce991e1e0adc766410f964624e204ec18f013a052431b86490bda043c07f826904ca0d0433e83f3003e1634aaf96fd190e28ac3358e4b035220cc534953512d601dc3cb8fe11d72448415e95110e2600dc4cf41a99cbe46147af845507e9063e04e81490c9217b408785c51cc6557c24786ba8293043ca9a8a69106602742f680ff04d209941a0867d003e5fec34586330da21b3c56893ab0baa2da46d986f5031e4ca41158a97020605220c7c6cf0da217b40fe85c50dea29d44b88a6115920b8a0a7d757249d027604e810f01fe09a4132801f029e20cc53487752bfe22acbd18429085648fc01a851300ee4a54c0889bb07e205ac97f414f829e043c07f8735013a09a4132867d003e10ac01a8e77247e26cc094816b06ee4f7c6438bc304ee063a0a7c10f01fe02741348265003e06ec094842b247e053a0a4ce5f15c22c1c57b8af9035216443c0846c813b0524345868d021e007c04e8b688293043c07f873530860b444b48ad10d161a341348265003e20cc5348b6908524ca473b807f0ad24eac26383e3178624e413b822b0291063e5e28b06821f03fc0c7810f06e2080c2ba8170840703fc0878371031e17b4132801f0d1618cc32486d10d9e270c18a838b14c21bd437b92131602289c08193290845043e0c7810f0aea132a087c18f003e1a2c101801f031e18cc4e186cf0da2192434585ed01fe09a4132867d0b5a0e1c1b58303021e1bd45198a75264a0f74375843d0b361cb45e08506887b03fc134843d1802126422e8484887b041409380ff003e18cc4e186cf0da2192434585ed04d219f420f8e770fde10f43d38bc304ee2b2c2d18aef16be2cac59881ab2dd1168e3ef853f0b462cbc576894d16ad1bae06e818107861bac05580a30dda077479680cb1d411bb666b94c317151bae06e853f195916b61bb8e4506290f76772881c865f4e340b8418f831e040cb83418f8b5a02542fa86eb003e5bf41ee8a9906221d8c3b4818f065d1bae2d682a582e20c4415245ad93e2007c3eb85ad062a045c07f826912d2610c174842b0dd6049c03f93292426326443c8bc3201e09dc45489308dd739dc21545ad803e1a3407f836b0606511c21594a300fe26ba2bac76b2709132e0b883870f5511b657c8849160d0ede32782208597144c99440ff859603fc63980ff059611b41ee801f0996099c38e95150be620cc2fc851102061754402896328ce2f0c1db44cb859628e407f432f833a0cba236c2cb01fe02542898c7285970b2c9c680fe85970b2c07f801f00f6076c01684171386)) (q (ReplayFast.packedGroup 6 0xfd200ec001016206e408080fb01b60cb4483950f10ad00065279293011a00a400085f101625f12000c1b9032200a405881b90016000400e8b9d01b6024c08480ed01e603bc05b84dd0b7a30842cb849c803b002cafb82e9016206e4b548313300a60ac06f88c92aaa1cac05980b701e638dcb9e8df91aee30844bb8cba800300a405881b90016108c30680011c324bc400e831125d64b7497697f32fee1f4c9d2940b150613742cd80f3076a13bc5de8507186500760008423005202c406d80530126007408440e98f661d5a029c1b9274a502c464838f01e62922000c02908460fcc0058095049602c40dc80c503f65aa4a168313042a191c06d80df274a502c49a838f24da145c07981c70e4e0c740298001087a0a92000c27b090a000422d8801224e431c90c8320805300a4046c0db016237aa014c1b90322053c279824b016206e400580c501b6037c93f87d3011a024c05b83c7012a102c2ec80e906060c442128109150259b42cd8c2101e6403c459920100523bea074c14f01b6024c05883c70016025404681b901be02cc4e7927f01d209b45ba892e81d313cc0dc800b029e036c04980b1078e102c04a80df016e02343e982e92a1e098c07983f1125e03a45cd88b287e31f4c0dc927f00165a145408c1481d302dc1e3840b01d1053e279842b085202c40dc800b01b649fcb4f87d3274a502c04984c72f8a4e3480785b70b7216fc1f892351192210407987bd0f861cec5248d5526f20dac8428597177a053c6e444f3816206e400596a9285a036c06f927f0fa602dc27983c7012a086c40885c1169113ce5eb842889b703cc48244d791a643ba269c8f914b20e8a265cf851255128ec159554867f3a3c56c833e874b522c495402980520004403880310ea20941df83a509e50e562cb8395051d1286b39870917fd123e2908c1e884b02c446643b589b616f2074c3410016196418a966d06ee0ed44618a8f01d10fee56082208663598c9208c60863b179c81242ed85ee0bb4631414980761e8a058c1030162045c0dc80db0716206c00583312d0a0524bf9940b1335052618e814908550c760588117037204a41fd80fd01b6123c049824b0662052427387d311920c74212448f8162045c1c580db037204145444331ad5202c2029cfdb1d6e014c83440f5866203d2058c0b103b2036c0dc969f26fe293c40d8b28836b254c0da412b82562f22233d73d2a8a102a058c0b12d8111562c3845488770bac17c8d2a87c7271c66942ab9e0a3a4c15b8ec88163002c0a480b104fb025434a40b181b60524273800b0162092c04980fd04fa0e1c18683110fa61dec4d185bf2fe60c742da840b084909f606d80b101260234125814905560c543e9827d274a0f8c53b895f0eca1db432186370ce224ba1f1d3a507e603f40a484e70016175c842877b134610ac4cb876b0a3509f609287af062a03f40a484e70372002c13e84250c52568c5408c21014509f63a5814909ce06e4005840b0d8a1dac39583e32b4609f4b9e43e39c0a38546cd841107c510962eb89a908750cfe7658e8f067e109415b83f724550fee0a4840a855703f406d80b104c6024c12582e90292139c0fd831305561f4c1fd83f3274a175c3bd80b3126a268c21185cd0ba20e3c26e938b068205240fe84e7001614542688467180250c4aed4467942a2f0c21e963287f703f4005980511910d462328aa4855703f410d81c9119102c60a4800b26fe02c405980b7133616fc1be830d06225fcc2da96ad06a106d615581b4876b0734b7389a2867b0fec7ad83b5067a3ca21f1cd9f1b6e1e1c6cc4351861a0c74bad434b86960d421cdcbc31cd505260dc814903235a7c09441498206144c27381b90016049408280fd0a1e142406d80df0fa6293c05880b3016e268c4e781c90b9a16fc0ec92350ace0f2454483f3049609a4233841f1bf20e6c1f18507001603140a4843d032228921f1c1c92e4612b46494149839205241f1803b091e36bc82a8449206d123e784848f0bca49921cdc39b178610f4922439b92ee0e6c256972288cf07641a081c90436403c49b8957210a119a247c5e91e1111b6a86837688cf181c4da44558b122e5a21fcbb50af62ee2212c4251d2110f62568c748877268c3bd44259d8e0adc77c43e3a2b640bc15b922c8737459c92f82b720990cbe4c88dbb13c9070e6c48bf082c712b464740e9983a30940748b6681cf320c2bd8c8880e3041403881031b82039c0b1837706fa049c092816f023e26420b1c0711b8203c4073816f0fda0e6c0928303054e5b2c0e191e50d621b5c61a842280e305bc00f832f02c65a7436b86330c7e01c4212842283db0e240a38929151d058e0b780e7003e0e1c3f6839b0dae1b6495486330c7e26bc4c380f30a0a134c26b8103024a041421183f1001e225c020899d02c607b21eec56d094235520f6cbc307c5039e0f6816f0856049c09281031b8218fc31980e70a2a4c5ca3b83dd11ee29ea1eec23504d9039e0f680f102de5a741979459020a0c5416a870f0846040c6e08599020a049c092810301ce047c78c41ed82de10ac197801f28b210ec28a8071884603f408281272d3a0c5431989a107ba2c043df84c703da242c4fa899b00e220c221dc16f2d3a5164211832f085618fc319801f0a0a109618a89a12ab62c0437e84c72fd6) (q (ReplayFast.packedGroup 6 0x22472841498d9e1b443258a86828b1b3c06680c10c96193436885ed028a2a1c1874145819a19342f693f1028a1a5c3368852828b17b4005801f01821a2c51940e3819a193406086d10d9e17b4005801f02921a2c0c386f7102605141878a3301c50c3e968851481c7033400586cf028a043c31a830f0c9a2cf410b80e306474fc413f8540861f1b3c066810f0c6a193419141458d9e033408786350c9a0c3c0a283238646085a0a2c0cd0c6a1b3c0a2810f01c6085a191ce4729aa0ed2187c1490d161b3c36880c1019a002c00f81870dee17b45194145819a18d436785ed02920304368800b003e061c37b800b003e0b5c4ed871f1c4606240a2889485af166408185948293043c06686350c9603042f68c570f220524143d5510e91052600585ed019a1d14087864b0c9a0a1cc4a8b3d28524b44b9e910121a23f8487a8eb90a8e0522143c0c10016007c2f680cd18ae1e44501866f0c9a0a1c10b42278a8a2d3c72c410f821e002c00f86cf019a18d432680c10bda315c34b95510f2219b4337874710f619340058b3d0e8e192c326800b2232251c00c825712e9043e11380cd0c6a1b4436785ed0016007c345810e844f0c1c066c0cd00160b5c0b7841f00ee17b411386490182315c3c895510aa201fc6fc42d78016033403b8054844f0334005807700aa089c00580cd00ee17b40b7988706fa040cbe24227844e01fc0668227083e37e411385ed26ea0c8c337800b019a01dc11380550da2030443086330c9217243a482d72522154c20f866d312a0f245fe892b09ce002c6498385310e040c18743c980ee0e8c12b8c5e871b280c2964323801617b406682fd80ee1a5a113c0cd001601dc2b6419b969634bc17e8afc819b030436886cf0bda002c00f82270d16066c3e180cd0c1a270c4ed86f724261512066c0c1044e1a2c0cd83c90d9e033420a86d126f103361c680c1044e1a2c0cd824b07921b3c005842f07d2099c066848d2f4a4b942af878f0b1e439486f845921d5033603c8b3d246a43d48728fe12146442c2268323168e30a46ba8d510fce23fc056820901990c8e1f68d47166606bc3ec832287db0d241ad848287d30f2411380c10d16066c1f486cf07d910be367841584d20fa41f6c493091a01bc2af8a7a87d30ce4c148a7a871b0f24b9d42e3968a14fc5a042278bda1a5c06086d110c25e443b2805483371b442f6800b003e1e443fc89e30cad0306060864903360e2c1c38315070e0e2c49640c183361b3c00580c11c1e067c2498b3c833738540ce819f0c9a192c113944d1c1e2b5c0cd8b251952557470142278c6a19340fd802d0d9e002c00f824b13860e346d5803905c60f2470282271bb90f262f692d085c738542088da505c638121c6c00b003e18d44e1824b0c9a07ec0cf86cf167a124c1718e151c0a1024702802d1b3a155c6e742278bd60fd20cdc94723ca1ffa060c0c10336089c70a8d9d082a383a113c60d0bda195c02a87650da2292a05ac60d0caa2b5405a419b8c1a17b432b80c100aa1d94113860d0da217b4005801f0baa19b4430898d033609541f642278182172441f419b964a257c5e840c18c1a17b432b86d10d9e002c00f824b13861a2c06084c705c601ecb9d82e903360fa42a289db1afa2024113419b85d2092c2f686572d12066c113c387005a257c1138afb085e18a20cdc76b0e6e17b400f80e10dee1bd405a89db2d1a066c94a92e517aa371c27785151af62cfc2c3827685c718342f683c927e2001471b83ef23ca066c0ce8891252903061c6851b01821bdc30b4287850e1b4436785ed0c1a2f8c6028e470e720854293852514820b8a2dec01d0ae916b62f285648b4717c4be245978822199a0ebc5e9004e0af410481d68aff17ccb18959d14be2a2a203c01f0fdd08362ef820d2572101c2bf458d803a01da2c0cd212bc915ee00e888c8aeb05cc093812511ed15ce5eb82208adb05bc02a456b9c7a49722b3c07704e9025e04b83cc8acb00e40ff83f486970e241a58e028ac314cc29787bd0f8615ac42f44018802086a2aec37b158a0dd22acc5bb0b6e25946fd455584420152290d2cf2a1a52aa10ec21d0c7216ca28dd4972f05145e05192a916791376005807082b7056c5bb801d15c62e1409681b502b713740ad44f39e56219c4078899205a034226ec01d09e62e043f68b8509ba4de2279c01d09e62e1226ec7df06822b8c0d784dd0b0e16ac45b88b511da238c28b867d16e61c2c99887b30efe50a45bf8b6105f61ccc3ad935516f6186c5be8119293e52d228bc3410a2e395a279c4f315c6161c26e81af0d0621fc3da80150a2e5f345c145178e162dca279c6830b0e137400e8ae3035e0d049fa87b50d4d137625684af1702002c571449d909610aa210cf85193a10841514449988e370c5e4443d84de61141198376884b2a8c4df409b803a026a13fc64d0c9600620e9c27f03a50fd6013959287e3072c4be8247048a254442e43b59c721c6c0fc4153834e02140a9432d995e3f9a190c7bd30b90c761b88274832300d40c8427b8cee09120e3c5910af62ed20e2d187266a21120dcc7b72c1d06462f883c8829f114c8f740df8bea025205bc449221d02ce3cf87a1227902c689a879d226d024e29286150de61d22046c38b070e0714a98892c803b293c00e405382be1b72014ccf90b02) (ReplayFast.packedGroup 6 0x41c087813301f2035c1258107021e38140fd81331c2a03e420883f7033a1f2c28585311b4e007408189488267041c3e58dbf1c2a10043b58a070946484c13f410f8a265f22083d38d03f6092c1f9802d1c0a373c2eb85eb1c2a13d427585651b5a136c6d840f989ce144c2eb40eba7be51a49f640e3803a007c0f140b586ae02d407140e780820dd2071ccf318c20d1467240b581f20d4c1af8cd88103007410f406d8066584a02ec4af092e2c3a001c00317e1010609d83890366007400f874b01f6040408180b506260c2c092885d12a22a04020806d1252017407180e72cde288c13d94c50b8216e42e4900f0cfe1cac19d817302ee0204a7385432f8a109a073c0e3016a04941c48101003a007c0d980fb027601044948313061621744a88a810496049402e831302061d2c80781990852150a071c0b5024a2174020806d020203ec4a8831102760e2400e801f0ed6038c1b7823501ce05d407580930f16279413840eb82e209d2073c389016a049442e810101f6254402080e306de092c3b5801d003e06cc09d892900ba286c0819335145a283c26f80e70f1628d435d93a32e760afc15240e78eda1dac189830b07122a0400e833b01c21cac35f85bb0c9238a428b84ef091d038e036828304f60382020c1b3016a0c4c18583890276040407d812510ba2544540801d003e286c18881030e9603041b7817302ee038c4cf804100ba325426f80e70e5630b4c1887c30f7619d451e8f8501021dac0874081a01e0202073c0c102ee32541b781730276007c3a585c90b762a5c073900f020e02043f486910841039e3c48177192a05cc1b78389003e038435f829d0c923e149d1973b01cd038e05a830b018205dc08080fb024a21744a88313003a0c441b7817303660e2409d8a81003e286c081800f00de4f7c0758a4901c61dac3b6838f021e2a5c37a86bf053a19247c293a308ce039a087c01f0e5630b43c58a35228e10c2071c01f01c61fa4083872b185a60c43e18a3d2c2d041e2e485bb23fe2a52075d34916722a5a071d00f15620ba472880e31f0a18bc09940e3a7e25b1448440b581d606cc1c4813b0202033405a8103003a007c534917b25ee030464a836d06de05cc02a8379020e2a740718cf119c62152083c775263e47fc42a40eb83660e2409d8101019a040c03682390466247402a80e32bfe1dd410e98111021038e5608054819b007400f89ba816b45ec05a40c182761be419b40b582ee040c08080fb0366007400f80c114361f844be886b02ee1be403a80b4818305dc301886b0df202d696783331c4502061db89fa80fb0adc53c404f8cda09e2014c02b040231e2001c103003a2bd425580b5035e03042d388b711462fd41de80cd01ba00a425c97a317ee12f45ff804f00061bfc27f404f877a1c4427f402997ea0ef400e8af5095602d40d780c10b4e22dc45184fc8007033406e8bf5077a007457a84ab016a06bc06085a7116e229c44084b92f462fdc001941b08362fac30d830b0ee9000e5fa80cd01ba12e4bd18bf709762fe425f83f32d222ffc3ec83bd003a2bd425580b5035e03042d388b5111622dc44088bb133226541eb83d50a3e038c03e802901021fc4001841d11962084313877d0d3a39344634029803a2bd403e8bf509725e8c5fb84bb17f212fc5ff87d9077a06bc2558999132a013c00188210efa1a04535839d068210b4be694270051038e5ff8bf5077a2bd4255964708de1a0c344842d17f62f24a1384d9005103365fa84a10e962fd41de80b507e65a4439292108183161c5ff40b587e6040cabf4093819a19342f692d1020e1b3c066864d0c6a024c05a8227001604d459e843701d61b44060801f030e204c37a86f701c608542f6973b02920c3c79887a9021e2f520a4c14509de1ea42cd817717a905162578b3e826b03ac36780c10da20334005801f016a061c37a864d0c6a024c083822710261bdc07182150bda04d431a800b003e276c326830f29ee09fc5e09244826b22345ea8177021f0c340fe4107819a038c10a80eb0d9e1b44060800b003e02d40c386f7012618d432685ed0caa625459e8107021e276c38f8e23032604141ee410f8b32371c0ba826a820f1b3c36880c1019a002c00f80b5030e204c37b80930c9a17b408340eb8d9e1b4406080cd0016007c05a818710261bd437b868b0126038c10a86350c9a17b413287b10caa625459e80eb05ae041e187832281d71c7c0ca828d284e04d205ac093019a043c31a864b01821b442f682871495024e06680e3042a043c31a864b0c9a030436886cf0bda002c00f8145016a1bdcbc385d5136e270c47d866d10c2024c2949895067209540b2809e816b37e42f680cd0c9a4b4436880c10016007c2f680cd0c6a02d42ea88610a5619ac33689b713860514367810f0c9a052471184e703f6007c39597a9020e1664a1397bf06f62cf41d189d72e7603aa083c16d02c2041a05ac1450d9e002c00f80cd0c6a030407182150c9a1b442f685c90dea5544166873f071a276c05a92e51b8e2f520a2c6cf0016007c06686350182038c087864b0c9a1b442f681450dee17544db89c30cda21840498529312a2cf40a4838527e25cf41da89750aea32121dac7ff14a231fa1c2c4d1070a51fc4ba80e7076a2d641fe9244876b09dc0818bc281cf2c340738276870b))))) (q (q (q (ReplayFast.packedGroup 6 0x7450741c984d2160206fc68d01bd070e1dd892e837b07dc2e181c90b6e263c0f841b183620074578414d87fe05320d4c1af03c9063e12581d08237076408d4137839624a2000c001281d04760028252820f138c60b40c98b8e032207fc2df173501e60c1922680e3041c36d406f83b206cc09b40638a7e301c61e980f181d011603186d700de136456898871c960114a2c836b01fe01c403c83870376046440d800b281d01e6c4394590fda50a45688e4b008a01bc1b584d901fe01c413181a900f2186c031834105d2037408e818f0d361b620c7c0dd0d26063c0de41a98d66133c0d441bd99c22e4c1c08781025e0b220c7c0dd0faa063c5f68ccb194e14fc491418f81ba1f54349952b11d614fc3ae411d97fe335c68a87df0a7e248c95f8cb081ff037430d82e928521fb41c3800b0dfe4e2c4668aad0ebe1a6c35986b10d2603fc5cb8b271a0e34540d3811c81ff1f543ab88eb260254ac6538bed19962c64bba8cdc80e301bc26c945906d6011403194290fda621c005801f0db24afc4d092a92ab61abc356895b00e218fc4c380ff04de1e548e48c8b002e0a8c3a1845513f2141c6e440ff80e2018c3f686d90d5a4aa495f806f28b20dac0dd826f0f2a4efc0078119093901c6c43942900c61fb436c895b25524afca2c806f06d601140dd800b04de4efc08c8517038501be725804500c650a43f6800b03c201bcbc880ff0db24afc9548425135a5a5c61d9743081a2c7424d8cf480df078402280632852392c3f69887001607b499c806f2fca1b644d092a929161ab421282412e8212bc0c7406f83da18fc0f08ad100c61fb40dd838700161b64954955b0d5a06f4038801f00de108c002800f112e09140818a471f0906f6022800b00c61fb495481e128b207b436c86ad084a392c39281bd01322ad20f6c06312b90786031895d03c20114a2c834115a20ba4630800b1612392c06e85a907e6018ca149887267211245db906f2fca0f0c50641e19c96011406e9887189e002c584942917920b0462a40ff8b3e1fb4005801f0be2261c36c409982ee166a037c4790939011603187ed0db2002c00f81e10c7e261c35686af2ab64aa495f8ad128b206ec1c3806f119a1bc423c80ff084612740228005001e0044081820d06d607b404c92231e310836081837b281e1e5207fcad100de144c466406f83c218fcc43942900c62684725945900de5f94a4580ff041a0daca51420db10e5164725942900c61fb436c895b03c218fc03789a12fca522c07f86ad25524afc568800b2c8a0e1c2de94a30842302402e80a3041903fe3f686d90016007c35692bf135e089ca808c09048603fc28481730995089e01a8509270d01be03187ed0db2002c00f81e10c7e089c4d7800b15a201c43f680630db21abc954945903760e1c211804501e6543c037815f0187166c147406fa5524afc00588970346030c0378f18844f1fb403192a913425164c4381bb070e5b2c96792130846225c24e41e1b10e50a403187ed0db2256c35792a91c9651640dd83870016167c32b938b0be20784b9e8707064e089c38c8ba3055610444bb4227814627a4204974083c350a4725859f271650a403187ed2552392c0058235310e50a403187ed0db2256c954800b167a028a031c1e115a250a4725800b0d9e089c03180771bb2621c72594290d9e089ca2c8ad100c60dac0058077081634745f840638d621ab4367800b0d2e17d42f9806308162fc411acafb184e3074614849b0e164482113d8872852256c5688d0f043f1ac4356800b167a05bc10ec0771441083657e89751e92056c0428af28413256c36d42018c8e29ca0f1c66f04ca0cd449241e18126511a0d2c20907e903860708054833f0abc864419d803a05ba0ccc09f1e85065eaf193b0832744ec7aa91091fd63b0c6e2820c830f02c45ef41719c722cb2059c021112e1a648ef85608163213c05980b082db11940d2416587e6119a0a4c03102d2023c06640f999be33ac1a48d1081af29d43599338811b01240188ccc8093007402480d7011a0784702888d01f104d6079962281af02340ba862c811b01246e08e0501ae257c6e7802f1c3e37fc70b84fb2b06209c232844d11a2387470482d32f421e7c701404992be007404680d7070e012470f8389071605cc70194a319f20ad46ff408d811a1f3ca0797a5134d01260b6801d0e4205240b68e15033a1f2c02485310b0a007400f81651b82023406b802d03b600c40b98135011e1d54615404982da317c0b28dc101ae03ccaa9926d2a1e0124aa58135140a385c70e87a118c1012600e801f005a076c0ce819f012e078c2dd804907ca4d0a0b6c08d0f8e065c284850f020615a452787cf033e5ebc94a86bb0735059601883c70f8e1f3c3e081970f960e1c284850f0ad2040c59a894b1786390a0a4c0d70f821f2c3b785f10c9e4aaa09ac389070e0d5c480408d805a076c09a821b026a035c04641358f9e1f04083c0930db103e6704844f1c39035e01680d7020e04d46e78e1b1c02367407c8e150e96106442c88cf093d04d608380d707160e1c17495470455041e083876b2a69041e06b953501f30e2c93c802d03b61f2c1c38b0081af00b40ed82170802035c0fd819d0f960e1c3b58a07020e3854298872502060d2cb3f80f88267317c0b74107870e51aa06bc1fb0496) (ReplayFast.packedGroup 6 0x33240548c4b00b232fc012801d162a02ec66294251712010465a801d162a06bc6648353096a4fe205dc01d162a016465f84b50152312c012864b285232e41af97170a7a390439d8cc2815300940aa80a9044a3312054c0251c96007458a8cb9017632cc054829505d632aa054c059197e32e429e8cc3195602fc0548b88817f06cc97b40bb804a392c65c80bf0176331205fc3d1004902ee0128059197e007458a80bb171201045e99885056a14f466140bb995602a61ac891e810f0bdc6554059803a021c03b8059198a009458a84b70152193c5f280bb1972398c88f802505d21dac47f91210f36332205dc08700b23314012801d162a5f34114836b171233241c78caa815302a45f28429098e403a054c025062627c458d4087803a2c5402c8cc5004a12dc0d78c4b199250945c48041196a0d4c9fc4059804a192436b8cc9004a192400e8b150cfa01dc62587d9035e12bc2c380870b5622d4445842b077611d2012c059004a32e202cc01d162a0164030c4af017501666638025073632e2012c045198e009465c839b198a009465c801d162a256443288d910ce223c4078061189606b40dc83f3198e12c406a80870d0e0acc067869d01a21b1c50580a9014e031c02c8801100e21dc43a88fd08ea11c42b88432817723fc2c38cc880c333246628683003a2c5425881b900ee447a012ccc50372331c4fe89ff003a2c540d784b7073a2f9431083b305d20c0ca438cb31956330c0128cc1289e1f2405d40258e620e0c31084b7035e1f7435082c711360f4cac88883004a235c46e804b109a23b444c810d0eae1d6c253870d0e0601842a7866503be1fec167878481770c0c9a781f3023202ec05f823a81770f7c6fc82db0e7e4d3c655801d162a05549a480f3017600844cf803500622e2421392f1010a12621d9ccc7198a0e745f28621003a2c5425b81af037632ac17d948725ee330a1ceccc7061a06ec97b8cc30a7e3324392965f22610e3ec278cb48373331c65f8549197e331c00e8b15035e0e3c662839d07662f940dc82fb19550ece6638cbf061a007458a84b52a2a0ecc625836b30a232ac6648cb5102a2e221d9c61f003a2c543ef94ff1172236425a868519910e7600e8b1519720e6c490438f997e331c0228cb9071e007458a8cb9096a61f465540cf803a2c540678c4a87370be4655438f99560d6c66441799a1a50cc6c74029805205e2059c02901650e3601488d4871700a42bf4389805215820e2c02903890e1e0148ab280a700a402940f5805203d21a3c029068d0e1601483fa851300a414443818052377a1bdc0290d6d047e014811e86f300a45694357805223ba09bc029026d0d2e0148940869300a45734345805228fa1a1c0290b650ce60148c64866f00a445743358052297a199c02915010c9e0148a28864700a448842ff8052225a17ec02910e50b86014886085bf00a442242d9805220f216bc029102103b601480ec859b00a444f42c980521e5a161c0290ef50b0601486dc834700a40d142b5896e5c5a0dac07728fd039e01488d5049103868558bcf179a2f245e58343293101f600393e880474ccc0118e8101ce5f3401180b526664c5c185874b1b0e432c87490f11fb2439c2f484ed0dca1c5c473882b03ae3ad2011c2b506161dd4999829f0616007400f80230c8a0152011c2b500fa039cbe68041036a4ccc185873d05861d2c3c68a9f01c220cc0fd8ef5059a361c87790cb1fb2008c17f847b2e5d0ad6999829f01ce5db4185801d003e0b24160860f05ae175433982b485af00a43078a670f2d0b364b99466859317bc160c30b0aa901f6999829f2eda0c2c00e801f0582184c03e86690be61752160c30b05824c7c40487e90d290b06999829f01ce5db4185801d003e183c2f685d5136e0ad6419946681cf392c073837c856706b435080ad09e62562070c02901c10a36337801d05f9090e610800b167902e6014824704862afc05c877a8373582430f84b30371005e003801705190aae10b81e90442024ca1486b3003a138c53493ab281208bc4cf940f20410a7601481b313a10a36374891a850f4e2404992be844b192c112427980161a3434587e90126007c54a42718d6201c20dec91d0379098e03b893284ab00a404a857e84a71b5c35d424f9c724abc9b5424d85664832122c6b129aa39920f2c01d228d076e4f5824f049a07941d9407d935627da024c02703fe106463c402d8bca1682014c02900fa387a014cdcf12be012459280291b7a00ac12a8e1b27ce208c3f982531c02091401681db07160e1c2fb810f2fae0c5470a83f3299a31f203ecdcf00922c9412a8e1b1b7a00ac6e08dff048a00b415b86e71c2a1d3403e82e107e613dcc128e16805300b412a8e1b009236f4122874b00520fcc087953084ab36741228e151b8237fc0248dbd005a095427385090a26384c70f86e50bd20adc17085490ac909562d1824484a70ba4a9a4245809238146de845d1c1d09063078e2484733d4c065911e846b144c392420d803a2c12103cc0b106d07de10385da83db024c9d841e58cc211420bcc2d9150103a63d680e882c7110428083cd000e002465b405d82c6002c02e40a180d205e413180a083c313b475241d98092241a08ec0490ae9022602480888027004c08e40ff9bce03fa05dc0bb2ed100fe01f89cc83a3)) (q (ReplayFast.packedGroup 6 0x24c33e807f01ee403c16a96c70a72610c00e801f024e049410f81330a6635341f38a490216284c30c8cf1106a031c2b198811a4504ce00e801f0032391c3f7824281ef03dc614801d15f606bc6098bf105d20c5461385a90d561c2c60f8f7d1016398408192e91769037e03f8695012a037c96841078bda5ccc189822e80ff04cc00e816f00ee17d4131801f013a4e3403f865d01262694083824f1a96610c6d0900f242609fc13b88a92255093e00e809d012610a2083c01d013a024c214801d003e05bc2fa826300ee01fcaa89329051a00d4a6680fd0d72041c1274133803a01dc12b813285cb17b411742d98f7a1f0c3e494d705b1013e02786ba85b704a49f942d3868a1c92130c59104c228c441c42cf8b8216e411742ab88c63d42027c077009e3a8c24642a788be111c889427f8ae2161c61f427385460b9c15341c7838e15f421f41c7838e35fa0cfc2bd033d096e0498247803a0272117c65700421942094c02100aa024c359800b008a29a495293ab2812183cb95822f025206cca0780550c1e5cac09481b3204108fe11f80932eed08fe35993b084631d9c3b0834881f328ac07c419986fa22b4118800b110e0662118c69509ad07ae04483a283d3008436b41dfa52e43f20ecc50d0bee0f1463580772aa1074e27082e5259d063e0788e3482d301dc139415597620322091c0210435044600e8c8681ef2fc4614835b1825035639e8c5a80cb019406a40d18826091a02cc37713220df2010c6410c9a024c01092d113590086068802100161c82010c64d01ee192c068827f0232190495581110126002c01081750112092c02c40d18016040c06840f78c8219340498123255603da091c6410c9a024c96880568043193432092ab00410166005808d02ba05cc00f82c702061ffc09280fb00b20554136929b07110086010807a8223024c3df86b11741024688f8fe10496096c4df811d21c9010e0f488348043193408893a30086008432586412efa024c022812304de3e1404893948247011432681110086008432586412efa024c0b494e7130223e413f812305e505a60c780450c961904326977d0222010c048816921a9063e022864d02224e8c02180210c961904bbe8093272a0bcc049802104ea193408893a30c961904bbe812304fe015a088c0210c961904326977d0126044496893948223044402180210c961934049800b003e011408182f3012207ac21e899a8223010c010864b0c821934bbe80930016007c125898111f23e140228103031e0bcc1b98acf03d608fa021c0210c821934049804329ce4b4408840438c9a010c9d1973a82d3192c320864d2efa29a44198021012618d413f83270ffe09d413782ab02464bfc0fc4123a55e24540ea40438042190432680930c6a002c00f80431336048c723979510a210e49688f188247048c005801f0086266c08180450042192c3268093134210f44dc41238016007c021899b0c82193401080930c6a048c96881688247002c00f8e472f2a178c42840438206011432586410c9a5df40108093001e07a40f58043008e048c86a867b021e038c287852f12f259fc13a832f08da2f0c0ef41238016192c320864d2efa003c02381eb03d2040c02280210126272458b827504de0cbc25a834130d6048c0b4937503b244acb8b83a082d33bac87b84691551048e2a4853d01ba250c6fc80e30a160cfa010c02100160346a078641012601ac32692d1125d0086018864b0c821934bbe80930c6a002c00f817302d2057419180d100421e940478a1704da03cc54d868f046205c2068c1690062192c320864d2efa024c005801f058e26ec0ba806b25a20342010c15d02d200c4005801f0042074c54d81230695074e39c81d31c7100860b4815d0646002c00f94a100421acc16b4021806252840fc95a912f60082166cc8116b60be415041f591e607d2164d28b2ecd0b1e0818018856b002c00f89868567049402a429d824a20d214acf8502e642aa0a0c14102e6539a11dc1b3071a0fc2112c225223e0eac89a4225844a43d422f90f8844b116c531421391ea0a72102c10105390486090820500460bb45e782eb179508460ae813b09a505ae0b58052840b314c5e4812105e2008c62741dfa336400c15b914c828b12a40a241d98a1220cc2b441b5971a2af46bd40d5824a049c0ec40d181aa03420a6c09313c2065c2f987e90016007c3b58205049606d403b826704d24ec44e988c50ba61c7437783c108165c9c0a684d90b360d34508414d8d5e002c00f81df029908160cb87e90ec60b84449402980520c8c17e41ff8b1e1ddc16241978126065a0efc58f12760b1207cd7f10bf226ac2f7977301f217520dcc02703fe3fb20aac3270202286a0a7c093247d043620785dd077d03e633582c881c714241e240d586a2053c90740d18ad6482a067c79b09ee0b4a063c3ef09120b3205fc63101f102ee1bd8e508153040c9a14087921e23a2028c01d003e2544117805080c3403c07040598366038c0ae82fe80a325f40d14025804a007458a805105d20c440308cb880a300947258cb919921f6c00e8b15035a02a402c8cbf17ca014405d861b010e0e64431882f042660341084087815232e40438be4817701640548cab19722f9465f802505ee02ec7208cc50c46436205dd31f0f7a1cf462d82048153) (q (ReplayFast.packedGroup 6 0xdc8608485012354dc473882b0093410475c40379d724464007911d014244843a6805f223e00bc01b850f2236142488b86e50e2a23843fa88e710563f840628419257a4ae40fb90e5063e063c83640379fc2003c05080c5039a446488e91210e9a00bc01a85390bbe559c00e80911d7210642ff804907ea44048368037053a2802062d119223a44843a690d10eea290a050d38d005f003c29c805f1fc243d42059431049600bc517831f137e567c872402f805e014c02f8fe121ea003c20585392862092c2aa402f80be43d47f0800f081614e4333855b10ea20ac017911d01420314868820b055e44849e390c0818b3f84007911d0a72102c87a805f0ab621bc3fa802f2862092c05080c520da199c43a880722323ae42158db52202033c8908485127e03c46fd86c1052d033e28895c90e4a095411f8c04818b43d401785df0c022164bf0810d0e961b0454591208143003c20590f500be3f84a188a2f063e26fc87280310141017e88c805f21ea60fc27a84eb2236445c0e1805f307e446487a84eb222e13d4ae4911a81474e34890405fa232017c89084f709da446c88b81631cee04d422b405f89ce00b601a971c801f446402f9117001e13ac274810721e9003e02f91171fc2446401690d1001e448437280ce801f3f84007911b005a43440519119018a43d475c841110850316007911b0a2217bc01690d11fc239dc93783c5083e447c4df83f322023ae42f280e281470af41579121218217bc2888c90805b003c88d80a3005a17bc288876b088608ba016c0a302665cec87a802d1d723f8424282bf0af241b410a82d5031e156406b831a814704cc016800f2236017c21180a319d205c498485110909028e87a8fe12e76156c43a882b0bd63ae483680a3007206e43bc80c501f105c667486172fd64c243ac848705a61212099c00f020f55a488d402d9d72003c88d8fe12232041c0fd82150b2e41b487a8e770be2143c1e2911f07e600b2083c00f2236017c88b9119020e17c428783c5083e44046fc865e820f003c88d805f222e009c89086e51d723f8488c90f52e76165c65797450146185c354801d01f305bc04840278a225dea007c02701f23f8400790f500be445cb9d855b10da22743b585ef223200f4860951322021834117856f00fe089207cc0270bde3f8400790f5005e434475c973b1cc6210c2ad9431055e0ae42bc8875218243948368807039a03c437892791d02198c16e8171065255bcb9a87670511009e7f0805f222e446489086e5004e4344067c1331d71009e02f800f0ade145489090f51fc2446475c973b208621c44688027218212140678cf700fe447a013cfe12242017c88b9119001e43d475c904310e22344bdc90e50ade1454078950f14f5003e2b7805f222e3f8488c800f01260b2c89086e51d72009c09990d101f241b40518039020e44042028403062d041e306841f020d04ce2f482bd0ea254f40eb40f98be201fc281400f806a003c4429120801f3f8488f85e500be445c88c86ff0dca1e6c75c83db21a2003c41488e5257a078438a90e5090a1d2c07c906d0372007404840f981e200d4307821505aa063c72d890b275607ca007c05f222e3f8488f879b1d720f6c86886e5223221f4450819107e6107c880803b2a26146418b90c109920f6483680f108fe152c2a684771bf6003c2ce910a81c700ec0d2405f81c6017c099822481c7017c88d8fe1223217b404980f9140e448427b81e301c6140c75c90f5012a028c2cb84850df61cac1c38309154d078e099819c81f303e4099c5090b4503e6868805f22363f8488c90f509ea03e41f98e6304a222ac89040f98bda024c07c911900be446c87a84f521a23f8407991212e76094207cc1fb063633b2079c09301f1017e7f091190a0a017c89080f30bda39dc049983f003a078c86882bd0ea207b4b9d82a51af207fc125813283ff44848688fe1057a0a944d8830512e907b68908fe121a20af400f8e7721ea00bcc1f85ed22320fcc03b82510dc60a94bd48ced0dbe25d43078a5a83c7024c73b85ed02de60fc87a8fe10a063ae4b9d857920d903ce02f91210a0a03cc7f09119223e55a487a802f1d72410c43a882b25764394a8789ac80bf017c9c681c321e9017e377850500be024c11841c3a8fa070a0e8c5fb0bfa196a0b8c1711d71043637f90f5223260fc086874d19a9064e306822e82e35cf46fa91008267053434a40df89ce4d2427740c7803a007c07297ba80a7037c04986c1024e049400e807f05d225a402280c706260c1c09981ed02060404b36872500a643c42c794d703a24cd2029c0fb0202040c183801d003e049c092950f02be014c10d832312a2286c0b883eb03c6064a0f6c67d058a065c0e382770c162f0c1bb98811571071e018811e832f2d1c5758b1d16662d14385880a8267024c08540c781be024c03f80c70217376420540c781be011400e801f00fe19f417480c70dfe17cc0858bf1182630a407b8e61101607b46118b672fa2261a085c0df008a031c4558a490126049c092807f201e5b1c6f8810b03da4ccc11f9004821722ac0228969003a1c9416382e3020a0b140858c371932071c13b410b823e182a063c0df008a024c093801d00fe19f40cb831501ee403c29c82d5018e0d04ba689270b1e07fc1339334818f037c0228197062a) (ReplayFast.packedGroup 6 0x6cc01b801d02360494044817b027a04e499a830d0626040c0e2817f2652602c0ed813482ff00dc0d9801d0236049404481c5266a0c3418981031a8604d605a81338e4a028404591d8825f00dc08d8125060e03ec08081b304760b7c2e4813b0e560cea01bc01d003e03ec080811b02d6286c4a8815f02e605dc092831300ea040c10d8573006e00fcbc980530e4a09bc7c2892b0116028492f412d84a6003a08dc0750441043e07d935905b24a0a023ce47023203ec080801d003e011cbca8a1b0409010e00e801f008501d608797510c9e03ec08181010366007400f872502360c34c0e92f325f220cc066817706da1efc151838513ea08f403a820109e20c8208dd75101f604040d9801d003e04b450d811b106603341c28cf10d7a01d494a411b821e049410a811a825b040c087864f0e4a0fcc01081fb003a04b410a800f0f9a32045aa82a11fd63b0c83b835b093e43c4401817702e620940298f551b7244f2096c1030e4a007400782cd16aa437208dc0fb0202007400f8a1b0425043e010810d803a06da07cd19d14ca435207ac19f090101fe2dd807e81b7008412240a384b20932009c19501450046008801281af1d0408d40a3831203d203fc5c90de22b3a02cc05917ba01fc3128c4516de028c620800b160a036c055c17f28a2060c0d088b48147311403f8b6f00b22f741b4932680b3028c62084ad00fe2dbc62280591822028c620878106aa06ac07f40a380fe2dbc02c8c11025e31141aa87d90016489c582405980b22f9c622807f16de007458280ab29850166622807f0c4a2dbc68c822d183201641b0800b160a33c461784a5279901fe03f8c1901462f7406b8b05188a0d7c09640d780fe30640518bdd01ae31141af839280ff31140518bdd00fe0d9406e407f8b0e01fc62080a317ba03e4a2d8b0481f3028c5ee868901f2002ca4140f981462f741a0836d182231143c0820d035e12bc9fb407f80fe2b12051c20d01f2306462280a3025903e607c8c41188a007458281af021a2f9c351887e821b037407c8c4101b6311468c8c110f020d3c00e8b05035e03fe2c39604814730640518c4481f3002c5828c4509b23064051812c81b7035c2578b0481af002c2568c4080ff002c58284af035e311403f84d90fda30249bd8bdd18220d049fc407f80162c140d78c450fb212bc2c385ab117e21a41748c192a5a037202ccc4516de00746208c1919fa2c1201bc1b32ea20b5a018c191021e1dd2004ce7700fd001e25b80071a3e33bc1778d6a800f10ec1f14005806204d4080824b031e00240028035012a0414049840b0b3606d455a84e522563af47f2851d21f1001608287250012049c0928101031e00d40188007000a1dac01b80952762087c007403786261dac725801d04ea09bc19c8c6f30d6039c19a89930266068c24580d68013063c01880db04de01640898221042e183c0828037154200241a184a280130164004801d0226063c0c58ac3001d00de0048101003a016411082170c1e044c0c78035000a07e40ea85a5266600dc0c5846719ce33fc58e8cfb19fa2e42004c059042e00c406d8009000e264415182a903ce043202cc03101b609bc0c7800500b21cd42e293f318e25e0407f80f90252196207fc0590e6a00142e2803101b64fcc0808c6e80b300c406d818f006a016407f939508fa4b5c2f040ff806a03fc205405981fe00d42058005001200c401a818f01b603fc0e68275272a072c07c810100b24cca0e6c26f0f7e1f144fb8c5108164e540e5829b050207d20e5ce4b1b2503fe01880db04de063c01a800501fe31c403d8c8c81ff00c406d8275031e00d4004800503861b1415481cb01fe0a3a0e5c18b2e762fc20e1c2db00f5036e0e1803501b6063c0498add2e7a17b418d85c5184a182430d81cd039604045b341cd896e24620e5c67d0d8e237445d94511851070e0c7801d022606de8a3800e81b700d420587350442063c018800f01b6393a0c7c58d02e104ce137813306ed062e149819f1b463faa0b8c031026b00d44d6413398de0cac52681a2823b00742b3411380420882086c5c913c903e63f5896103162024194835681c7072c07c80f1008a4b5c092812702121cac1c6885d0b92254407183f081f320ec07c4069803a0434034803128ae20ec07883032e5a0fc2086c069021a1364a07410d80d200c40e580f902ba20ec0db80f10226068c50d81078d76003a07cd2ff2ace2514522937881c72f6c3ca40d7861607c406b85cb2689035e8079883001d033e3198dd2818b203454284c68173451cc4a8b3c81470d6c06e40a186623162048d82b2715017e8eb900d04ba3dca024d7b7080d00de2f7822e805f2fc46098c0304323032015c9ad01263132007d119001e4474017802b0e961d3411a9120805700bc01b8e77223619f4007853900be3f8488e85df1c1a4e34890802b28fe0fcc0508049005600bc01b938d001e3f8415f80c504d2007408e402b805e00dc04890c1271a448473b911b0bea19f401a800f0a72017c7f0911d0bbe383401597ad014100ae7f08f49005600bc01b938d2242003c29c911d041622c49f390d1057e092c4ba866f064a02e2050c827104a23443fa85b10b5e18ac3cc879303a10246017800f00be3f8488e80a30bbe0adc0484037801e017c7f0911d0bbe446405091210e9a)))) (q (q (ReplayFast.packedGroup 6 0x7400680771766021a03ac00d00be2ecc01b80fb0206040403a93f1079616dc485808782d609d203ac05f001a2ecc0178053051d017e0178103020201d4043805f2ebe014c03d405f801a017c0324087803a06dc03ac05f001a007403b806480d3097c211406584da05cc137405f801a03ec08081b3003a017c028815d02be018608e870f036d017e0178029001a040c08081b300be05cc132806100ca0f3412f85b9201e039c1248125006e040c0d9838d022e04643ba872e80cb00bc02f8173001a09949c680618052021a02fc029121e00bc0068103036600e402f808f1b5203ac2dc85c92fa6025c1d480df017d017e0d9800d005e09d401cc2670cde088a017c029001a00dc07d8103020206cc00e816102ee00e403b937100be0184337805101ce0454092811702321714a518165005d0186006810302ee03ecaa9826a80bf00740d9803702020584006810302ee03ecaa9801f0646267c135804380a20e3408b83328073003407d81032aa65ffa014c01d003e03ec080813b00520b0c50d800d06de00e409a8274807304ec08081b301f600a40928069026e00dc0208039062a00341b7806501ae040c02f80a9003a007c1618a1b172a092c133806107e6010c083406180323bc40304069805200341b7826b04da05d40294065803a007c07d8101027600a41618a1b001a0dbc5d9803f04d5010e392801d003e018406780430b0a1cb47468e9b143a27643ce829909da059a021c7251f72262402140618e4a59b400c804280bf528409b89f280730404014800d06de040c18180390181010e8298f0d24c616b4848403980d2038a014c00d020206cc014800d06de03ec13580c10f4a043a014c2330199003601b82b3001a00a4534885c8053010c01b82b301f604040d980290346254416f8295001a00e40b981770086040c02f80610e4a0284235919e80c300e4725837480bf00e407d8101006e0acc0d98029034625440068375025e392c9c8987705e900e601b82b3036603ec08080290346254416f800d0086545405a90cb052a0482014c00d02be54540af8161001a00dc08180b5005204840459172805304f40af815d02c200340218037056603ec08181011a8608ec2e497d3143e294c02f400d808600dc15980fb020206cc006816102ee0de44a880290072010401182df016a528c19985cf01c100e601480fb020200dc159800d06f225440819553008605dc47c816103661c94050913121e224ac3ff84cd269e0e040a14029803a03ec0808037056600341bc89510206554c021817711f205840d983110606233402280a1066606dc7f5913d1d86050c83b83f30bca00e41fa400d808600dc15980fb020604040d9802906220c0c466806112a20b0c0b587e1042202c409994a301160034630406180c20a54032406185be0db40348bb08053010c01b82b301f6040c08081b3003a007c05781a312a2286c0148061052a050411d813705060b7c511803f0b8216e402083890ca6403c396406180520184081806501f6040401b82b30366040c05781a312a2010c020802306ea02d419985cf030d018600e801f01f6040401b82b30366040c05781a314362544021872530221da4be9833725e201040118381047639fc807837501c100a607d8101006e0acc0d98103015e068c4a8804300521c94c0897d30082008c3b580d107020dd473a8060805303ec08080370566040c057804300ea00a414a8e6f047500a607d8101006e0acc0d98103015e068c021801d00520dd402080658142022c89b4029803e286c4a881871ffe02c4032802900da326c05997410a6e3282057c15f0422046a03ac037156a010c15980fb020604040d9801d003e068c50d800f2e76260c3658295026e108a021c075008605dc029812b00ea010c01b80fb02020acc0d9815f0346254400e801f143602bcb628f330702403c558800e815f01d4021803701f6040415981b302be068c4a880af0cba0e02057c10300ea010c01b80fb056606cc2ae8041158a04ac0b98177003a007c0aa81d314aa02bc11589390bea02ea057d0d7015e022a0aac725151e062c9ac8a530456435a097c15f02e605dc01b8103036623040aa8380825b403c558412b820601d402181770cda05cc9948e5080eb00dc15980fb020219bc11d4043808601d409697cd060603041818037020601141c3838b0142230c095412d80ea0ba402180fb0206040400e801f02360b0c50d812d0ade4dc40b7812f036e024c205412fac963f3a096c037056600740448ffe8237058409d80b5011643aa03ac1b3073e010c01b81210206432c05a8041105a028486e4043806e0acc00e81ea806f03ec0818101003a046c1748313060e0c3401b80430ade554c096812f04e601d4392937102de0e8c3ff88df046d04be09680fb0202046c092804306f225440d9838d04f604ba03ac0fb0202046c092804306f225440b0830700ea06cc0bd821b05ae16dc9ba417b8206046c1898725025a03ec080812500860de44a881612aa600dc186830700ea06cc0bd8427026e03046a180b5014243c20bdc5730e4a0fe4ba68a18825b010c08080fb0236049400e807506f2007c50d812d026b01dc037c243001d010e08d8053008600dc03a80fb04ea1e9410d4043806e046c092810103660074044933500de04d40219434826b) (q (ReplayFast.packedGroup 6 0x559c009802d0a2614243ba85f1061e004c2898a9f0eea007400f841f0fde041a009c03501e2000c0848087011a0c2c016801d003e004c039800f01ca1aea009c125003a000c08f872b0b9203c41518009004e0e3400989cf058602f4033966e804f05a485b8026811b03c4185872b0b7600d40018109259e4b14016830e810f00b418580030a422f0a006d00f001900b6043802d011a1fa400495690da9023600798252ad2021c189830b003a10a4406812d010e6094ab48429006a143c001810901de008c09380ed091228ea016d569005a578a043d5690eea00b6286802c802b1b2400a405580120152041c6831add01de00e97ae80e70b0c18596ca80df24f402c402b801209d4015406780122642030cff70562414a01ec01d003d00e65cc8038805f1ad494a4027999e003a010c0270ed60084048977b0bde1dac0108a37003a007c0048125024e144c01780e511ea0b044cd806700e623a201bc01d006d00bebbd85130ed600240e0806e804300f402280210ed60c5408b801d003e17bc4f3802f0e4a4e2c0e0875f158e1c940228235000603f4082842306fa4fbc0624007800e2c5a005c00b2ad6070a02fc73d2671014651a931e804b00947258076804b3434046807500062efc00e8b51004a014404181cf010e09846c840259b1e01dc6868003177e36440bc8725004a346404188151a7d009668680770376023403a82fb004a0c0c86e4025804a000c5df8d0d06ce017c03b808d00ea349cc0781dd1a7e0dac0a383332115017e6c6807700062efc00e8b511b220254041805f2832325c0308d3e812b000c5df8d911a1a05e404188a480ef364400e808d00ea356c04a8b5100062efc0d38d0d06b20bdc03b8390812b000c2c88bbe811b02346c88003177e014400e8b510106017a047c589011502366c8808d1ab6020c0018bbf003a2d44c0e836b283234fa046c003177e00745a88d9106c21f6c0468867072d02366c888bb00062efc0419450811706bc1d3408982324cda043c3631a19020e00e84af16a1008e00182268013003c01180090339008e00e8023228d01e62f8841f032501be03c9235051d014e36b858d00461b5c346858d25a21b5c346868b0b1a01ec029808314d2124c037405380f6002c3588fa507f21cd44b3800e8047024c085801d000619f402282e900460c4c162819702460c1c0298127003a000c09281c7008a182c1be9881000a07f439596cb01e2170c1618323194a0a1416b402380a6000c02280230332000c02280930cfa166c2888279201e03da011c003008a014c049867d003a007c011868d0b361444282827914920c5407b8e4705aa26bc3f782430a71008e0498127003a000c09281c7008a021c01187e90411021e001837d058a19f4174801d0c16065a041c4c7101a391c0ab92ae80f30ee40b681de80ef0564433407580ea310c00e8b0300862fea03ac00316d901861b597cc80bf162c055405d896e1f940d6808327b60d7429d8867030620640a8404fa76e2d349d4403f95424ea2019c021098e036a017c0930056611413a800b0006503a015c02f0322002c001809f005e0084015402f812600cc010800b003e192401797e5001e00fc02e86b10fdd00fe01780210c925f940058003013e18fc0498033009e018401f402f8016000c04f80930c3600bc26e80c2807f268400583a52e8200fa027c0930066003c02e802129aa33c4a4b84912612081a019c8f92156092c01995410d662b3400580888067092c47c90ab0cf2002cae78033125d00be4d6805f012600bc027913321f61164007405f809e09f2017c5f3005e1354027827d012609f4007912521f6002c0ce912d081613ac0a2821f288e11742228f512222072497290ed0b26253c04f824b065900be027827d012643ec01780751ea1013e2f9804f0602007404e807703b21fa434b876305c1013e03c804f00be021c3b4876305c2007410e4087810e007409f408780f2013c02fd47f1ea21184007404f801e03cc3b5805f003a024c0274079a266096c007814f28fe443c2258f4e80bf107c02f407588ba003a031c05900c60602034c0f90eea0162030d3f32b16386202fc60d05c90146001815b003a2c4c6518c5d00870d9c0214047ac76040c15d40438fb201e4a61403f823a080a01cc97f1c4d00de001808c805f053436b402982260152006cc87001d000e0d9801d0202040c006800306e251cc01480772ebe0254c2840298006003418e801d003e03ec08080291436065401781b3001a000c1b89473045200dc08181750aee0bfc35d80391a1e01a432c40398e4a2624b1d924e805300bc006800306e203ec080801d00720574030800d0072057409c800306e200a43804039800600341b882c32a2900be006800317660c72001c00d003a000c03b8042800706cc08080fb006e00a402f803f005e003400e8047021a010c03a803904ca01440f7813d0f72528c05c82ad1cc6000a03ac00d0366040407d80370052017c01f8075032a254448580c90665010e01f800d00be2ecc01b80fb020206cc137827502be010c0664075976609ac01b81b302be0c8c0de403984ca00e201fc00d0206040400e8075007e01dcbaf8094807f003402f8bb301f6040400e8087003e286c01f806480eb017c01b80fb0206040403a808b121616dcbe284168117) (ReplayFast.packedGroup 6 0x9ba009ca690006012400e802f087210d404e80130729003601f804e801700749ca4009801a009c0d7803b0016007c0048029004a160c29b801900560dfc04483cf012e00e42d580ad2b4e22d43da88e3000600d40df80528013009c00681af0016007c05a80a5295e22e4944800300122ebc6af817d0a6e355c00c80891ac9003601381af003e003402980151ad200c4021887f17521ed402080bb069e34ca00ac02700a600540148043000600d200ac027035e019c01d800d051616ac45a92fb016a000c0048baf0262054a009c20f01210036013803b016a017c033800d0206036402980150086021402380292b36060c65e801327a100560d7803b01b216ac01a8baf0d06034c43f8b870f6a4e7c009c3412b56016a005c00300160e842cc912a8017006475d80b5008a004c01b86830015004e75d805f009601340d78045002600b41f9801f000600d405f896f2ece02e445b88b5030a029c05688a711162e9404480d9174e1a0c43f92e3002a11cc23a87b70d3a1a7c30e80510066148a022c01300062eba009c02d0076007c02f804502960174014805518f6016405c8183244e0d04ad5801280bb009c021805280b300ec0148055197a5d9c25b89ee805b3aec00f80b50006009c06580d9010a00d45d7868325c6497430d802d0855014645e83ad0fe61c144f6402780aa017401b401f803e009c02f862100a201640018baf01b21a0c9d7405980060162028c7df00ce014402a8589010a022a028c02700be1884033858b28a222ec02982fb06ce0142013c037000600d402980430051003602280270019017e60d800316ca014c021808c80a7014c007405d816a0022023c085011d00ce1d780330866181443b87fd10da207c26283be80670ec443683bf098613049c7401f8066020c00f40138e96016cbe68012808b092c010403d808e01ac60d800316e20114034805f00ba2f7c4de89c10fc606c42d593cd06820a440d48833007a52ec5f4406b80d202cc004c6830019001e0048006804b00240124069801201d2033c0090141019600485b480af00240f2405380120202024c00900cd01160048110807700244aa40398012354a01bc00900e100d60048baa806700246b540318012359a015c0091ac100a60048d6c803b007c004867d003a00a4015938d006203047aa800f08ae014c0b18f4b09da143c0124031818200740148f4d0057558c0154029aad20076014801d001e118c22f8f4f1d7a3f94ad78a0900da17941f99105049600ec0d2803721ad00a6014938d005500a60608028805700dc03740299e9e117c0074027801231da010c009016a0034007809f0d1202a200fc0b500190066004810c80272e7c06e400d9d82002e00c8e9d00164e340068037044201a2006cf530026002c00c8e9d00124e3489e8019227244bc3a6850f304a115c11c8163224e13b4043800d00e5006600580350be2064412f9375083e003c284913508c20a9c7a9806d00ee00e40324013801e118489a400ba25e002c497857b0449002e009913d21fa10447f485eb1ea63c64147800b0ab621d4415801921de23e405181b90dc2431c83a8df121b500662888098802743f47f4904310ea20ac0eb90db002300dc4d6400b89f213ac89e947d224d0026008800b0012115a008c021002600640948033003200440098021032201ea009c0210032004c3f482708027006400886b100264e8c03c80488027002400c8011003e167c16782250032004400580092b2e37941618093091237e40094019a5360064005800904de00a200cc003008a002494d800b04de00841be802a8027006402b400b806e002c3f489df0016004c03d89c52b5d004e3f4801f050e009c31e933900621cf43b986f10025002e004807d0016436c057809b00d6433c22790cd08a6143c86b40af800a00a204dc0290292026a005c0af004256bc010801f00f6183cb959465001502be022801f002202bc007407d800601f400040c188c6003a006c00d05a102fe2578058817b02d419e40bb895a03fa05cc4b705920c62030d0d501ea0182037c77504421cd4037408b921a060c04540b5816602d205bc6bd26a502d6004810c8167002412340518e1623c448180e926610046358801100121b4c028804900f20082028c011001205c412f8020802300240b880030d62004402880b32f4a026a028c0030b3601442cc40b380120a3a028c091086e031a00ec00f08be02da003c01d000d00f601e8050816300f424a407f807a01fa027c03d009d01b600e806c815f00740cd40ab807a0802054c01d199d028600e8cda813f00745ae409d803a222204bc01d1a5d025601e8ace812700f40724091807a266a046c01d15f1021e00e8afe80e700745a94071803a2cda02fc01d160d016600e8ae880ab007459d40538d860aaa018c05f0481009e3f480091c824c7c9c080d480470bdc17c80588043002436b401f801207a2009c2b500e10026049800900a60154004c09300120882006c00d024e00c49c6800d024e1dd420f801d031a2a7c2498106801b004c006810c8027004c033800e802717c400e801f004e0084086841f004600d40098b0b0fde097a033c01d0d750036013831300264ccc00e8429101a0032013c5350062000c0098a69083e17c400e801f00460d1c289800f16221aea009c0350006))) (q (ReplayFast.packedGroup 2 0x27400d400580ae012400e8423000a16ec32385ef00a60f7c1f0800706d64b5c73f978100c217140314007816a014c0048023003a236a002c01d016a000c002809d125d001600e842300ca01241f08013015602d40029395002a085c003800d012a01fc14f890f0179001e05b80071c72005c0584015816a) (q (ReplayFast.packedGroup 1 0x163400040058012002c0038004801700742c68010801300742154001823a61140004005800a003a003c0530c9e02cc00e80031c9600f400482f70016) (ReplayFast.packedGroup 0 0x8400c80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34633 : (runProg 6 (evenMask 217) (s34633,get4 s34633 0) p34633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h68 h74 h76 h82 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R (R Z7233 u82 82) u108 108),(R u1 Z3 1)⟩,⟨Z974,Z4344,(R Z7753 u104 104),Z974⟩,⟨Z1825,Z5236,Z1825,Z1825⟩,⟨(R u49 Z2598 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3654,Z7335,(R u38 Z260 38)⟩,⟨Z1168,Z4534,Z1168,Z1168⟩,⟨(R Z1999 u47 47),Z5376,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u38 Z2761 38),Z6710,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z3876,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1425,Z4778,Z1425,Z1425⟩,⟨Z2167,(R Z5559 u90 90),Z2167,Z2167⟩,⟨Z2968,(R (R Z6866 u68 68) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z731 15),Z4170,Z7650,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5085,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 (R u38 Z2359 38) 48),(R Z5787 u126 126),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨(R u63 Z3128 63),(R Z6996 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7254 u82 82),(R u65 Z34 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4394 u90 90),(R Z7778 u104 104),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5271,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2665,Z6406,Z2665,Z2665⟩⟩,⟨⟨(R Z298 u102 102),Z3704,(R (R Z7403 u24 24) u88 88),(R Z298 u102 102)⟩,⟨Z1277,(R Z4586 u126 126),Z1277,Z1277⟩,⟨Z2037,(R Z5407 u126 126),Z2037,Z2037⟩,⟨(R u63 Z2814 63),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3986,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1470,(R Z4820 u90 90),Z1470,Z1470⟩,⟨(R Z2214 u47 47),Z5606,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3012 u126 126),(R (R Z6910 u82 82) u104 104),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z755 79),Z4206,Z7688,(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),(R Z5137 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5982 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3197,(R Z7016 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R (R Z7275 u82 82) u104 104),(R u65 Z127 65)⟩,⟨Z1070,Z4444,Z7817,Z1070⟩,⟨(R Z1922 u102 102),Z5310,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2686,(R Z6514 u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u79 Z346 79),Z3765,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u79 Z346 79)⟩,⟨(R Z1311 u10 10),(R Z4672 u126 126),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2089,Z5481,Z2089,Z2089⟩,⟨Z2859,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z657 79),Z4024,Z7568,(R u79 Z657 79)⟩,⟨Z1500,Z4862,Z1500,Z1500⟩,⟨Z2250,(R Z5692 u126 126),Z2250,Z2250⟩,⟨(R u127 Z3057 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4251 u126 126),Z7710,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1752,(R Z5177 u126 126),Z1752,Z1752⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,Z7296,(R u1 Z201 1)⟩,⟨(R Z1102 u24 24),Z4490,(R Z7846 u108 108),(R Z1102 u24 24)⟩,⟨(R u38 Z1939 38),(R (R Z5339 u90 90) u126 126),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2706 49),Z6594,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3843,(R (R Z7513 u24 24) u88 88),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1389,Z4751,Z1389,Z1389⟩,⟨Z2133,(R Z5526 u90 90),Z2133,Z2133⟩,⟨(R u49 Z2914 49),(R Z6838 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u74 Z704 74),Z4132,(R Z7614 u104 104),(R u74 Z704 74)⟩,⟨Z1516,Z5057,Z1516,Z1516⟩,⟨Z2330,Z5740,Z2330,Z2330⟩,⟨Z3099,(R Z6977 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z926,Z4302,Z7735,Z926⟩,⟨Z1798,(R Z5208 u90 90),Z1798,Z1798⟩,⟨(R u49 Z2546 49),(R (R Z6214 u82 82) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R (R Z7241 u82 82) u104 104),(R u65 Z21 65)⟩,⟨Z984,Z4364,Z7758,Z984⟩,⟨Z1829,Z5245,Z1829,Z1829⟩,⟨(R u113 Z2621 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3671,Z7350,(R u38 Z267 38)⟩,⟨(R Z1177 u88 88),Z4546,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2016,(R Z5381 u126 126),Z2016,Z2016⟩,⟨(R u38 Z2773 38),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R u74 Z510 74) u90 90),Z3881,(R (R Z7538 u24 24) u88 88),(R (R u74 Z510 74) u90 90)⟩,⟨Z1429,(R Z4785 u90 90),Z1429,Z1429⟩,⟨(R u74 Z2171 74),(R Z5566 u90 90),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2977,(R (R Z6875 u68 68) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z742 79),Z4182,(R (R Z7668 u104 104) u108 108),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5095,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 (R u38 Z2363 38) 48),Z5841,(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨(R u127 Z3163 127),Z7001,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R (R Z7258 u82 82) u104 104),(R u1 Z39 1)⟩,⟨Z1046,(R Z4402 u90 90),(R Z7789 u108 108),Z1046⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5276 u126 126),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2670,(R Z6430 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u15 Z305 15),Z3721,(R (R Z7408 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),Z4628,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u48 (R u38 Z2041 38) 48),(R Z5420 u90 90),(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,⟨(R u63 Z2824 63),(R Z6776 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z3996 u90 90),(R (R Z7556 u24 24) u88 88),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1480,Z4827,Z1480,Z1480⟩,⟨Z2231,Z5641,Z2231,Z2231⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z6915 u82 82),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z761 15),Z4214,(R Z7692 u108 108),(R u15 Z761 15)⟩,⟨Z1659,Z5143,Z1659,Z1659⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5998 u68 68),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3201,Z7025,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3566,(R Z7281 u82 82),(R Z139 u68 68)⟩,⟨Z1075,Z4458,(R (R Z7826 u104 104) u108 108),Z1075⟩,⟨(R u38 Z1927 38),Z5317,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2690,Z6530,Z2690,Z2690⟩⟩,⟨⟨Z364,Z3774,(R (R Z7500 u24 24) u88 88),Z364⟩,⟨Z1356,Z4686,Z1356,Z1356⟩,⟨Z2104,(R Z5493 u126 126),Z2104,Z2104⟩,⟨(R Z2883 u24 24),(R (R Z6811 u68 68) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z669,Z4032,Z7572,Z669⟩,⟨Z1504,Z4880,Z1504,Z1504⟩,⟨(R u48 Z2259 48),Z5710,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3068,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4260 u90 90),(R Z7717 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1761 u102 102),(R Z5194 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2534 113),Z6096,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),(R Z7187 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3619,(R (R Z7310 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1122,Z4502,Z1122,Z1122⟩,⟨(R u38 Z1943 38),(R Z5351 u126 126),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2727 113),(R (R Z6634 u104 104) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3854,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u1 Z424 1)⟩,⟨Z1394,Z4757,Z1394,Z1394⟩,⟨Z2137,(R Z5534 u90 90),Z2137,Z2137⟩,⟨(R u49 Z2932 49),(R Z6845 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u74 Z708 74),Z4140,(R Z7626 u108 108),(R u74 Z708 74)⟩,⟨Z1520,Z5066,Z1520,Z1520⟩,⟨Z2344,(R Z5746 u126 126),Z2344,Z2344⟩,⟨Z3110,Z6983,Z3110,Z3110⟩⟩,⟨⟨Z949,(R Z4310 u126 126),Z7740,Z949⟩,⟨Z1812,(R Z5221 u126 126),Z1812,Z1812⟩,⟨(R u49 Z2550 49),(R Z6230 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R Z7246 u82 82),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),(R Z4374 u90 90),(R Z7762 u108 108),(R Z995 u24 24)⟩,⟨Z1833,Z5256,Z1833,Z1833⟩,⟨(R u113 Z2632 113),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z284,Z3680,(R Z7391 u108 108),Z284⟩,⟨Z1235,Z4560,Z1235,Z1235⟩,⟨(R Z2027 u104 104),Z5395,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2801 u126 126),(R (R Z6755 u68 68) u82 82),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z3895,(R (R Z7543 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),Z4792,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u74 Z2181 74),(R (R Z5571 u90 90) u126 126),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2982,(R Z6881 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z746 79),Z4190,(R Z7672 u104 104),(R u79 Z746 79)⟩,⟨(R Z1627 u24 24),(R Z5105 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u38 Z2368 38),(R Z5851 u126 126),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3175 u126 126),Z7007,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3517,(R Z7263 u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1053,(R Z4416 u90 90),(R (R Z7798 u104 104) u108 108),Z1053⟩,⟨(R u38 Z1874 38),Z5292,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2678,Z6454,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z328 79),Z3756,Z7442,(R u79 Z328 79)⟩,⟨Z1292,Z4644,Z1292,Z1292⟩,⟨(R u38 Z2046 38),(R (R Z5430 u90 90) u126 126),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2840 127),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4004,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u15 Z622 15)⟩,⟨Z1490,Z4847,Z1490,Z1490⟩,⟨(R Z2238 u108 108),Z5656,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3025 63),Z6935,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4230,Z7696,(R u48 (R u15 Z768 15) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5150,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6014 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R Z7029 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z160,Z3579,(R (R Z7285 u82 82) u108 108),Z160⟩,⟨Z1083,(R Z4466 u126 126),(R Z7831 u104 104),Z1083⟩,⟨(R u38 Z1931 38),(R Z5328 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2694,Z6546,Z2694,Z2694⟩⟩,⟨⟨(R Z377 u24 24),Z3823,(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z377 u24 24)⟩,⟨Z1364,Z4700,Z1364,Z1364⟩,⟨Z2110,(R Z5515 u90 90),Z2110,Z2110⟩,⟨Z2896,(R Z6820 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R Z692 u10 10),Z4044,(R Z7581 u104 104),(R Z692 u10 10)⟩,⟨Z1508,Z4886,Z1508,Z1508⟩,⟨Z2304,(R Z5716 u126 126),Z2304,Z2304⟩,⟨Z3087,(R (R Z6956 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z876,Z4270,(R Z7725 u108 108),Z876⟩,⟨Z1770,Z5198,Z1770,Z1770⟩,⟨(R u113 Z2538 113),(R Z6182 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3637,(R (R Z7316 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1126 u88 88),(R Z4512 u126 126),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u38 Z1947 38),(R Z5362 u126 126),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u113 Z2738 113),Z6666,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3863,(R (R Z7521 u24 24) u88 88),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1399,(R Z4767 u126 126),Z1399,Z1399⟩,⟨Z2142,(R Z5540 u90 90),Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R (R Z6851 u68 68) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z713,Z4146,(R Z7638 u108 108),Z713⟩,⟨Z1540,(R Z5072 u126 126),Z1540,Z1540⟩,⟨(R u48 (R u38 Z2350 38) 48),Z5761,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨Z3119,(R Z6987 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z964,Z4322,Z7744,Z964⟩,⟨Z1817,(R Z5225 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2570 113),Z6306,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R Z7218 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,(R (R Z7250 u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4382 u90 90),Z7768,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1838,Z5266,Z1838,Z1838⟩,⟨(R u113 Z2636 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z294,Z3686,(R (R Z7399 u24 24) u88 88),Z294⟩,⟨Z1259,Z4572,Z1259,Z1259⟩,⟨(R u38 Z2033 38),Z5401,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R Z6760 u68 68) u82 82),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3978,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,(R Z4814 u90 90),Z1452,Z1452⟩,⟨Z2191,(R Z5584 u90 90),Z2191,Z2191⟩,⟨Z2990,(R Z6906 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z750 79),(R Z4199 u90 90),Z7683,(R u79 Z750 79)⟩,⟨(R Z1631 u24 24),Z5117,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R Z5962 u68 68) u82 82),(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R Z2398 u102 102) u112 112) u126 126)⟩,⟨Z3189,(R Z7011 u108 108),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R Z7270 u82 82),(R u1 Z91 1)⟩,⟨Z1063,Z4426,Z7807,Z1063⟩,⟨Z1913,Z5300,Z1913,Z1913⟩,⟨Z2682,Z6490,Z2682,Z2682⟩⟩,⟨⟨(R u79 Z340 79),Z3761,(R (R Z7489 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1299,Z4656,Z1299,Z1299⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R u127 Z2849 127),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4012,(R (R Z7564 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1495,Z4857,Z1495,Z1495⟩,⟨Z2244,Z5670,Z2244,Z2244⟩,⟨(R u127 Z3049 127),(R Z6939 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4246,Z7704,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5156 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6034 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7173 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3593,(R Z7290 u82 82),(R Z165 u12 12)⟩,⟨Z1093,Z4476,Z7839,Z1093⟩,⟨(R u38 Z1935 38),(R Z5333 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2698,(R Z6574 u104 104),Z2698,Z2698⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3829,(R (R Z7509 u24 24) u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨Z1375,Z4724,Z1375,Z1375⟩,⟨Z2116,(R Z5521 u90 90),Z2116,Z2116⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6832 u68 68) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z696 u10 10),Z4124,(R Z7590 u104 104),(R Z696 u10 10)⟩,⟨Z1512,(R Z4897 u126 126),Z1512,Z1512⟩,⟨(R Z2319 u47 47),Z5732,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3094,Z6960,Z3094,Z3094⟩⟩,⟨⟨Z889,Z4282,Z7729,Z889⟩,⟨Z1787,Z5203,Z1787,Z1787⟩,⟨(R u49 Z2542 49),(R Z6198 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨Z247,Z3644,Z7321,Z247⟩,⟨Z1142,Z4524,Z1142,Z1142⟩,⟨Z1978,Z5371,Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z6694,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3871,(R (R Z7527 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1407,Z4773,Z1407,Z1407⟩,⟨Z2150,(R Z5545 u90 90),Z2150,Z2150⟩,⟨(R u113 Z2956 113),(R Z6855 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z717,Z4160,Z7643,Z717⟩,⟨(R Z1550 u126 126),Z5078,(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨Z2354,Z5772,Z2354,Z2354⟩,⟨(R Z3123 u108 108),Z6992,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z969,Z4332,(R (R Z7749 u104 104) u108 108),Z969⟩,⟨Z1821,(R Z5230 u90 90),Z1821,Z1821⟩,⟨Z2594,Z6338,Z2594,Z2594⟩,⟨Z3324,(R Z7223 u82 82),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R Z7234 u82 82),(R u1 Z18 1)⟩,⟨Z978,Z4350,(R Z7754 u108 108),Z978⟩,⟨Z1826,Z5237,Z1826,Z1826⟩,⟨(R u49 Z2606 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z261,Z3661,Z7339,Z261⟩,⟨Z1171,Z4536,Z1171,Z1171⟩,⟨(R Z2001 u47 47),Z5377,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u38 Z2767 38),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z3878,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u76 (R u74 Z498 74) 76)⟩,⟨(R u76 Z1426 76),Z4781,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2168,(R Z5563 u90 90),Z2168,Z2168⟩,⟨Z2969,(R (R Z6867 u68 68) u104 104),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z732 15),Z4172,(R Z7653 u104 104),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5086,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2360 48),(R Z5788 u126 126),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3140 63),Z6997,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7255 u82 82),Z35⟩,⟨Z1023,(R Z4396 u90 90),(R Z7779 u104 104),Z1023⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5272,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2666,Z6410,Z2666,Z2666⟩⟩,⟨⟨(R Z299 u102 102),Z3710,(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z299 u102 102)⟩,⟨(R Z1282 u90 90),(R Z4588 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2038 48),(R Z5416 u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z2815 63),(R Z6767 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3988,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u79 Z557 79)⟩,⟨Z1471,(R Z4823 u90 90),Z1471,Z1471⟩,⟨(R Z2215 u47 47),(R Z5607 u126 126),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6911 u82 82),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z757 79),Z4208,Z7689,(R u79 Z757 79)⟩,⟨Z1655,Z5138,Z1655,Z1655⟩,⟨(R u48 Z2472 48),(R Z5986 u68 68),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3198,(R (R Z7017 u104 104) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R (R Z7276 u82 82) u104 104),(R u65 Z128 65)⟩,⟨Z1071,Z4448,(R Z7819 u104 104),Z1071⟩,⟨Z1923,(R Z5311 u126 126),Z1923,Z1923⟩,⟨Z2687,Z6518,Z2687,Z2687⟩⟩,⟨⟨Z349,Z3767,(R (R (R Z7496 u24 24) u88 88) u108 108),Z349⟩,⟨Z1341,Z4676,Z1341,Z1341⟩,⟨Z2090,Z5488,Z2090,Z2090⟩,⟨Z2871,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z658 79),Z4026,Z7569,(R u79 Z658 79)⟩,⟨Z1501,Z4865,Z1501,Z1501⟩,⟨(R u48 Z2253 48),Z5700,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3061 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4252 u126 126),Z7711,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1753,(R Z5186 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2531 113),Z6070,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z7182 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3616,(R (R Z7307 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1110,Z4492,(R Z7848 u108 108),Z1110⟩,⟨(R u38 Z1940 38),Z5341,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2707 49),Z6598,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z406,Z3847,(R (R Z7514 u24 24) u88 88),Z406⟩,⟨Z1390,Z4752,Z1390,Z1390⟩,⟨Z2134,(R Z5530 u90 90),Z2134,Z2134⟩,⟨(R u49 Z2917 49),(R Z6839 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z705,(R Z4134 u90 90),(R Z7617 u104 104),Z705⟩,⟨Z1517,(R Z5059 u90 90),Z1517,Z1517⟩,⟨Z2339,Z5741,Z2339,Z2339⟩,⟨Z3101,Z6980,Z3101,Z3101⟩⟩,⟨⟨Z935,Z4304,(R Z7736 u108 108),Z935⟩,⟨Z1799,Z5212,Z1799,Z1799⟩,⟨(R u49 Z2547 49),(R Z6218 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,(R (R Z7243 u82 82) u108 108),(R u65 Z22 65)⟩,⟨Z985,(R Z4366 u126 126),(R Z7759 u108 108),Z985⟩,⟨Z1830,Z5247,Z1830,Z1830⟩,⟨(R u113 Z2622 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z275,Z3672,Z7352,Z275⟩,⟨(R Z1179 u88 88),Z4548,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2022,Z5390,Z2022,Z2022⟩,⟨Z2783,(R (R Z6752 u68 68) u82 82),Z2783,Z2783⟩⟩,⟨⟨Z512,Z3884,(R (R (R Z7539 u24 24) u88 88) u104 104),Z512⟩,⟨(R u76 Z1430 76),Z4786,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u74 Z2172 74),(R Z5567 u90 90),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2978,(R (R Z6876 u68 68) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z743 79),Z4184,(R Z7669 u104 104),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5102 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2364 48),(R Z5842 u126 126),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3164 127),(R Z7002 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R Z7259 u82 82),(R u1 Z41 1)⟩,⟨Z1048,(R Z4410 u90 90),(R Z7790 u108 108),Z1048⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5285,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2671,Z6438,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R (R Z7409 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1287,Z4630,Z1287,Z1287⟩,⟨(R u38 Z2043 38),(R Z5424 u90 90),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z2826 63),(R Z6777 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z618,Z3998,(R (R (R Z7557 u24 24) u88 88) u108 108),Z618⟩,⟨Z1481,Z4836,Z1481,Z1481⟩,⟨Z2235,Z5650,Z2235,Z2235⟩,⟨(R (R Z3017 u90 90) u126 126),Z6917,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4216,Z7693,(R u48 (R u15 Z762 15) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5145,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6002 u68 68) u104 104),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3203,Z7026,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z147,Z3572,(R Z7282 u82 82),Z147⟩,⟨Z1076,Z4460,(R Z7827 u104 104),Z1076⟩,⟨(R u38 Z1928 38),Z5320,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2691,Z6534,Z2691,Z2691⟩⟩,⟨⟨Z366,Z3793,(R (R Z7501 u24 24) u88 88),Z366⟩,⟨Z1357,Z4688,Z1357,Z1357⟩,⟨Z2107,(R Z5509 u90 90),Z2107,Z2107⟩,⟨(R Z2884 u24 24),(R (R Z6813 u68 68) u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z671,Z4038,(R Z7573 u108 108),Z671⟩,⟨Z1505,Z4881,Z1505,Z1505⟩,⟨Z2295,Z5711,Z2295,Z2295⟩,⟨Z3071,(R (R Z6953 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4262,Z7722,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1762,Z5195,Z1762,Z1762⟩,⟨(R u113 Z2535 113),Z6098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3620,(R (R Z7311 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4504,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u38 Z1944 38),Z5352,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2731 113),(R Z6638 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,(R (R Z7518 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1395,Z4758,Z1395,Z1395⟩,⟨Z2138,(R Z5535 u90 90),Z2138,Z2138⟩,⟨(R u113 Z2940 113),(R Z6846 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u74 Z709 74),Z4142,Z7629,(R u74 Z709 74)⟩,⟨Z1528,Z5067,Z1528,Z1528⟩,⟨Z2345,Z5750,Z2345,Z2345⟩,⟨Z3112,Z6984,Z3112,Z3112⟩⟩,⟨⟨Z951,(R Z4312 u126 126),(R Z7741 u104 104),Z951⟩,⟨Z1813,(R Z5222 u90 90),Z1813,Z1813⟩,⟨(R u49 Z2551 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,(R Z7247 u82 82),(R u65 Z26 65)⟩,⟨(R Z996 u24 24),(R Z4376 u90 90),Z7764,(R Z996 u24 24)⟩,⟨Z1834,Z5258,Z1834,Z1834⟩,⟨(R u113 Z2633 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z285,Z3682,Z7393,Z285⟩,⟨Z1236,Z4564,Z1236,Z1236⟩,⟨(R Z2028 u104 104),(R Z5396 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2802 u102 102),(R (R (R Z6757 u68 68) u82 82) u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z3919 u90 90),(R (R Z7544 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1440 76),Z4796,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u74 Z2182 74),(R Z5575 u90 90),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2984,(R Z6882 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z747 79),Z4194,(R Z7679 u108 108),(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),(R Z5109 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2381,(R Z5852 u126 126),Z2381,Z2381⟩,⟨Z3183,Z7008,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R (R Z7265 u82 82) u104 104),(R u65 Z68 65)⟩,⟨Z1057,(R (R Z4418 u90 90) u126 126),(R Z7799 u104 104),Z1057⟩,⟨Z1897,Z5293,Z1897,Z1897⟩,⟨Z2679,(R Z6474 u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u79 Z331 79),Z3758,(R Z7446 u104 104),(R u79 Z331 79)⟩,⟨Z1293,(R Z4646 u126 126),Z1293,Z1293⟩,⟨(R u48 Z2047 48),Z5436,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z2841 127),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4006,(R (R Z7561 u24 24) u88 88),(R u15 Z631 15)⟩,⟨Z1491,Z4849,Z1491,Z1491⟩,⟨(R Z2240 u108 108),Z5658,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3031 63),Z6936,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4232,Z7697,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5151,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6018 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),(R Z7030 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3582,(R (R Z7286 u82 82) u108 108),(R Z162 u12 12)⟩,⟨Z1084,(R Z4468 u126 126),(R Z7833 u108 108),Z1084⟩,⟨(R u38 Z1932 38),(R Z5329 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2695,Z6558,Z2695,Z2695⟩⟩,⟨⟨(R Z378 u24 24),Z3826,(R (R Z7506 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1366,Z4704,Z1366,Z1366⟩,⟨Z2112,(R Z5518 u90 90),Z2112,Z2112⟩,⟨(R Z2906 u104 104),(R Z6826 u68 68),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4046 u126 126),(R Z7583 u108 108),(R Z693 u10 10)⟩,⟨Z1509,Z4887,Z1509,Z1509⟩,⟨(R Z2316 u47 47),Z5729,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3091,(R (R Z6957 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z886,Z4272,(R Z7726 u108 108),Z886⟩,⟨Z1772,Z5200,Z1772,Z1772⟩,⟨(R u113 Z2539 113),(R Z6186 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3264,(R Z7198 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3639,(R (R Z7317 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1127 u82 82),Z4514,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u38 Z1948 38),Z5363,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2739 113),Z6670,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3864,(R (R Z7523 u24 24) u88 88),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1401,Z4768,Z1401,Z1401⟩,⟨Z2144,(R (R Z5541 u90 90) u126 126),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z6852 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u74 Z714 74),Z4148,Z7639,(R u74 Z714 74)⟩,⟨(R Z1547 u90 90),(R Z5074 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u48 Z2351 48),Z5765,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3120 u108 108),Z6988,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z965,Z4326,Z7746,Z965⟩,⟨Z1818,(R Z5227 u90 90),Z1818,Z1818⟩,⟨(R u113 Z2572 113),Z6310,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,(R (R Z7220 u82 82) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3458,(R Z7251 u82 82),(R u65 Z30 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4384 u90 90),Z7774,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1839,(R Z5267 u126 126),Z1839,Z1839⟩,⟨Z2647,(R (R Z6390 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z295 u102 102),Z3688,(R (R Z7400 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1260,Z4580,Z1260,Z1260⟩,⟨(R u38 Z2034 38),(R Z5402 u126 126),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2806,(R (R Z6761 u68 68) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z550 79),Z3980,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1464,(R Z4815 u90 90),Z1464,Z1464⟩,⟨Z2197,(R (R Z5586 u90 90) u126 126),Z2197,Z2197⟩,⟨Z2991,(R Z6907 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z751 79),(R Z4200 u90 90),Z7684,(R u79 Z751 79)⟩,⟨Z1644,Z5127,Z1644,Z1644⟩,⟨(R (R (R Z2400 u102 102) u112 112) u126 126),(R Z5970 u68 68),(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R (R Z2400 u102 102) u112 112) u126 126)⟩,⟨Z3194,Z7012,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R (R Z7272 u82 82) u104 104),(R u1 Z92 1)⟩,⟨Z1064,Z4430,(R Z7808 u108 108),Z1064⟩,⟨(R Z1918 u102 102),Z5301,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2683,Z6494,Z2683,Z2683⟩⟩,⟨⟨(R u79 Z341 79),Z3762,(R (R Z7490 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1301,Z4662,Z1301,Z1301⟩,⟨Z2084,Z5462,Z2084,Z2084⟩,⟨(R u127 Z2850 127),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4018,(R (R Z7565 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1496,(R Z4858 u126 126),Z1496,Z1496⟩,⟨Z2245,(R Z5671 u126 126),Z2245,Z2245⟩,⟨(R u127 Z3050 127),Z6940,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4248,(R Z7705 u104 104),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1712,Z5166,Z1712,Z1712⟩,⟨(R u113 Z2527 113),Z6042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3595,(R Z7291 u82 82),(R Z166 u12 12)⟩,⟨Z1094,Z4482,Z7842,Z1094⟩,⟨(R u38 Z1936 38),(R Z5334 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2699,Z6578,Z2699,Z2699⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3830,(R (R Z7510 u24 24) u88 88),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1376,(R Z4726 u126 126),Z1376,Z1376⟩,⟨Z2122,(R Z5522 u90 90),Z2122,Z2122⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6834 u68 68) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z697 u10 10),Z4126,Z7601,(R Z697 u10 10)⟩,⟨Z1513,Z4901,Z1513,Z1513⟩,⟨Z2326,Z5735,Z2326,Z2326⟩,⟨Z3095,Z6972,Z3095,Z3095⟩⟩,⟨⟨Z917,Z4284,Z7731,Z917⟩,⟨Z1788,Z5205,Z1788,Z1788⟩,⟨(R u49 Z2543 49),(R Z6202 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z249,Z3647,Z7331,Z249⟩,⟨(R Z1153 u24 24),Z4528,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1989,(R Z5372 u126 126),Z1989,Z1989⟩,⟨Z2750,Z6698,Z2750,Z2750⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z3873,(R (R Z7528 u24 24) u88 88),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1409,Z4774,Z1409,Z1409⟩,⟨Z2153,(R Z5548 u90 90),Z2153,Z2153⟩,⟨(R u113 Z2958 113),(R (R Z6856 u68 68) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z721,Z4164,Z7644,Z721⟩,⟨(R (R Z1551 u90 90) u126 126),Z5081,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u38 Z2356 38),(R Z5773 u126 126),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3124,Z6993,Z3124,Z3124⟩⟩,⟨⟨Z970,Z4338,(R Z7750 u104 104),Z970⟩,⟨Z1822,(R Z5232 u90 90),Z1822,Z1822⟩,⟨(R u49 Z2595 49),Z6342,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z7226 u82 82),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R Z7235 u82 82),(R u65 Z19 65)⟩,⟨Z979,Z4358,Z7755,Z979⟩,⟨Z1827,Z5240,Z1827,Z1827⟩,⟨(R u49 Z2608 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3668,Z7340,(R u38 Z262 38)⟩,⟨Z1174,Z4542,Z1174,Z1174⟩,⟨(R Z2002 u47 47),Z5379,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2768,(R (R Z6726 u68 68) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z3879,(R (R Z7535 u24 24) u88 88),(R u76 (R u74 Z500 74) 76)⟩,⟨Z1427,Z4782,Z1427,Z1427⟩,⟨(R u74 Z2169 74),(R Z5564 u90 90),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2971,(R (R Z6868 u68 68) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z735 15),Z4178,(R Z7660 u104 104),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5087 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2361 48),Z5835,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3149,Z6999,Z3149,Z3149⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7256 u82 82),(R u1 Z36 1)⟩,⟨Z1025,(R Z4398 u90 90),Z7786,Z1025⟩,⟨(R (R Z1867 u68 68) u104 104),Z5274,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2667,Z6414,Z2667,Z2667⟩⟩,⟨⟨Z300,Z3716,(R (R (R Z7406 u24 24) u88 88) u108 108),Z300⟩,⟨(R Z1283 u90 90),Z4624,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 Z2039 48),(R Z5417 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z2820 63),(R Z6768 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z3990,(R (R Z7554 u24 24) u88 88),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1478,(R Z4824 u90 90),Z1478,Z1478⟩,⟨Z2229,Z5615,Z2229,Z2229⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z6912 u82 82) u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z758,Z4210,(R Z7690 u104 104),Z758⟩,⟨(R Z1656 u88 88),Z5140,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z5990 u68 68),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3199,(R Z7020 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R (R Z7277 u82 82) u104 104),(R u65 Z129 65)⟩,⟨Z1072,Z4450,(R (R Z7823 u104 104) u108 108),Z1072⟩,⟨(R u38 Z1925 38),(R Z5312 u126 126),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2688,Z6522,Z2688,Z2688⟩⟩,⟨⟨Z353,Z3769,(R (R Z7498 u24 24) u88 88),Z353⟩,⟨Z1343,Z4682,Z1343,Z1343⟩,⟨Z2093,Z5491,Z2093,Z2093⟩,⟨(R Z2881 u24 24),(R Z6808 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z659 79),Z4028,Z7570,(R u79 Z659 79)⟩,⟨Z1502,Z4866,Z1502,Z1502⟩,⟨(R u48 Z2254 48),(R Z5707 u126 126),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3062 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4254,(R Z7714 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1759 u102 102),(R Z5192 u126 126),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2532 113),(R Z6076 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R Z7185 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3617,(R (R Z7308 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1111,Z4494,Z7851,Z1111⟩,⟨(R u38 Z1941 38),Z5342,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2717 49),Z6622,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3848,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u1 Z420 1)⟩,⟨Z1392,(R Z4754 u90 90),Z1392,Z1392⟩,⟨Z2135,(R (R Z5531 u90 90) u126 126),Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R (R Z6841 u68 68) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z706,(R Z4136 u90 90),Z7622,Z706⟩,⟨Z1518,Z5062,Z1518,Z1518⟩,⟨Z2342,(R Z5742 u126 126),Z2342,Z2342⟩,⟨Z3106,Z6981,Z3106,Z3106⟩⟩,⟨⟨Z941,Z4306,Z7738,Z941⟩,⟨Z1800,Z5215,Z1800,Z1800⟩,⟨(R u49 Z2548 49),(R Z6222 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R Z7244 u82 82),(R u65 Z23 65)⟩,⟨Z986,(R Z4370 u90 90),(R Z7760 u108 108),Z986⟩,⟨Z1831,Z5248,Z1831,Z1831⟩,⟨(R u113 Z2623 113),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z276,Z3675,(R Z7380 u104 104),Z276⟩,⟨(R Z1180 u88 88),(R Z4550 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2024 u104 104),Z5391,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2792,(R (R Z6753 u68 68) u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z524 15),Z3885,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u15 Z524 15)⟩,⟨(R u76 Z1437 76),Z4789,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2179,(R Z5569 u90 90),Z2179,Z2179⟩,⟨Z2980,(R (R Z6877 u68 68) u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z744 79),(R Z4186 u126 126),(R Z7670 u104 104),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5103 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2365 38),Z5844,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3165 127),(R Z7004 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R (R Z7260 u82 82) u108 108),(R u1 Z42 1)⟩,⟨Z1051,(R Z4412 u90 90),Z7793,Z1051⟩,⟨Z1871,Z5289,Z1871,Z1871⟩,⟨Z2672,Z6442,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R (R Z7410 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1289,Z4638,Z1289,Z1289⟩,⟨(R u48 (R u38 Z2044 38) 48),(R Z5425 u90 90),(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u127 Z2834 127),(R Z6778 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4000,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u15 Z619 15)⟩,⟨Z1482,Z4838,Z1482,Z1482⟩,⟨(R Z2236 u108 108),Z5653,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,(R (R Z6918 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z766 15),Z4222,Z7694,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5146,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6006 u68 68),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u63 Z3232 63),(R Z7027 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z153,Z3575,(R (R Z7283 u82 82) u108 108),Z153⟩,⟨Z1081,Z4462,(R Z7828 u104 104),Z1081⟩,⟨(R u38 Z1929 38),Z5321,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2692,(R Z6541 u104 104),Z2692,Z2692⟩⟩,⟨⟨Z375,Z3794,(R (R Z7502 u24 24) u88 88),Z375⟩,⟨Z1362,(R Z4692 u126 126),Z1362,Z1362⟩,⟨Z2108,(R Z5510 u90 90),Z2108,Z2108⟩,⟨(R Z2885 u24 24),(R Z6814 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z679,Z4040,Z7574,Z679⟩,⟨Z1506,(R Z4882 u126 126),Z1506,Z1506⟩,⟨Z2300,Z5712,Z2300,Z2300⟩,⟨Z3085,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4264,(R Z7723 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u102 102),Z5196,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2536 113),(R Z6174 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R Z7191 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3632,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4508,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u38 Z1945 38),Z5353,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u113 Z2732 113),(R Z6648 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3860,(R (R Z7519 u24 24) u88 88),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1396,Z4762,Z1396,Z1396⟩,⟨Z2139,(R Z5536 u90 90),Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R Z6847 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u74 Z710 74),Z4144,Z7633,(R u74 Z710 74)⟩,⟨Z1529,Z5070,Z1529,Z1529⟩,⟨Z2347,(R Z5751 u126 126),Z2347,Z2347⟩,⟨Z3115,(R Z6985 u104 104),Z3115,Z3115⟩⟩,⟨⟨Z960,(R Z4314 u90 90),Z7742,Z960⟩,⟨Z1814,(R Z5223 u90 90),Z1814,Z1814⟩,⟨(R u113 Z2568 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3299 127),(R Z7215 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,(R Z7248 u82 82),(R u65 Z27 65)⟩,⟨Z1005,(R Z4378 u90 90),Z7765,Z1005⟩,⟨Z1836,Z5261,Z1836,Z1836⟩,⟨(R u113 Z2634 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z287,Z3683,Z7395,Z287⟩,⟨Z1238,Z4566,Z1238,Z1238⟩,⟨Z2029,Z5397,Z2029,Z2029⟩,⟨(R (R Z2803 u102 102) u126 126),(R (R Z6758 u68 68) u82 82),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3927,(R (R Z7545 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1442 u90 90),Z4806,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2183 u108 108),(R (R Z5576 u90 90) u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2986,(R Z6901 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z748 79),(R Z4197 u90 90),(R Z7680 u108 108),(R u79 Z748 79)⟩,⟨Z1629,(R Z5113 u90 90),Z1629,Z1629⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z5868 u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨Z3184,(R Z7009 u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3524,(R Z7266 u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1058,(R (R Z4420 u90 90) u126 126),(R Z7801 u104 104),Z1058⟩,⟨Z1911,Z5296,Z1911,Z1911⟩,⟨Z2680,Z6478,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z334 79),Z3759,(R Z7472 u104 104),(R u79 Z334 79)⟩,⟨Z1295,(R Z4648 u126 126),Z1295,Z1295⟩,⟨(R u48 Z2048 48),Z5447,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z2846 127),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4008,(R (R Z7562 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1492,Z4851,Z1492,Z1492⟩,⟨Z2241,Z5661,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6937,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4234,(R Z7698 u104 104),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5152,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6022 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),Z7032,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3589,(R Z7288 u82 82),(R Z163 u12 12)⟩,⟨Z1085,Z4470,(R Z7835 u108 108),Z1085⟩,⟨(R u38 Z1933 38),(R Z5330 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2696,Z6562,Z2696,Z2696⟩⟩,⟨⟨(R Z379 u24 24),Z3827,(R (R (R Z7507 u24 24) u88 88) u108 108),(R Z379 u24 24)⟩,⟨Z1369,(R Z4706 u126 126),Z1369,Z1369⟩,⟨Z2113,(R Z5519 u90 90),Z2113,Z2113⟩,⟨(R Z2907 u88 88),(R Z6829 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4048 u126 126),Z7587,(R Z694 u10 10)⟩,⟨Z1510,Z4892,Z1510,Z1510⟩,⟨(R Z2317 u47 47),Z5730,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3092,(R (R Z6958 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z887,Z4274,Z7727,Z887⟩,⟨Z1773,Z5201,Z1773,Z1773⟩,⟨(R u113 Z2540 113),(R Z6190 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3641,(R (R Z7318 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4516,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u38 Z1950 38),Z5365,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2743 113),(R Z6678 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1403,(R Z4770 u90 90),Z1403,Z1403⟩,⟨Z2147,(R Z5543 u90 90),Z2147,Z2147⟩,⟨(R u113 Z2953 113),(R Z6853 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u74 Z715 74),Z4152,Z7640,(R u74 Z715 74)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5076,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u48 Z2352 48),(R Z5767 u126 126),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3121 u108 108),Z6990,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z966,Z4328,Z7747,Z966⟩,⟨Z1819,(R Z5228 u90 90),Z1819,Z1819⟩,⟨(R u113 Z2573 113),Z6318,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z7221 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,(R (R Z7252 u82 82) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4390 u90 90),Z7775,(R (R Z1020 u68 68) u82 82)⟩,⟨Z1844,Z5269,Z1844,Z1844⟩,⟨Z2660,(R (R Z6394 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z296 u102 102),Z3697,(R (R Z7401 u24 24) u88 88),(R Z296 u102 102)⟩,⟨Z1273,Z4582,Z1273,Z1273⟩,⟨(R u48 Z2035 48),Z5403,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u63 Z2808 63),(R (R Z6762 u68 68) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3982,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u79 Z551 79)⟩,⟨Z1465,(R Z4816 u90 90),Z1465,Z1465⟩,⟨Z2198,Z5598,Z2198,Z2198⟩,⟨Z2994,(R Z6908 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z752 79),Z4202,Z7685,(R u79 Z752 79)⟩,⟨Z1645,Z5128,Z1645,Z1645⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,Z7014,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,(R (R (R Z7273 u82 82) u104 104) u108 108),(R u1 Z104 1)⟩,⟨Z1065,Z4432,(R Z7810 u108 108),Z1065⟩,⟨(R Z1919 u102 102),(R Z5302 u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2684,Z6498,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z343 79),Z3763,(R (R Z7491 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1303,Z4664,Z1303,Z1303⟩,⟨Z2086,(R Z5463 u126 126),Z2086,Z2086⟩,⟨(R u127 Z2852 127),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4020,(R (R Z7566 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1497,Z4860,Z1497,Z1497⟩,⟨(R u48 Z2247 48),(R Z5686 u126 126),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3051 127),Z6942,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4249 u126 126),Z7706,(R u79 Z792 79)⟩,⟨(R u38 Z1723 38),Z5173,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2528 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),(R Z7176 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3613,(R Z7292 u82 82),(R Z167 u12 12)⟩,⟨Z1095,Z4484,(R Z7844 u108 108),Z1095⟩,⟨(R u38 Z1937 38),(R Z5337 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2700,(R Z6582 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3831,(R (R Z7511 u24 24) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1382,(R Z4728 u126 126),Z1382,Z1382⟩,⟨Z2125,(R Z5524 u90 90),Z2125,Z2125⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6835 u68 68),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u74 Z702 74),Z4128,Z7604,(R u74 Z702 74)⟩,⟨Z1514,(R Z4902 u126 126),Z1514,Z1514⟩,⟨Z2327,Z5736,Z2327,Z2327⟩,⟨Z3096,Z6974,Z3096,Z3096⟩⟩,⟨⟨Z922,Z4290,Z7733,Z922⟩,⟨Z1789,Z5206,Z1789,Z1789⟩,⟨(R u49 Z2544 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u38 Z251 38),Z3649,Z7332,(R u38 Z251 38)⟩,⟨(R Z1154 u24 24),Z4530,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1990,Z5374,Z1990,Z1990⟩,⟨Z2753,Z6702,Z2753,Z2753⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z3874,(R (R Z7529 u24 24) u88 88),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1412,Z4776,Z1412,Z1412⟩,⟨(R Z2158 u10 10),(R Z5549 u90 90),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2961,(R (R (R Z6864 u68 68) u104 104) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z726 15),Z4166,(R Z7645 u104 104),(R u15 Z726 15)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5082,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u38 Z2357 38),Z5777,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3126 63),(R Z6994 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z972,Z4341,(R Z7751 u104 104),Z972⟩,⟨Z1823,(R Z5233 u90 90),Z1823,Z1823⟩,⟨(R u49 Z2596 49),Z6346,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z7227 u82 82),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z7237 u82 82),(R u65 Z20 65)⟩,⟨Z980,Z4362,Z7757,Z980⟩,⟨Z1828,Z5241,Z1828,Z1828⟩,⟨(R u49 Z2610 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3670,Z7345,(R u38 Z263 38)⟩,⟨(R Z1176 u88 88),Z4544,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2015,Z5380,Z2015,Z2015⟩,⟨(R u38 Z2769 38),(R (R Z6748 u68 68) u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u74 Z503 74),Z3880,(R (R Z7537 u24 24) u88 88),(R u74 Z503 74)⟩,⟨(R u76 Z1428 76),(R Z4783 u126 126),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2170,(R (R Z5565 u90 90) u126 126),Z2170,Z2170⟩,⟨Z2976,(R Z6873 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4180,Z7665,(R (R u15 Z741 15) u47 47)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5091,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 (R u38 Z2362 38) 48),(R Z5836 u126 126),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨(R u127 Z3162 127),Z7000,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7257 u82 82),(R u1 Z38 1)⟩,⟨Z1038,(R Z4400 u90 90),(R Z7788 u108 108),Z1038⟩,⟨(R (R Z1868 u68 68) u108 108),Z5275,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2669,Z6426,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z302 15),Z3719,(R (R Z7407 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1285 u90 90),Z4626,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2040,(R Z5419 u90 90),Z2040,Z2040⟩,⟨(R u63 Z2823 63),(R (R Z6772 u68 68) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z3994 u90 90),(R (R Z7555 u24 24) u88 88),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1479,(R (R Z4825 u90 90) u126 126),Z1479,Z1479⟩,⟨Z2230,Z5635,Z2230,Z2230⟩,⟨(R Z3015 u90 90),(R Z6913 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z760 15),Z4212,Z7691,(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),Z5142,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z5994 u68 68),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3200,Z7023,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R Z7280 u82 82),(R u65 Z130 65)⟩,⟨Z1074,Z4452,(R (R Z7824 u104 104) u108 108),Z1074⟩,⟨(R u38 Z1926 38),(R Z5313 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2689,Z6526,Z2689,Z2689⟩⟩,⟨⟨Z360,Z3773,(R (R Z7499 u24 24) u88 88),Z360⟩,⟨Z1355,Z4684,Z1355,Z1355⟩,⟨Z2102,Z5492,Z2102,Z2102⟩,⟨(R Z2882 u24 24),(R Z6809 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z660 79),Z4030,(R Z7571 u104 104),(R u79 Z660 79)⟩,⟨Z1503,(R Z4867 u126 126),Z1503,Z1503⟩,⟨Z2256,Z5709,Z2256,Z2256⟩,⟨(R u127 Z3063 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4258 u90 90),(R Z7715 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1760 u102 102),Z5193,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2533 113),Z6094,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),(R Z7186 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3618,(R (R Z7309 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1112,Z4496,Z7852,Z1112⟩,⟨(R u38 Z1942 38),Z5350,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2719 49),Z6626,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3849,(R (R Z7516 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1393,Z4756,Z1393,Z1393⟩,⟨Z2136,(R Z5532 u90 90),Z2136,Z2136⟩,⟨(R u49 Z2921 49),(R (R Z6843 u68 68) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z707,Z4138,(R Z7623 u108 108),Z707⟩,⟨Z1519,Z5063,Z1519,Z1519⟩,⟨Z2343,Z5744,Z2343,Z2343⟩,⟨Z3108,Z6982,Z3108,Z3108⟩⟩,⟨⟨Z948,Z4308,Z7739,Z948⟩,⟨Z1809,Z5220,Z1809,Z1809⟩,⟨(R u49 Z2549 49),(R Z6226 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R Z7245 u82 82),(R u65 Z24 65)⟩,⟨Z990,(R Z4372 u90 90),(R Z7761 u108 108),Z990⟩,⟨Z1832,Z5252,Z1832,Z1832⟩,⟨(R u113 Z2624 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z281,Z3677,Z7387,Z281⟩,⟨Z1181,(R Z4552 u126 126),Z1181,Z1181⟩,⟨(R Z2025 u104 104),Z5394,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6754 u68 68) u82 82),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u15 Z529 15),Z3886,(R (R Z7542 u24 24) u88 88),(R u15 Z529 15)⟩,⟨Z1438,Z4791,Z1438,Z1438⟩,⟨(R u74 Z2180 74),(R Z5570 u90 90),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2981,(R Z6880 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z745 79),(R Z4188 u126 126),(R Z7671 u104 104),(R u79 Z745 79)⟩,⟨Z1606,(R Z5104 u90 90),Z1606,Z1606⟩,⟨Z2367,Z5850,Z2367,Z2367⟩,⟨(R u127 Z3166 127),Z7005,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3510,(R Z7261 u82 82),(R u1 Z45 1)⟩,⟨Z1052,(R Z4414 u90 90),(R Z7797 u104 104),Z1052⟩,⟨(R u38 Z1873 38),Z5290,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2673,Z6446,Z2673,Z2673⟩⟩,⟨⟨(R u15 Z320 15),Z3739,Z7440,(R u15 Z320 15)⟩,⟨Z1290,Z4640,Z1290,Z1290⟩,⟨(R u48 (R u38 Z2045 38) 48),(R Z5429 u90 90),(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u127 Z2837 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4002,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u15 Z621 15)⟩,⟨Z1483,Z4843,Z1483,Z1483⟩,⟨(R Z2237 u108 108),Z5655,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4228,Z7695,(R u48 (R u15 Z767 15) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5147 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R (R Z6010 u68 68) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),(R Z7028 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z154,Z3578,(R (R Z7284 u82 82) u108 108),Z154⟩,⟨Z1082,Z4464,(R Z7829 u104 104),Z1082⟩,⟨(R u38 Z1930 38),(R Z5327 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2693,Z6545,Z2693,Z2693⟩⟩,⟨⟨(R Z376 u24 24),Z3799,(R (R Z7504 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1363,Z4698,Z1363,Z1363⟩,⟨Z2109,(R Z5511 u90 90),Z2109,Z2109⟩,⟨Z2886,(R Z6819 u68 68),Z2886,Z2886⟩⟩,⟨⟨Z691,Z4042,Z7577,Z691⟩,⟨Z1507,Z4883,Z1507,Z1507⟩,⟨Z2303,Z5715,Z2303,Z2303⟩,⟨Z3086,(R (R Z6955 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z875,Z4266,(R Z7724 u108 108),Z875⟩,⟨Z1765,Z5197,Z1765,Z1765⟩,⟨(R u113 Z2537 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R Z7192 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3633,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4510 u126 126),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u38 Z1946 38),Z5357,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2733 113),Z6662,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3861,(R (R Z7520 u24 24) u88 88),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1398,Z4766,Z1398,Z1398⟩,⟨Z2141,(R Z5539 u90 90),Z2141,Z2141⟩,⟨(R u113 Z2946 113),(R (R Z6849 u68 68) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z712,Z4145,(R Z7636 u104 104),Z712⟩,⟨Z1534,Z5071,Z1534,Z1534⟩,⟨Z2348,(R Z5752 u126 126),Z2348,Z2348⟩,⟨(R Z3118 u108 108),Z6986,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z961,Z4318,(R Z7743 u108 108),Z961⟩,⟨Z1815,(R Z5224 u90 90),Z1815,Z1815⟩,⟨(R u113 Z2569 113),Z6298,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7216 u82 82),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R Z7249 u82 82),(R u65 Z28 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4380 u90 90),Z7766,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1837,Z5262,Z1837,Z1837⟩,⟨(R u113 Z2635 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z290,Z3684,Z7396,Z290⟩,⟨Z1248,Z4568,Z1248,Z1248⟩,⟨(R u48 (R u38 Z2032 38) 48),Z5400,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R (R Z6759 u68 68) u82 82) u108 108),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3930,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R Z4813 u90 90),Z1447,Z1447⟩,⟨Z2189,(R Z5579 u90 90),Z2189,Z2189⟩,⟨Z2989,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z749 79),(R Z4198 u90 90),(R Z7681 u108 108),(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R (R Z5114 u90 90) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5954 u68 68),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3185,Z7010,Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R Z7268 u82 82),Z88⟩,⟨Z1059,Z4424,Z7806,Z1059⟩,⟨Z1912,(R Z5297 u126 126),Z1912,Z1912⟩,⟨Z2681,Z6482,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z335 79),Z3760,Z7484,(R u79 Z335 79)⟩,⟨Z1297,Z4652,Z1297,Z1297⟩,⟨(R u48 Z2050 48),Z5454,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z2847 127),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4010,(R (R Z7563 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1494,Z4856,Z1494,Z1494⟩,⟨(R u48 Z2243 48),(R Z5662 u126 126),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3045 127),Z6938,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4242,Z7702,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5155,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6026 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),Z7036,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z164,Z3591,(R Z7289 u82 82),Z164⟩,⟨Z1086,Z4472,(R Z7836 u108 108),Z1086⟩,⟨(R u38 Z1934 38),(R Z5332 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2697,Z6566,Z2697,Z2697⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3828,(R (R Z7508 u24 24) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1371,(R Z4708 u126 126),Z1371,Z1371⟩,⟨Z2115,(R (R Z5520 u90 90) u126 126),Z2115,Z2115⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6830 u68 68),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z695,Z4122,Z7588,Z695⟩,⟨Z1511,(R Z4893 u126 126),Z1511,Z1511⟩,⟨(R Z2318 u47 47),(R Z5731 u126 126),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3093,Z6959,Z3093,Z3093⟩⟩,⟨⟨Z888,Z4276,Z7728,Z888⟩,⟨Z1774,Z5202,Z1774,Z1774⟩,⟨Z2541,(R Z6194 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3266 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z244,Z3642,(R (R Z7319 u24 24) u88 88),Z244⟩,⟨Z1129,Z4522,Z1129,Z1129⟩,⟨Z1977,Z5370,Z1977,Z1977⟩,⟨(R u113 Z2744 113),(R Z6686 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u65 Z449 65)⟩,⟨Z1405,Z4772,Z1405,Z1405⟩,⟨Z2148,(R Z5544 u90 90),Z2148,Z2148⟩,⟨(R u113 Z2955 113),(R Z6854 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u74 Z716 74),Z4158,Z7642,(R u74 Z716 74)⟩,⟨(R (R Z1549 u90 90) u126 126),Z5077,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u38 Z2353 38),Z5768,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3122 u108 108),Z6991,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z967,Z4330,(R Z7748 u104 104),Z967⟩,⟨Z1820,(R Z5229 u90 90),Z1820,Z1820⟩,⟨(R u113 Z2575 113),(R Z6330 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,(R (R Z7222 u82 82) u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R Z7253 u82 82),(R u65 Z32 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4392 u90 90),(R (R Z7777 u104 104) u108 108),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1847,Z5270,Z1847,Z1847⟩,⟨Z2664,(R (R Z6398 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z297 u102 102),Z3703,(R (R Z7402 u24 24) u88 88),(R Z297 u102 102)⟩,⟨Z1274,Z4584,Z1274,Z1274⟩,⟨Z2036,Z5406,Z2036,Z2036⟩,⟨(R u63 Z2811 63),(R (R Z6763 u68 68) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3984,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u79 Z555 79)⟩,⟨Z1469,(R Z4819 u90 90),Z1469,Z1469⟩,⟨Z2203,Z5605,Z2203,Z2203⟩,⟨Z3005,(R Z6909 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z754 79),Z4204,Z7687,(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),Z5136,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5978 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,Z7015,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R (R Z7274 u82 82) u104 104),(R u65 Z126 65)⟩,⟨Z1069,Z4438,Z7813,Z1069⟩,⟨(R Z1920 u102 102),(R Z5306 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2685,Z6510,Z2685,Z2685⟩⟩,⟨⟨(R u79 Z344 79),Z3764,(R (R Z7493 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1306,Z4668,Z1306,Z1306⟩,⟨Z2087,Z5466,Z2087,Z2087⟩,⟨Z2855,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z656 79),Z4022,Z7567,(R u79 Z656 79)⟩,⟨Z1499,Z4861,Z1499,Z1499⟩,⟨(R u48 Z2248 48),Z5690,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3056 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z811,(R Z4250 u126 126),Z7708,Z811⟩,⟨Z1736,Z5175,Z1736,Z1736⟩,⟨(R u113 Z2529 113),Z6054,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),(R Z7177 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3614,(R (R Z7293 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1096,Z4488,(R Z7845 u108 108),Z1096⟩,⟨(R u38 Z1938 38),(R Z5338 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2705 49),Z6590,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3832,(R (R Z7512 u24 24) u88 88),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1388,(R Z4732 u126 126),Z1388,Z1388⟩,⟨Z2131,(R Z5525 u90 90),Z2131,Z2131⟩,⟨Z2912,(R Z6836 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u74 Z703 74),Z4130,(R (R Z7613 u104 104) u108 108),(R u74 Z703 74)⟩,⟨Z1515,(R Z4903 u126 126),Z1515,Z1515⟩,⟨Z2329,(R Z5737 u126 126),Z2329,Z2329⟩,⟨Z3097,(R Z6975 u104 104),Z3097,Z3097⟩⟩,⟨⟨Z925,Z4294,(R Z7734 u104 104),Z925⟩,⟨Z1796,(R Z5207 u126 126),Z1796,Z1796⟩,⟨(R u49 Z2545 49),(R Z6210 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨Z258,Z3651,Z7333,Z258⟩,⟨Z1167,Z4532,Z1167,Z1167⟩,⟨(R Z1998 u47 47),Z5375,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u38 Z2756 38),Z6706,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u74 Z492 74),Z3875,(R (R Z7530 u24 24) u88 88),(R u74 Z492 74)⟩,⟨(R Z1418 u12 12),Z4777,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2162 u10 10),(R (R Z5550 u90 90) u126 126),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2965,(R (R Z6865 u68 68) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z728 15),Z4168,Z7648,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5083,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2358,(R Z5782 u126 126),Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6995,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z973,Z4343,(R Z7752 u104 104),Z973⟩,⟨Z1824,(R (R Z5234 u90 90) u126 126),Z1824,Z1824⟩,⟨(R u49 Z2597 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R (R Z7231 u82 82) u104 104),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34633 ok34633)
